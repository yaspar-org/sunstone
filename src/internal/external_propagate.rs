// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! External propagation: notifications, observed variables, and clauses from the propagator.

use super::assignment::Assignment;
use super::{Internal, Reason};
#[allow(unused_imports)]
use crate::incremental::ExternalPropagator;
#[allow(unused_imports)]
use crate::incremental::*;
#[allow(unused_imports)]
use crate::proof::protocol::*;
#[allow(unused_imports)]
use crate::specs::protocol::SearchState;
#[allow(unused_imports)]
use crate::specs::protocol::*;
use crate::tracer::ProofRecorder;
use ipasir_spec::external_propagator::{CallbackResponse, CheckFoundModelOutcome, ExternalClause};
use std::collections::VecDeque;

verus! {
/// Outcome of one round of external propagation
pub(crate) enum ExternalPropOutcome {
    /// Nothing left to do
    Ok,
    /// Literals were assigned. Should run propagation again.
    AssignmentChanged,
    /// A clause (with this ID) was falsified. Should run conflict analysis.
    FalsifiedClause(usize),
}

impl Internal {
    /// Start notifying a newly connected propagator from scratch, at the root.
    pub(crate) fn connect_propagator(&mut self)
        requires
            old(self).cdcl_invariant(),
        ensures
            final(self).preserved_from(old(self)),
            cur_level_view(&final(self).assignment) == 0,
            final(self).incremental.assumptions == old(self).incremental.assumptions,
            final(self).notif_inv(Seq::<Notification>::empty()),
            old(self).watches_complete() ==> final(self).watches_complete(),
            final(self).observed_set() == old(self).observed_set(),
            final(self).used_set() == old(self).used_set(),
    {
        self.backjump(0);
        proof { old(self).lemma_backjump_kept(self, 0); }
        let ghost pre_reset = *self;
        self.incremental.reset_notifications();
        proof { pre_reset.lemma_notifications_reset(old(self), self); }
    }

    pub(crate) fn clear_observed(&mut self)
        requires
            old(self).cdcl_invariant(),
        ensures
            *final(self) == (Internal {
                incremental: IncrementalState { observed: final(self).incremental.observed, ..old(self).incremental },
                ..*old(self)
            }),
            final(self).incremental.observed@.len() == old(self).incremental.observed@.len(),
            forall|v: int| 0 <= v < final(self).incremental.observed@.len() ==> !#[trigger] final(self).incremental.observed@[v],
            final(self).cdcl_invariant(),
            final(self).preserved_from(old(self)),
            final(self).observed_set() == ISet::<int>::empty(),
            final(self).observed_used(),
            old(self).watches_complete() ==> final(self).watches_complete(),
    {
        self.incremental.observed = vec![false; self.incremental.observed.len()];
        proof { old(self).lemma_observed_cleared(self); }
    }

    /// Observe `var` from now on. When it is assigned above the root, backjump below its level so
    /// the propagator hears about it again; when it is fixed at the root and its literal was
    /// already passed over by the notifications, queue it to be notified.
    pub(crate) fn add_observed_var(&mut self, var: usize)
        requires
            old(self).cdcl_invariant(),
            1 <= var < 0x8000_0000,
        ensures
            final(self).preserved_from(old(self)),
            final(self).incremental.assumptions == old(self).incremental.assumptions,
            final(self).incremental.failed_core == old(self).incremental.failed_core,
            final(self).notif_grown(old(self)),
            final(self).observed_grew(old(self)),
            final(self).observed_set().contains(var as int),
            final(self).observed_set() == old(self).observed_set().insert(var as int),
            final(self).used_set() == old(self).used_set().insert(var as int),
            final(self).assigned_shrank(old(self)),
            old(self).watches_complete() ==> final(self).watches_complete(),
            final(self).same_trail_unless_backjumped(old(self)),
    {
        self.init_variables(var);
        let ghost after_init = *self;
        self.mark_used(var);
        proof { old(self).lemma_observe_prepared(&after_init, self, var as int); }
        if self.incremental.observed[var] {
            proof { self.lemma_observe_already(old(self), var as int); }
            return;
        }
        let ghost after_mark = *self;
        if self.assignment.var_unset(var) {
            self.incremental.observed.set(var, true);
            proof { after_mark.lemma_observe_unassigned(self, old(self), var as int); }
            return;
        }
        let level = self.assignment.level_of(var);
        proof { after_mark.lemma_assigned_level_open(var as int); }
        if level > 0 {
            self.backjump(level - 1);
            let ghost pre_observe = *self;
            self.incremental.observed.set(var, true);
            proof { after_mark.lemma_observe_above_root(&pre_observe, self, old(self), var as int, level as int); }
            return;
        }
        if self.assignment.cur_level() > 0 {
            self.backjump(0);
        }
        let lit = if self.assignment.var_value(var) {
            var as i32
        } else {
            -(var as i32)
        };
        let queue = self.trail_prefix_contains(self.incremental.notified, lit);
        let ghost pre_observe = *self;
        self.incremental.observed.set(var, true);
        if queue {
            self.incremental
                .assigned_at_root_but_not_yet_notified
                .push(lit);
        }
        proof { after_mark.lemma_observe_at_root(&pre_observe, self, old(self), var as int, lit, queue); }
    }

    /// Observe the variables the propagator queued since the last time. Returns whether it queued
    /// any.
    pub(crate) fn add_new_observed_vars<P: ExternalPropagator>(&mut self, propagator: &mut Connected<P>) -> (observed_any: bool)
        requires
            old(self).cdcl_invariant(),
            old(propagator).wf(),
        ensures
            final(propagator).wf(),
            final(propagator).queued().len() == 0,
            final(propagator).pending_clauses() == old(propagator).pending_clauses(),
            final(propagator).progress() == old(propagator).progress(),
            final(self).preserved_from(old(self)),
            final(self).notif_grown(old(self)),
            final(self).observed_grew(old(self)),
            final(self).assigned_shrank(old(self)),
            forall|v: int| #[trigger] old(propagator).queued().contains(v)
                ==> final(self).observed_set().contains(v),
            observed_any == (old(propagator).queued().len() > 0),
            !observed_any ==> final(self).same_trail(old(self)),
            !observed_any ==> final(self).used_set() == old(self).used_set(),
            final(self).same_trail_unless_backjumped(old(self)),
            final(propagator).notifications_received() == old(propagator).notifications_received(),
            final(propagator).added_to_solver() == old(propagator).added_to_solver(),
            final(propagator).observed() == old(propagator).observed(),
            final(propagator).accepted_model() == old(propagator).accepted_model(),
            old(self).observed_matches_propagator(*old(propagator)) ==> forall|v: int| #[trigger] final(propagator).observed().contains(v)
                ==> final(self).observed_set().contains(v),
            old(self).observed_matches_propagator(*old(propagator)) ==> final(self).observed_matches_propagator(*final(propagator)),
            !observed_any ==> forall|v: int| #[trigger] final(self).observed_set().contains(v)
                ==> old(self).observed_set().contains(v),
            forall|v: int| #[trigger] final(self).observed_set().contains(v)
                ==> old(self).observed_set().contains(v) || old(propagator).queued().contains(v),
    {
        let new_vars = propagator.take_vars();
        let ghost after_take = *self;
        proof {
            old(self).lemma_observe_marked(self);
            old(self).lemma_notif_frame(self);
        }
        for &var in it: &new_vars
            invariant
                self.cdcl_invariant(),
                self.preserved_from(old(self)),
                self.notif_grown(old(self)),
                forall|v: int| #[trigger] self.observed_set().contains(v)
                    ==> old(self).observed_set().contains(v) || var_view(new_vars@).contains(v),
                self.observed_grew(old(self)),
                self.assigned_shrank(old(self)),
                var_view(new_vars@) == old(propagator).queued(),
                self.same_trail_unless_backjumped(old(self)),
                forall|j: int| 0 <= j < it.index() ==> self.observed_set().contains(#[trigger] new_vars@[j] as int),
                new_vars@.len() == 0 ==> *self == after_take,
                forall|j: int| 0 <= j < new_vars@.len() ==> 1 <= #[trigger] new_vars@[j] <= 0x7fff_ffff,
        {
            proof { assert(var == new_vars@[it.index() as int]); }
            if var == 0 || var > 0x7fff_ffff {
                crate::specs::standard_library::contract_broken("an observed variable must be in 1..=i32::MAX");
            }
            let ghost pre_add = *self;
            self.add_observed_var(var);
            proof {
                pre_add.lemma_queued_var_observed(self, old(self), new_vars@, it.index() as int);
                assert(var_view(new_vars@)[it.index() as int] == var as int);
                assert forall|v: int| #[trigger] self.observed_set().contains(v)
                    implies old(self).observed_set().contains(v) || var_view(new_vars@).contains(v) by {
                    if v != var as int { assert(pre_add.observed_set().contains(v)); }
                }
            }
        }
        proof { self.lemma_queue_observed(old(propagator).queued(), new_vars@); }
        let observed_any = !new_vars.is_empty();
        proof {
            if !observed_any {
                assert(self.same_trail(old(self)));
            }
        }
        observed_any
    }

    /// Whether `lit` is a literal of an observed variable.
    pub(crate) fn is_observed_lit(&self, lit: i32) -> (r: bool)
        requires
            self.cdcl_invariant(),
        ensures
            r == (lit != 0 && lit != i32::MIN && self.observed_set().contains(abs_i32(lit))),
    {
        if lit == 0 || lit == i32::MIN {
            return false;
        }
        let var = lit.unsigned_abs() as usize;
        var <= self.num_vars && self.incremental.observed[var]
    }

    /// Whether `lit` is among the first `end` trail literals.
    fn trail_prefix_contains(&self, end: usize, lit: i32) -> (r: bool)
        requires
            asg_wf(&self.assignment),
        ensures
            r <==> exists|j: int| 0 <= j < end && j < trail_view(&self.assignment).len()
                && #[trigger] trail_view(&self.assignment)[j] == lit as int,
    {
        let trail = self.assignment.trail();
        let stop = if end < trail.len() { end } else { trail.len() };
        let mut k = 0;
        while k < stop
            invariant
                k <= stop,
                stop <= end,
                stop <= trail@.len(),
                view_clause(trail@) == trail_view(&self.assignment),
                forall|j: int| 0 <= j < k ==> #[trigger] trail_view(&self.assignment)[j] != lit as int,
            decreases stop - k,
        {
            proof { assert(trail_view(&self.assignment)[k as int] == trail@[k as int] as int); }
            if trail[k] == lit {
                return true;
            }
            k += 1;
        }
        false
    }

    /// Is there something the propagator hasn't been told about yet?
    pub(crate) fn notifications_pending(&self) -> (r: bool)
        ensures
            r == (cur_level_view(&self.assignment) < self.incremental.notified_level
                || self.incremental.notified < trail_view(&self.assignment).len()
                || self.incremental.assigned_at_root_but_not_yet_notified@.len() > 0),
    {
        self.incremental
            .notifications_pending(self.assignment.cur_level(), self.assignment.trail_len())
    }

    /// Tell the propagator about a backtrack below the level it last heard of, then about the
    /// queued root literals and the observed trail literals it has not heard of.
    pub(crate) fn notify_assignments<P: ExternalPropagator>(&mut self, propagator: &mut Connected<P>)
        requires
            old(self).cdcl_invariant_without_heap(),
            old(self).notif_inv(old(propagator).notifications_received()),
            old(propagator).wf(),
            old(self).observed_matches_propagator(*old(propagator)),
        ensures
            final(propagator).wf(),
            final(propagator).answered(*old(propagator)),
            final(self).observed_kept(old(self)),
            final(self).notified_from(old(self)),
            final(self).notif_inv(final(propagator).notifications_received()),
            !final(self).notifications_pending_spec(),
            final(self).incremental.notified_level == cur_level_view(&old(self).assignment),
            final(propagator).added_to_solver() == old(propagator).added_to_solver(),
            old(self).observed_matches_propagator(*old(propagator)) ==> final(self).observed_matches_propagator(*final(propagator)),
    {
        proof { lemma_asg_facts(&self.assignment); }
        let level = self.assignment.cur_level();
        if level < self.incremental.notified_level {
            let ghost (pre_backtrack, sent_pre_backtrack, pre_backtrack_prop) = (*self, propagator.notifications_received(), *propagator);
            proof { pre_backtrack.lemma_notif_backtrack(&Internal { incremental: IncrementalState { notified_level: level, ..pre_backtrack.incremental }, ..pre_backtrack }, sent_pre_backtrack); }
            propagator.notify_backtrack(level as usize);
            self.incremental.notified_level = level;
            proof {
                pre_backtrack.lemma_notif_backtrack(self, sent_pre_backtrack);
                if pre_backtrack.observed_matches_propagator(pre_backtrack_prop) { pre_backtrack.lemma_obs_kept(self, pre_backtrack_prop, *propagator); }
            }
        }
        let ghost (pre_take, sent, pre_take_prop) = (*self, propagator.notifications_received(), *propagator);
        let mut assigned =
            std::mem::take(&mut self.incremental.assigned_at_root_but_not_yet_notified);
        let ghost after_take = *self;
        let trail = self.assignment.trail();
        let n = trail.len();
        proof {
            lemma_asg_facts(&self.assignment);
            pre_take.lemma_root_queue_notified(sent);
        }
        let mut k = self.incremental.notified;
        while k < n
            invariant
                *self == after_take,
                after_take.parts_ok(),
                asg_wf(&pre_take.assignment),
                pre_take.assignment == self.assignment,
                pre_take.notif_inv_q(),
                n == trail@.len(),
                view_clause(trail@) == trail_view(&self.assignment),
                trail_view(&pre_take.assignment) == trail_view(&self.assignment),
                pre_take.incremental.notified == self.incremental.notified,
                pre_take.incremental.observed == self.incremental.observed,
                pre_take.assigned_ok(assigned@, k as int),
            decreases n - k,
        {
            let lit = trail[k];
            proof {
                lemma_asg_facts(&self.assignment);
                assert(trail_view(&self.assignment)[k as int] == lit as int);
            }
            if self.incremental.observed[lit.unsigned_abs() as usize] {
                let ghost a0 = assigned@;
                proof { pre_take.lemma_assigned_fresh(a0, k as int); }
                assigned.push(lit);
                proof { pre_take.lemma_assigned_push(a0, assigned@, k as int); }
            } else {
                proof { pre_take.lemma_assigned_skip(assigned@, k as int); }
            }
            k += 1;
        }
        self.incremental.notified = n;
        proof {
            pre_take.lemma_all_notified(self, sent, assigned@);
            pre_take.lemma_assigned_observed(sent, assigned@);
        }
        if !assigned.is_empty() {
            propagator.notify_assignment(&assigned);
        }
        proof {
            if pre_take.observed_matches_propagator(pre_take_prop) { pre_take.lemma_obs_kept(self, pre_take_prop, *propagator); }
            lemma_observed_kept_frame(old(self), self);
        }
    }

    /// Notify the propagator until there is nothing left to tell it, observing what it asks for
    /// along the way. Observing a variable can backjump, which needs notifying again, so this
    /// loops.
    #[verifier::exec_allows_no_decreases_clause]
    fn catch_up<P: ExternalPropagator>(&mut self, propagator: &mut Connected<P>)
        requires
            old(self).cdcl_invariant(),
            old(self).notif_inv(old(propagator).notifications_received()),
            old(propagator).wf(),
            old(self).observed_matches_propagator(*old(propagator)),
        ensures
            final(self).observed_kept(old(self)),
            final(self).preserved_from(old(self)),
            !final(self).notifications_pending_spec(),
            final(self).notif_inv(final(propagator).notifications_received()),
            final(propagator).wf(),
            final(self).observed_matches_propagator(*final(propagator)),
            final(propagator).queued().len() == 0,
            final(propagator).progress() == old(propagator).progress(),
            old(propagator).pending_clauses().is_prefix_of(final(propagator).pending_clauses()),
    {
        self.add_new_observed_vars(propagator);
        while self.notifications_pending()
            invariant
                self.preserved_from(old(self)),
                self.notif_inv(propagator.notifications_received()),
                propagator.wf(),
                self.observed_matches_propagator(*propagator),
                propagator.queued().len() == 0,
                propagator.progress() == old(propagator).progress(),
                old(propagator).pending_clauses().is_prefix_of(propagator.pending_clauses()),
                self.observed_kept(old(self)),
        {
            let ghost (pre_notify, pre_notify_prop) = (*self, *propagator);
            self.notify_assignments(propagator);
            proof {
                pre_notify.lemma_notified_kept(self);
                super::search::lemma_preserved_trans(old(self), &pre_notify, self);
                lemma_prefix_trans(old(propagator).pending_clauses(), pre_notify_prop.pending_clauses(), propagator.pending_clauses());
            }
            let ghost pre_observe = *self;
            self.add_new_observed_vars(propagator);
            proof { super::search::lemma_preserved_trans(old(self), &pre_observe, self); }
        }
    }

    /// Do one round of external propagation: notify the external propagator about what changed,
    /// add the clauses it returned, and ask it for more until it answers with nothing.
    #[verifier::exec_allows_no_decreases_clause]
    pub(crate) fn external_propagate<P: ExternalPropagator>(
        &mut self,
        propagator: &mut Connected<P>,
        tracer: &mut ProofRecorder<'_>,
    ) -> (outcome: ExternalPropOutcome)
        requires
            old(self).cdcl_invariant(),
            old(self).watches_complete_unless_refuted(),
            old(self).proof_consistent(old(tracer)),
            old(self).notif_inv(old(propagator).notifications_received()),
            old(self).search_state@ is Bcp,
            old(propagator).wf(),
            old(self).observed_matches_propagator(*old(propagator)),
        ensures
            final(self).observed_kept(old(self)),
            final(self).external_round_post(old(self), final(tracer), old(tracer), outcome),
            final(self).notif_inv(final(propagator).notifications_received()),
            final(self).search_state@ is Bcp,
            outcome is Ok ==> !final(self).notifications_pending_spec(),
            outcome is Ok ==> final(self).propagated as int >= trail_view(&final(self).assignment).len(),
            outcome is Ok ==> final(propagator).quiet(),
            inputs_added(final(tracer), old(tracer), final(propagator).progress(), old(propagator).progress()),
            final(propagator).wf(),
            final(self).observed_matches_propagator(*final(propagator)),
    {
        proof {
            self.lemma_external_round_start(tracer);
            lemma_inputs_added_none(tracer, tracer, propagator.progress());
        }
        loop
            invariant
                self.external_round_inv(old(self), tracer, old(tracer)),
                self.notif_inv(propagator.notifications_received()),
                self.search_state@ is Bcp,
                inputs_added(tracer, old(tracer), propagator.progress(), old(propagator).progress()),
                propagator.wf(),
                self.observed_matches_propagator(*propagator),
                self.observed_kept(old(self)),
            ensures
                propagator.quiet(),
                !self.notifications_pending_spec(),
        {
            let ghost pre_catch_up = *self;
            self.catch_up(propagator);
            proof { pre_catch_up.lemma_round_observed(self, tracer, old(self), old(tracer)); }
            let ghost (pre_take, pre_take_progress) = (*self, propagator.progress());
            match propagator.take_clause() {
                Some(clause) => {
                    let ghost pre_add_tracer = *tracer;
                    let outcome = self.add_external_clause(&clause, tracer);
                    proof {
                        pre_take.lemma_round_added(self, &pre_add_tracer, tracer, old(self), old(tracer), clause@, outcome);
                        lemma_inputs_added_push(tracer, &pre_add_tracer, old(tracer), propagator.progress(), pre_take_progress, old(propagator).progress(), view_clause(clause@));
                        pre_take.lemma_obs_frame(self, *propagator);
                    }
                    match outcome {
                        ExternalPropOutcome::Ok => {},
                        _ => return outcome,
                    }
                },
                None => {
                    let ghost (pre_cb, pre_cb_prop) = (*self, *propagator);
                    proof { assert(call_ok(self.search_control(), Callback::Propagate)); }
                    let (any, lit) = propagator.cb_propagate();
                    proof { pre_cb.lemma_obs_kept(&pre_cb, pre_cb_prop, *propagator); }
                    if let Some(lit) = lit {
                        proof {
                            assert(!pre_cb_prop.queued().contains(var_of(lit as int)));
                            self.lemma_observed_in_range(var_of(lit as int));
                        }
                        if !self.is_observed_lit(lit) {
                            panic_unobserved_propagation(lit);
                        }
                        proof { lemma_asg_facts(&self.assignment); }
                        if self.assignment.value(lit) <= 0 {
                            let ghost pre_stats = *self;
                            count_external_reason(&mut self.stats);
                            proof { pre_stats.lemma_notif_frame(self); }
                        }
                    }
                    if !any {
                        break;
                    }
                },
            }
        }
        // Backtracking for an observed variable can leave literals on the trail that still need
        // propagating.
        if self.propagated < self.assignment.trail_len() {
            ExternalPropOutcome::AssignmentChanged
        } else {
            ExternalPropOutcome::Ok
        }
    }

    /// The true literals of the observed variables, in increasing variable order.
    pub(crate) fn observed_model(&self) -> (model: Vec<i32>)
        requires
            self.parts_ok(),
        ensures
            forall|l: i32| #[trigger] model@.contains(l) <==> self.observed_true(l),
            forall|i: int, j: int| 0 <= i < j < model@.len() ==>
                abs_i32(#[trigger] model@[i]) < abs_i32(#[trigger] model@[j]),
    {
        let mut model: Vec<i32> = Vec::new();
        proof { lemma_asg_facts(&self.assignment); }
        for var in 1..self.num_vars + 1
            invariant
                self.parts_ok(),
                self.num_vars < 0x8000_0000,
                self.observed_model_inv(model@, var as int),
        {
            if self.incremental.observed[var] {
                let ghost m0 = model@;
                match self.assignment.value(var as i32) {
                    1 => model.push(var as i32),
                    -1 => model.push(-(var as i32)),
                    _ => {},
                }
                proof { self.lemma_observed_model_step(m0, model@, var as int); }
            } else {
                proof { self.lemma_observed_model_skip(model@, var as int); }
            }
        }
        proof { self.lemma_observed_model_done(model@); }
        model
    }
}


} // verus!

verus! {
impl Internal {
    /// Add a clause from the propagator during search. It is recorded as an input of the proof,
    /// its literals are put in watching order (true ones first, from the lowest level, then
    /// unassigned ones, then false ones, from the highest level), and it is watched.
    ///
    /// A unit clause is assigned at level 0, after backjumping below its literal's level when the
    /// literal is false; a true literal is moved to level 0 in place. A clause whose literals are
    /// all false is returned so conflict analysis runs on it. A clause with one unassigned literal
    /// and the others false propagates it.
    pub(crate) fn add_external_clause(
        &mut self,
        lits: &[i32],
        tracer: &mut ProofRecorder<'_>,
    ) -> (outcome: ExternalPropOutcome)
        requires
            old(self).cdcl_invariant(),
            old(self).watches_complete_unless_refuted(),
            old(self).proof_consistent(old(tracer)),
            lits_wf(lits@),
        ensures
            final(self).external_added(old(self), final(tracer), old(tracer), lits@, outcome),
            final(self).notif_kept(old(self)),
    {
        let mut max_var = 0usize;
        for &lit in it: lits
            invariant
                max_var_inv(lits@, it.index() as int, max_var as int),
        {
            proof { assert(lit == lits@[it.index()]); }
            max_var = max_var.max(lit.unsigned_abs() as usize);
        }
        self.init_variables(max_var);
        let ghost after_init = *self;
        proof {
            lemma_lits_wf_literals(lits@);
            old(self).lemma_init_kept(&after_init, max_var as int);
        }
        // Every variable of an external clause is a variable of the solver.
        for &lit in it: lits
            invariant
                max_var_inv(lits@, lits@.len() as int, max_var as int),
                max_var as int <= self.num_vars,
                self.cdcl_invariant(),
                *self == (Internal { used: self.used, order: self.order, ..after_init }),
                after_init.watches_complete() ==> self.watches_complete(),
                self.preserved_from(&after_init),
                forall|v: int| #[trigger] after_init.is_used(v) ==> self.is_used(v),
                forall|k: int| 0 <= k < it.index() ==> self.is_used(abs_lit(#[trigger] lits@[k] as int)),
        {
            proof {
                assert(lit == lits@[it.index()]);
                assert(abs_lit(lit as int) <= max_var);
            }
            let ghost pre_mark = *self;
            self.mark_used(lit.unsigned_abs() as usize);
            proof { pre_mark.lemma_clause_var_marked(self, &after_init, lits@, it.index() as int); }
        }
        let ghost after_mark = *self;
        proof { old(self).lemma_clause_vars_marked(&after_init, &after_mark); }
        let mut clause = copy_lits(lits);
        proof { self.lemma_input_in_range(lits@); }
        let ghost unsorted = clause@;
        sort_for_watching(&self.assignment, &mut clause);
        let ghost pre_prepare = *self;
        self.prepare_external_clause(&clause);
        let ghost pre_record = *self;
        let ci = self.record_input(lits, &clause, tracer);
        proof { pre_record.lemma_external_recorded(self, &after_mark, lits@, clause@); }
        let ghost pre_watch = *self;
        self.watch_clause(ci, &clause, false);
        proof { pre_watch.lemma_sorted_kept(self, clause@); }
        let ghost pre_react = *self;
        let outcome = self.react_to_external(ci, &clause);
        let ghost after_react = *self;
        if let ExternalPropOutcome::FalsifiedClause(_) = outcome {
            count_conflict(&mut self.stats);
        }
        proof { old(self).lemma_external_clause_added(&after_mark, &pre_record, &pre_react, &after_react, self, ci as int, outcome); }
        outcome
    }

    /// Before the external clause `clause` (in watching order) is added, make it fit the watch
    /// invariant (`external_fit`). Nothing changes unless every literal is false. Then: with every
    /// literal at the root, or no literal, backjump to the root; with one literal at the highest
    /// level, backjump below that level, so the clause propagates it; with two or more, backjump to
    /// that level and move the propagation cursor to its start.
    fn prepare_external_clause(&mut self, clause: &[i32])
        requires
            old(self).cdcl_invariant(),
            watch_sorted(&old(self).assignment, clause@),
            forall|k: int| 0 <= k < clause@.len() ==> old(self).assignment.known_lit(#[trigger] clause@[k] as int),
        ensures
            final(self).prepared_from(old(self)),
            old(self).watches_complete() ==> final(self).watches_complete(),
            watch_sorted(&final(self).assignment, clause@),
            forall|k: int| 0 <= k < clause@.len() ==> final(self).assignment.known_lit(#[trigger] clause@[k] as int),
            final(self).external_fit(clause@),
            final(self).notif_kept(old(self)),
            final(self).assumptions_placed_kept(old(self)),
    {
        proof {
            lemma_notif_refl(self);
            lemma_asg_facts(&self.assignment);
        }
        if clause.is_empty() {
            self.backjump(0);
            return;
        }
        let first = clause[0];
        if self.assignment.value(first) >= 0 {
            return;
        }
        let l0 = self.assignment.level_of(first.unsigned_abs() as usize);
        let l1 = if clause.len() >= 2 {
            self.assignment.level_of(clause[1].unsigned_abs() as usize)
        } else {
            0
        };
        proof { self.lemma_sorted_all_false(clause@); }
        if l0 == 0 {
            self.backjump(0);
            proof {
                lemma_sorted_after_backjump(&old(self).assignment, &self.assignment, 0, clause@);
                lemma_root_kept(&old(self).assignment, &self.assignment, abs_lit(first as int));
                lemma_false_kept_after_backjump(&old(self).assignment, &self.assignment, 0, first as int);
            }
            return;
        }
        if l1 < l0 {
            self.backjump(l0 - 1);
            proof {
                lemma_sorted_after_backjump(&old(self).assignment, &self.assignment, l0 - 1, clause@);
                lemma_unassigned_after_backjump(&old(self).assignment, &self.assignment, first as int, l0 - 1);
                lemma_on_trail_contains(&self.assignment, abs_lit(first as int));
            }
            return;
        }
        let ghost pre_backjump = *self;
        if l0 < self.assignment.cur_level() {
            self.backjump(l0);
            proof {
                lemma_sorted_after_backjump(&old(self).assignment, &self.assignment, l0 as int, clause@);
                lemma_false_kept_after_backjump(&old(self).assignment, &self.assignment, l0 as int, first as int);
                lemma_false_kept_after_backjump(&old(self).assignment, &self.assignment, l0 as int, clause@[1] as int);
            }
        }
        let ghost pre_cursor = *self;
        proof {
            lemma_level_u32(&self.assignment, abs_lit(first as int));
            self.lemma_false_level_open(first as int);
        }
        self.propagated = self.assignment.current_level_start();
        proof { pre_cursor.lemma_cursor_at_level_start(self, old(self)); }
    }

    /// Act on the external clause `ci`, with literals `clause` in watching order, which fits the
    /// watch invariant (`external_fit`): a true unit is moved to level 0, an unassigned unit or a
    /// first literal whose others are false is assigned, and a clause whose literals are all false
    /// is returned for conflict analysis.
    fn react_to_external(&mut self, ci: usize, clause: &[i32]) -> (outcome: ExternalPropOutcome)
        requires
            old(self).react_pre(ci as int, clause@),
            old(self).external_fit(clause@),
        ensures
            final(self).react_post(old(self), outcome),
            final(self).notif_kept(old(self)),
            final(self).watches == old(self).watches,
            final(self).propagated == old(self).propagated,
            level_start_view(&final(self).assignment) == level_start_view(&old(self).assignment),
            trail_extended(&old(self).assignment, &final(self).assignment),
            final(self).incremental.next_assumption == old(self).incremental.next_assumption,
            old(self).propagated as int <= trail_view(&old(self).assignment).len() ==>
                final(self).external_clause_complete(ci as int, outcome),
    {
        let ghost lits = db_view(&self.clauses)[ci as int].lits;
        proof {
            self.lemma_react_start(ci as int, clause@);
            lemma_asg_facts(&self.assignment);
        }
        if clause.is_empty() {
            proof { self.lemma_all_false_sorted(ci as int, clause@); }
            return ExternalPropOutcome::FalsifiedClause(ci);
        }
        if clause.len() == 1 {
            let lit = clause[0];
            let var = lit.unsigned_abs() as usize;
            let level_of_var = self.assignment.level_of(var);
            let value = self.assignment.value(lit);
            let ghost pre_unit = *self;
            if value == 1 {
                if level_of_var > 0 {
                    // Already true: just move it to level 0, in place.
                    self.assignment.move_to_level_0_with_reason(var, Reason::Clause(ci));
                    proof { pre_unit.lemma_unit_moved(self, ci, clause@); }
                }
                proof {
                    assert(lits =~= seq![lit as int]);
                    self.lemma_unit_true_at_root(ci as int, lit as int);
                }
                return ExternalPropOutcome::Ok;
            }
            if value == -1 {
                // False at the root: the formula is unsatisfiable.
                proof { self.lemma_all_false_sorted(ci as int, clause@); }
                return ExternalPropOutcome::FalsifiedClause(ci);
            }
            proof {
                lemma_unset(&self.assignment, lit as int);
                self.lemma_unit_implies(ci as int, clause@);
            }
            let ghost pre_assign = *self;
            self.assign_lit_as_implied_by(lit, ci);
            proof { pre_assign.lemma_unit_assigned(self, ci, clause@); }
            return ExternalPropOutcome::AssignmentChanged;
        }
        let first = clause[0];
        let second = clause[1];
        let first_value = self.assignment.value(first);
        if first_value < 0 {
            proof {
                self.lemma_all_false_sorted(ci as int, clause@);
                if cur_level_view(&self.assignment) > 0 {
                    self.lemma_conflict_ahead_of_cursor(lits);
                }
            }
            ExternalPropOutcome::FalsifiedClause(ci)
        } else if first_value == 0 && self.assignment.value(second) < 0 {
            proof {
                lemma_unset(&self.assignment, first as int);
                self.lemma_first_implied(ci as int, clause@);
            }
            let ghost pre_assign = *self;
            self.assign_lit_as_implied_by(first, ci);
            proof { pre_assign.lemma_first_assigned(self, ci, clause@); }
            ExternalPropOutcome::AssignmentChanged
        } else {
            proof {
                if self.propagated as int <= trail_view(&self.assignment).len() {
                    self.lemma_first_not_false_complete(lits);
                }
            }
            ExternalPropOutcome::Ok
        }
    }
}

/// A copy of `lits`.
fn copy_lits(lits: &[i32]) -> (c: Vec<i32>)
    ensures
        c@ == lits@,
{
    let mut c: Vec<i32> = Vec::with_capacity(lits.len());
    for &l in it: lits
        invariant
            c@ == lits@.subrange(0, it.index() as int),
    {
        proof {
            assert(l == lits@[it.index()]);
            assert(lits@.subrange(0, it.index() + 1) =~= lits@.subrange(0, it.index() as int).push(l));
        }
        c.push(l);
    }
    proof { assert(lits@.subrange(0, lits@.len() as int) =~= lits@); }
    c
}

/// The watching-order key of `lit`, higher first: a true literal at level `l` is
/// `2 * 2^32 + (u32::MAX - l)`, an unassigned one `2^32`, a false one at level `l` is `l`.
fn watch_key(a: &Assignment, lit: i32) -> (k: u64)
    requires
        a.known_lit(lit as int),
    ensures
        k as int == watch_key_spec(a, lit as int),
{
    let level = a.level_of(lit.unsigned_abs() as usize) as u64;
    match a.value(lit) {
        1 => 2 * 0x1_0000_0000 + (0xffff_ffff - level),
        0 => 0x1_0000_0000,
        _ => level,
    }
}

/// Clauses up to this length are sorted in place by insertion; longer ones by merging.
const SHORT_CLAUSE: usize = 16;

/// Sort `clause` by `watch_key`, highest first, keeping literals with equal keys in order. Each
/// key is computed once.
fn sort_for_watching(a: &Assignment, clause: &mut [i32])
    requires
        asg_wf(a),
        forall|k: int| 0 <= k < old(clause)@.len() ==> a.known_lit(#[trigger] old(clause)@[k] as int),
    ensures
        sort_for_watching_post(a, final(clause)@, old(clause)@),
{
    let n = clause.len();
    if n <= 1 {
        proof { lemma_short_sorted(a, clause@); }
        return;
    }
    if n <= SHORT_CLAUSE {
        let mut buf = [0u64; SHORT_CLAUSE];
        for k in 0..n
            invariant
                n == clause@.len(),
                n <= SHORT_CLAUSE,
                clause@ == old(clause)@,
                buf@.len() == SHORT_CLAUSE,
                forall|j: int| 0 <= j < k ==> #[trigger] buf@[j] as int == watch_key_spec(a, clause@[j] as int),
                forall|j: int| 0 <= j < n ==> a.known_lit(#[trigger] clause@[j] as int),
        {
            buf[k] = watch_key(a, clause[k]);
        }
        let ghost filled = buf@;
        let keys = &mut buf[..n];
        let ghost unsorted_keys = keys@;
        proof { lemma_keys_taken(a, clause@, filled, unsorted_keys, n as int); }
        super::msort::insertion_sort_by_key_desc(keys, clause);
        proof { lemma_pairs_sorted(a, old(clause)@, unsorted_keys, keys@, clause@); }
        return;
    }
    let mut keys: Vec<u64> = Vec::with_capacity(n);
    for &lit in it: clause.iter()
        invariant
            n == clause@.len(),
            clause@ == old(clause)@,
            keys@.len() == it.index(),
            forall|j: int| 0 <= j < it.index() ==> #[trigger] keys@[j] as int == watch_key_spec(a, clause@[j] as int),
            forall|j: int| 0 <= j < n ==> a.known_lit(#[trigger] clause@[j] as int),
    {
        proof { assert(lit == clause@[it.index() as int]); }
        keys.push(watch_key(a, lit));
    }
    let order = super::msort::sort_by_key_desc(&keys);
    let original = copy_lits(clause);
    for k in 0..n
        invariant
            n == clause@.len(),
            n == order@.len(),
            original@ == old(clause)@,
            original@.len() == n,
            super::msort::in_range(order@, n as int),
            forall|j: int| 0 <= j < k ==> #[trigger] clause@[j] == original@[order@[j] as int],
    {
        clause[k] = original[order[k]];
    }
    proof { lemma_order_sorted(a, original@, keys@, order@, clause@); }
}
} // verus!

use vstd::prelude::*;

verus! {
#[allow(unused_imports)]
use crate::proof::consistency::*;
#[allow(unused_imports)]
use crate::proof::equisat::*;
#[allow(unused_imports)]
use crate::specs::proof_semantics::*;
#[allow(unused_imports)]
use crate::proof::refutation::*;
#[allow(unused_imports)]
use crate::proof::trail::*;
#[allow(unused_imports)]
use crate::specs::satisfiability::*;
#[allow(unused_imports)]
use crate::specs::protocol::*;
#[allow(unused_imports)]
use super::add_clause::*;
#[allow(unused_imports)]
use super::assignment::*;
#[allow(unused_imports)]
use super::clausedb::*;
#[allow(unused_imports)]
use super::watch::*;
#[allow(unused_imports)]
use super::*;
#[allow(unused_imports)]
use ipasir_spec::notifications::*;
#[allow(unused_imports)]
use crate::proof::notifications::*;

// Claims nothing: it only counts a conflict in the stats.
#[allow(unsafe_code)]
pub(crate) assume_specification[ count_conflict ](stats: &mut crate::stats::Stats);

// Claims nothing: it only counts a propagated literal, and its reason clause, in the stats.
#[allow(unsafe_code)]
pub(crate) assume_specification[ count_external_reason ](stats: &mut crate::stats::Stats);

} // verus!

/// Count one conflict.
fn count_conflict(stats: &mut crate::stats::Stats) {
    stats.conflicts += 1;
}

/// Count one literal the propagator propagated, with its reason clause.
fn count_external_reason(stats: &mut crate::stats::Stats) {
    stats.external_reasons += 1;
}

verus! {

/// The propagator during a solve, with the queues of what its answers asked for that the solver
/// has not done yet: variables to observe (`vars`) and clauses to add (`clauses`).
#[allow(dead_code)]
pub(crate) struct Connected<P: ExternalPropagator> {
    prop: P,
    vars: Vec<usize>,
    clauses: VecDeque<Vec<i32>>,
    /// The propagator's clauses the solver added since the solve started
    added_to_solver: Ghost<Seq<Clause>>,
    /// The clauses the propagator had returned when the solve started.
    returned_at_start: Ghost<Seq<Clause>>,
    /// The same clauses, with their forgettable flags.
    returned_with_flags_at_start: Ghost<Seq<(Clause, bool)>>,
    /// The clauses still to add when the solve started.
    pending_at_start: Ghost<Seq<Clause>>,
    /// The variables the propagator observed when the solve started.
    observed_at_start: Ghost<ISet<int>>,
    /// The notifications the propagator had received when the solve started.
    notified_at_start: Ghost<Seq<Notification>>,
}

impl<P: ExternalPropagator> Connected<P> {
    /// Start a solve with `prop`, the variables `vars` still to observe and the clauses `clauses`
    /// still to add.
    pub(crate) fn new(prop: P, vars: Vec<usize>, clauses: VecDeque<Vec<i32>>) -> (c: Connected<P>)
        requires
            all_vars(vars@),
            all_wf(clauses@),
            forall|v: int| #[trigger] var_view(vars@).contains(v) ==> prop.observed_variables().contains(v),
        ensures
            c.wf(),
            c.prop() == prop,
            c.queued() == var_view(vars@),
            c.pending_clauses() == view(clauses@),
            c.added_to_solver() == Seq::<Clause>::empty(),
            c.returned_at_start() == returned_clauses(prop.external_clauses_added()),
            c.returned_with_flags_at_start() == prop.external_clauses_added(),
            c.pending_at_start() == view(clauses@),
            c.observed_at_start() == prop.observed_variables(),
            c.notified_at_start() == prop.notifications_received(),
    {
        let ghost r = returned_clauses(prop.external_clauses_added());
        proof {
            assert(r.subrange(0, r.len() as int) =~= r);
            assert(Seq::<Clause>::empty() + view(clauses@) =~= view(clauses@) + r.skip(r.len() as int));
            let n = prop.notifications_received();
            assert(n.subrange(0, n.len() as int) =~= n);
            let a = prop.external_clauses_added();
            assert(a.subrange(0, a.len() as int) =~= a);
        }
        Connected {
            prop,
            vars,
            clauses,
            added_to_solver: Ghost(Seq::empty()),
            returned_at_start: Ghost(r),
            returned_with_flags_at_start: Ghost(prop.external_clauses_added()),
            pending_at_start: Ghost(view(clauses@)),
            observed_at_start: Ghost(prop.observed_variables()),
            notified_at_start: Ghost(prop.notifications_received()),
        }
    }

    /// End the solve: the propagator, the variables still to observe and the clauses still to add.
    pub(crate) fn into_parts(self) -> (r: (P, Vec<usize>, Vec<Vec<i32>>))
        requires
            self.wf(),
        ensures
            r.0 == self.prop(),
            var_view(r.1@) == self.queued(),
            view(r.2@) == self.pending_clauses(),
            all_vars(r.1@),
            all_wf(r.2@),
            forall|v: int| #[trigger] var_view(r.1@).contains(v) ==> r.0.observed_variables().contains(v),
    {
        let ghost pending = self.clauses@;
        let mut queue = self.clauses;
        let mut clauses = Vec::new();
        while !queue.is_empty()
            invariant
                clauses@ + queue@ == pending,
            decreases queue.len(),
        {
            if let Some(c) = queue.pop_front() {
                clauses.push(c);
                proof { assert(clauses@ + queue@ =~= pending); }
            }
        }
        proof {
            assert(clauses@ =~= pending);
        }
        (self.prop, self.vars, clauses)
    }

    /// Whether nothing is left to observe or add.
    pub(crate) fn is_quiet(&self) -> (r: bool)
        ensures
            r == self.quiet(),
    {
        self.vars.is_empty() && self.clauses.is_empty()
    }

    /// Whether a clause is left to add.
    pub(crate) fn has_pending_clauses(&self) -> (r: bool)
        ensures
            r == (self.pending_clauses().len() > 0),
    {
        !self.clauses.is_empty()
    }

    /// Take the variables to observe.
    pub(crate) fn take_vars(&mut self) -> (r: Vec<usize>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            var_view(r@) == old(self).queued(),
            all_vars(r@),
            forall|v: int| #[trigger] var_view(r@).contains(v) ==> old(self).observed().contains(v),
            final(self).queued().len() == 0,
            final(self).prop() == old(self).prop(),
            final(self).pending_clauses() == old(self).pending_clauses(),
            final(self).added_to_solver() == old(self).added_to_solver(),
            final(self).returned_at_start() == old(self).returned_at_start(),
            final(self).returned_with_flags_at_start() == old(self).returned_with_flags_at_start(),
            final(self).pending_at_start() == old(self).pending_at_start(),
            final(self).observed_at_start() == old(self).observed_at_start(),
            final(self).notified_at_start() == old(self).notified_at_start(),
    {
        let r = std::mem::take(&mut self.vars);
        proof { assert(var_view(self.vars@) =~= Seq::<int>::empty()); }
        r
    }

    /// Take the first clause to add, if any.
    pub(crate) fn take_clause(&mut self) -> (r: Option<Vec<i32>>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).prop() == old(self).prop(),
            final(self).queued() == old(self).queued(),
            final(self).returned_at_start() == old(self).returned_at_start(),
            final(self).returned_with_flags_at_start() == old(self).returned_with_flags_at_start(),
            final(self).pending_at_start() == old(self).pending_at_start(),
            final(self).observed_at_start() == old(self).observed_at_start(),
            final(self).notified_at_start() == old(self).notified_at_start(),
            r is None <==> old(self).pending_clauses().len() == 0,
            r is None ==> *final(self) == *old(self),
            r matches Some(c) ==> {
                &&& crate::internal::add_clause::lits_wf(c@)
                &&& view_clause(c@) == old(self).pending_clauses()[0]
                &&& final(self).pending_clauses() == old(self).pending_clauses().skip(1)
                &&& final(self).added_to_solver() == old(self).added_to_solver().push(view_clause(c@))
            },
    {
        if self.clauses.is_empty() {
            return None;
        }
        let ghost c0 = self.clauses@;
        let c = self.clauses.pop_front()?;
        self.added_to_solver = Ghost(self.added_to_solver@.push(view_clause(c@)));
        proof {
            assert(view(self.clauses@) =~= view(c0).skip(1));
            assert(self.added_to_solver@ + view(self.clauses@) =~= old(self).added_to_solver@ + view(c0));
        }
        Some(c)
    }

    /// Tell the propagator about `lits`.
    pub(crate) fn notify_assignment(&mut self, lits: &[i32])
        requires
            old(self).wf(),
            lits_unassigned(old(self).notifications_received(), lits@),
            forall|i: int| 0 <= i < lits@.len() ==> old(self).observed().contains(var_of(#[trigger] lits@[i] as int)),
        ensures
            final(self).wf(),
            final(self).answered(*old(self)),
            final(self).notifications_received() == old(self).notifications_received().push(Notification::Assigned { lits: lits@ }),
            final(self).accepted_model() is None,
    {
        let ghost p0 = self.prop;
        let r = self.prop.notify_assignment(lits);
        self.queue_propagator_response(r, Ghost(p0));
    }

    /// Tell the propagator that a new decision level started.
    pub(crate) fn notify_new_decision_level(&mut self)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).answered(*old(self)),
            final(self).notifications_received() == old(self).notifications_received().push(Notification::NewLevel),
            final(self).accepted_model() is None,
    {
        let ghost p0 = self.prop;
        let r = self.prop.notify_new_decision_level();
        self.queue_propagator_response(r, Ghost(p0));
    }

    /// Tell the propagator that the solver backtracked to `new_level`.
    pub(crate) fn notify_backtrack(&mut self, new_level: usize)
        requires
            old(self).wf(),
            0 <= new_level < view_levels(old(self).notifications_received()).len() - 1,
        ensures
            final(self).wf(),
            final(self).answered(*old(self)),
            final(self).notifications_received() == old(self).notifications_received().push(Notification::Backtrack { level: new_level as int }),
            final(self).accepted_model() is None,
    {
        let ghost p0 = self.prop;
        let r = self.prop.notify_backtrack(new_level);
        self.queue_propagator_response(r, Ghost(p0));
    }

    /// Ask the propagator to check `model`; whether it accepted it.
    pub(crate) fn cb_check_found_model(&mut self, model: &[i32]) -> (r: bool)
        requires
            old(self).wf(),
            model_is_view(old(self).notifications_received(), model@),
            forall|v: int| #[trigger] old(self).observed().contains(v)
                ==> exists|k: int| 0 <= k < model@.len() && var_of(#[trigger] model@[k] as int) == v,
        ensures
            final(self).wf(),
            final(self).answered(*old(self)),
            final(self).notifications_received() == old(self).notifications_received(),
            final(self).accepted_model() == if r { Some(model@) } else { None },
    {
        let ghost p0 = self.prop;
        proof {
            assert forall|v: int| #[trigger] self.prop.observed_variables().contains(v)
                implies exists|k: int| 0 <= k < model@.len() && var_of(#[trigger] model@[k] as int) == v by {
                assert(old(self).observed().contains(v));
            }
        }
        match self.prop.cb_check_found_model(model) {
            CheckFoundModelOutcome::Accept => {
                proof { lemma_queued_nothing(self.prop, p0); }
                true
            },
            CheckFoundModelOutcome::Reject(resp) => {
                if resp.new_external_clauses.is_empty() && resp.new_observed_vars.is_empty() {
                    panic_unexplained_rejection();
                }
                self.queue_propagator_response(resp, Ghost(p0));
                false
            },
        }
    }

    /// Ask the propagator for a decision; `0` lets the solver choose.
    pub(crate) fn cb_decide(&mut self) -> (lit: i32)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).answered(*old(self)),
            final(self).notifications_received() == old(self).notifications_received(),
            final(self).accepted_model() == old(self).accepted_model(),
    {
        let ghost p0 = self.prop;
        let r = self.prop.cb_decide();
        self.queue_propagator_response(r.r, Ghost(p0));
        r.lit.unwrap_or(0)
    }

    /// Ask the propagator for propagations: whether it answered with anything, and the literal it
    /// propagated, if any.
    pub(crate) fn cb_propagate(&mut self) -> (r: (bool, Option<i32>))
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).answered(*old(self)),
            final(self).notifications_received() == old(self).notifications_received(),
            final(self).accepted_model() == old(self).accepted_model(),
            !r.0 ==> final(self).queued() == old(self).queued() && final(self).pending_clauses() == old(self).pending_clauses(),
            r.1 matches Some(l) ==> is_lit(l) && old(self).observed().contains(var_of(l as int)),
    {
        let ghost p0 = self.prop;
        let r = self.prop.cb_propagate();
        let any = !r.r.new_external_clauses.is_empty() || !r.r.new_observed_vars.is_empty();
        if let Some(lit) = r.lit {
            if !has_reason(&r.r.new_external_clauses, lit) {
                panic_no_reason(lit);
            }
            proof {
                let k = choose|k: int| 0 <= k < r.r.new_external_clauses@.len() && (#[trigger] r.r.new_external_clauses@[k]).lits@.contains(lit);
                assert(r.r.new_external_clauses@[k].well_formed());
            }
        }
        let lit = r.lit;
        self.queue_propagator_response(r.r, Ghost(p0));
        (any, lit)
    }

    /// Queue what the response `resp` asks for. `p0` is the propagator before the call that
    /// answered with `resp`.
    fn queue_propagator_response(&mut self, resp: CallbackResponse, Ghost(p0): Ghost<P>)
        requires
            resp.well_formed(),
            (Connected { prop: p0, ..*old(self) }).wf(),
            old(self).prop.observed_variables() == p0.observed_variables().union(resp.new_vars_to_observe()),
            old(self).prop.external_clauses_added() == p0.external_clauses_added() + resp.new_clauses_to_add(),
            p0.notifications_received().is_prefix_of(old(self).prop.notifications_received()),
        ensures
            final(self).wf(),
            final(self).prop == old(self).prop,
            final(self).answered(Connected { prop: p0, ..*old(self) }),
            resp.is_empty_response() ==> final(self).queued() == old(self).queued()
                && final(self).pending_clauses() == old(self).pending_clauses(),
    {
        let ghost (v0, c0) = (self.vars@, self.clauses@);
        let mut i = 0;
        while i < resp.new_observed_vars.len()
            invariant
                i <= resp.new_observed_vars@.len(),
                resp.well_formed(),
                self.clauses@ == c0,
                self.vars@ == v0 + resp.new_observed_vars@.subrange(0, i as int).map_values(|v: i32| v as usize),
            decreases resp.new_observed_vars.len() - i,
        {
            let v = resp.new_observed_vars[i];
            panic_if_not_variable(v);
            self.vars.push(v as usize);
            i += 1;
            proof {
                assert(resp.new_observed_vars@.subrange(0, i as int).map_values(|v: i32| v as usize)
                    =~= resp.new_observed_vars@.subrange(0, (i - 1) as int).map_values(|v: i32| v as usize).push(v as usize));
            }
        }
        proof { assert(resp.new_observed_vars@.subrange(0, i as int) =~= resp.new_observed_vars@); }
        let ghost v1 = self.vars@;
        let mut k = 0;
        while k < resp.new_external_clauses.len()
            invariant
                k <= resp.new_external_clauses@.len(),
                resp.well_formed(),
                self.vars@ == v1,
                self.clauses@.len() == c0.len() + k,
                forall|j: int| 0 <= j < c0.len() ==> #[trigger] self.clauses@[j] == c0[j],
                forall|j: int| 0 <= j < k ==> #[trigger] self.clauses@[c0.len() + j]@ == resp.new_external_clauses@[j].lits@,
            decreases resp.new_external_clauses.len() - k,
        {
            check_lits(resp.new_external_clauses[k].lits.as_slice());
            let c = copy_lits(resp.new_external_clauses[k].lits.as_slice());
            self.clauses.push_back(c);
            k += 1;
        }
        proof {
            let old_c = Connected { prop: p0, ..*old(self) };
            lemma_queued_propagator_response(v0, self.vars@, c0, self.clauses@, resp, p0, self.prop);
            let r0 = returned_clauses(p0.external_clauses_added());
            let r1 = returned_clauses(self.prop.external_clauses_added());
            lemma_returned_append(p0.external_clauses_added(), resp.new_clauses_to_add());
            let n = self.returned_at_start@.len() as int;
            assert(r1.subrange(0, n) =~= r0.subrange(0, n));
            assert(r1.skip(n) =~= r0.skip(n) + returned_clauses(resp.new_clauses_to_add()));
            assert(self.added_to_solver@ + view(self.clauses@) =~= (self.added_to_solver@ + view(c0)) + returned_clauses(resp.new_clauses_to_add()));
            assert(old_c.pending_clauses().is_prefix_of(self.pending_clauses())) by {
                assert(view(self.clauses@).subrange(0, view(c0).len() as int) =~= view(c0));
            }
            assert forall|k: int| 0 <= k < self.clauses@.len() implies crate::internal::add_clause::lits_wf(#[trigger] self.clauses@[k]@) by {
                if k >= c0.len() {
                    let j = k - c0.len();
                    assert(self.clauses@[c0.len() + j]@ == resp.new_external_clauses@[j].lits@);
                    assert(resp.new_external_clauses@[j].well_formed());
                    assert forall|i: int| 0 <= i < self.clauses@[k]@.len() implies #[trigger] self.clauses@[k]@[i] != 0 && self.clauses@[k]@[i] != i32::MIN by {
                        assert(is_lit(resp.new_external_clauses@[j].lits@[i]));
                    }
                } else {
                    assert(self.clauses@[k] == c0[k]);
                }
            }
            let a0 = p0.external_clauses_added();
            let a1 = self.prop.external_clauses_added();
            assert(a1.subrange(0, self.returned_with_flags_at_start@.len() as int) =~= a0.subrange(0, self.returned_with_flags_at_start@.len() as int));
            let n0 = p0.notifications_received();
            let n1 = self.prop.notifications_received();
            assert(n1.subrange(0, self.notified_at_start@.len() as int) =~= n0.subrange(0, self.notified_at_start@.len() as int));
            let r = returned_clauses(self.prop.external_clauses_added());
            assert(all_vars(self.vars@));
            assert(all_wf(self.clauses@));
            assert(forall|v: int| #[trigger] var_view(self.vars@).contains(v) ==> self.prop.observed_variables().contains(v));
            assert(self.returned_at_start@.is_prefix_of(r));
            assert(self.added_to_solver@ + view(self.clauses@) == self.pending_at_start@ + r.skip(self.returned_at_start@.len() as int));
            assert(self.observed_at_start@.subset_of(self.prop.observed_variables()));
            assert(self.notified_at_start@.is_prefix_of(self.prop.notifications_received()));
        }
    }
}

/// Whether one of `clauses` contains `lit`.
fn has_reason(clauses: &Vec<ExternalClause>, lit: i32) -> (r: bool)
    ensures
        r <==> exists|k: int| 0 <= k < clauses@.len() && (#[trigger] clauses@[k]).lits@.contains(lit),
{
    for c in it: clauses
        invariant
            forall|k: int| 0 <= k < it.index() ==> !(#[trigger] clauses@[k]).lits@.contains(lit),
    {
        proof { assert(*c == clauses@[it.index()]); }
        if super::assume::contains_lit(c.lits.as_slice(), lit) {
            return true;
        }
    }
    false
}

/// Panics when `cb_propagate` returns `lit` with no clause that contains it.
#[verifier::external_body]
fn panic_no_reason(lit: i32)
    requires
        false,
{
    panic!("cb_propagate returned {lit} without a reason clause that contains it")
}

/// Panics when `cb_propagate` returns `lit` of a variable that is not observed.
#[verifier::external_body]
fn panic_unobserved_propagation(lit: i32)
    requires
        false,
{
    panic!("cb_propagate returned {lit}, which is not observed")
}

/// Panics when `cb_check_found_model` rejects the model without adding a clause or observing a
/// variable.
#[verifier::external_body]
fn panic_unexplained_rejection()
    requires
        false,
{
    panic!("cb_check_found_model rejected the model without adding a clause or observing a variable")
}

} // verus!

verus! {
impl Internal {
    /// What `prepare_external_clause` guarantees, from `old`: the invariant holds, and only the
    /// assignment, the decision heap, the propagation cursor and the notification state changed.
    pub(crate) open spec fn prepared_from(&self, old: &Internal) -> bool {
        &&& self.cdcl_invariant()
        &&& self.clauses == old.clauses
        &&& self.watches == old.watches
        &&& self.next_clause_id == old.next_clause_id
        &&& self.num_vars == old.num_vars
        &&& self.learned == old.learned
        &&& self.root_conflict == old.root_conflict
        &&& self.search_state == old.search_state
        &&& self.incremental.assumptions == old.incremental.assumptions
        &&& self.used == old.used
    }

    /// The external clause `c` (in watching order) fits the watch invariant once it is added: its
    /// first literal is not false; or every literal is false at the root (or there is none) and the
    /// solver is at the root; or its first two literals are false at the current level, which
    /// starts at the propagation cursor.
    pub(crate) open spec fn external_fit(&self, c: Seq<i32>) -> bool {
        let a = &self.assignment;
        let t = trail_view(a);
        ||| c.len() == 0 && cur_level_view(a) == 0
        ||| c.len() > 0 && !t.contains(-(c[0] as int))
        ||| c.len() > 0 && level_view(a, abs_lit(c[0] as int)) == 0 && cur_level_view(a) == 0
        ||| c.len() >= 2 && t.contains(-(c[0] as int)) && t.contains(-(c[1] as int))
            && level_view(a, abs_lit(c[0] as int)) == cur_level_view(a)
            && level_view(a, abs_lit(c[1] as int)) == cur_level_view(a)
            && cur_level_view(a) > 0
            && self.propagated as int == level_start_view(a).last()
    }

    /// Clause `ci` meets the watch invariant (`clause_watch_complete`), unless `outcome` is a
    /// clause falsified at the root.
    pub(crate) open spec fn external_clause_complete(&self, ci: int, outcome: ExternalPropOutcome) -> bool {
        let a = &self.assignment;
        ||| outcome is FalsifiedClause && cur_level_view(a) == 0
        ||| clause_watch_complete(
            trail_view(a),
            trail_levels(a),
            level_start_view(a),
            self.propagated as int,
            db_view(&self.clauses)[ci].lits,
        )
    }

    /// What `add_external_clause` guarantees, from `old`: the search can go on, `lits` is recorded
    /// as the next input clause, the root conflict is unchanged, no variable is lost, and a
    /// returned falsified clause is false.
    pub(crate) open spec fn external_added(
        &self,
        old: &Internal,
        rec: &ProofRecorder<'_>,
        rec0: &ProofRecorder<'_>,
        lits: Seq<i32>,
        outcome: ExternalPropOutcome,
    ) -> bool {
        &&& self.cdcl_invariant()
        &&& self.watches_complete_unless_refuted()
            || outcome is FalsifiedClause && cur_level_view(&self.assignment) == 0
        &&& self.proof_consistent(rec)
        &&& input_recorded_from(rec, rec0, view_clause(lits))
        &&& self.root_conflict == old.root_conflict
        &&& self.num_vars >= old.num_vars
        &&& self.assumptions_placed_kept(old)
        &&& self.search_state == old.search_state
        &&& outcome matches ExternalPropOutcome::FalsifiedClause(c) ==>
            conflict_wf(trail_view(&self.assignment), db_view(&self.clauses), c as int)
    }

    /// What `react_to_external` needs: the invariant holds, and clause `ci` is live, has the
    /// literals `clause`, in watching order.
    pub(crate) open spec fn react_pre(&self, ci: int, clause: Seq<i32>) -> bool {
        &&& self.cdcl_invariant()
        &&& 0 <= ci < db_view(&self.clauses).len()
        &&& !db_view(&self.clauses)[ci].deleted
        &&& db_view(&self.clauses)[ci].lits == view_clause(clause)
        &&& watch_sorted(&self.assignment, clause)
    }

    /// What `react_to_external` guarantees, from `old`: the invariant holds, the clause DB, the next
    /// ID, the variables and the root conflict are unchanged, and a returned falsified clause is
    /// false.
    pub(crate) open spec fn react_post(&self, old: &Internal, outcome: ExternalPropOutcome) -> bool {
        &&& self.cdcl_invariant()
        &&& self.clauses == old.clauses
        &&& self.next_clause_id == old.next_clause_id
        &&& self.num_vars == old.num_vars
        &&& self.root_conflict == old.root_conflict
        &&& self.search_state == old.search_state
        &&& outcome matches ExternalPropOutcome::FalsifiedClause(c) ==>
            conflict_wf(trail_view(&self.assignment), db_view(&self.clauses), c as int)
    }

    /// What `notify_assignments` guarantees, from `old`: only the notification state changed, and
    /// not which variables are observed.
    pub(crate) open spec fn notified_from(&self, old: &Internal) -> bool {
        &&& *self == (Internal { incremental: self.incremental, ..*old })
        &&& self.incremental.observed == old.incremental.observed
        &&& self.incremental.next_assumption == old.incremental.next_assumption
    }

    /// The observed variables.
    pub(crate) open spec fn observed_set(&self) -> ISet<int> {
        ISet::new(|v: int| 0 <= v < self.incremental.observed@.len() && self.incremental.observed@[v])
    }

    /// Every variable observed in `old` is still observed.
    pub(crate) open spec fn observed_grew(&self, old: &Internal) -> bool {
        forall|v: int| #[trigger] old.observed_set().contains(v) ==> self.observed_set().contains(v)
    }

    /// Every variable assigned now was assigned in `old`.
    pub(crate) open spec fn assigned_shrank(&self, old: &Internal) -> bool {
        forall|v: int| #[trigger] on_trail(&self.assignment, v) ==> on_trail(&old.assignment, v)
    }

    /// The protocol's control state at a callback of the search: solving in the search's IPASIR-UP
    /// state, with a propagator connected and no callback running.
    pub(crate) open spec fn search_control(&self) -> ProtocolState {
        ProtocolState {
            solver_state: SolverState::Solving(self.search_state@),
            external_propagator_connected: true,
            callback_in_progress: None,
        }
    }

    /// The propagator has something left to hear (see `notifications_pending`).
    pub(crate) open spec fn notifications_pending_spec(&self) -> bool {
        ||| cur_level_view(&self.assignment) < self.incremental.notified_level
        ||| self.incremental.notified < trail_view(&self.assignment).len()
        ||| self.incremental.assigned_at_root_but_not_yet_notified@.len() > 0
    }

    /// During a round of external propagation, from `s0` and `rec0`: the search can go on, input
    /// clauses were only appended, the root conflict is unchanged, and no variable is lost.
    #[verifier::inline]
    pub(crate) open spec fn external_round_inv(&self, s0: &Internal, rec: &ProofRecorder<'_>, rec0: &ProofRecorder<'_>) -> bool {
        &&& self.cdcl_invariant()
        &&& self.watches_complete_unless_refuted()
        &&& self.proof_consistent(rec)
        &&& inputs_grown_from(rec, rec0)
        &&& self.root_conflict == s0.root_conflict
        &&& self.num_vars >= s0.num_vars
        &&& self.assumptions_placed_kept(s0)
    }

    /// What `external_propagate` guarantees: as during the round, except that the watches need not
    /// be complete when the result is a clause falsified at the root; and a returned falsified
    /// clause is false.
    pub(crate) open spec fn external_round_post(
        &self,
        s0: &Internal,
        rec: &ProofRecorder<'_>,
        rec0: &ProofRecorder<'_>,
        outcome: ExternalPropOutcome,
    ) -> bool {
        &&& self.cdcl_invariant()
        &&& self.watches_complete_unless_refuted()
            || outcome is FalsifiedClause && cur_level_view(&self.assignment) == 0
        &&& self.proof_consistent(rec)
        &&& inputs_grown_from(rec, rec0)
        &&& self.root_conflict == s0.root_conflict
        &&& self.num_vars >= s0.num_vars
        &&& self.assumptions_placed_kept(s0)
        &&& outcome matches ExternalPropOutcome::FalsifiedClause(c) ==>
            conflict_wf(trail_view(&self.assignment), db_view(&self.clauses), c as int)
    }

    /// Literal `l` is observed: its variable is.
    pub(crate) open spec fn observed_lit(&self, l: int) -> bool {
        self.incremental.observed@[abs_lit(l)]
    }

    /// Literal `l`, in the view at level `k`, is an observed trail literal before the notified
    /// position, in the region of level `k`.
    pub(crate) open spec fn view_lit_ok(&self, l: i32, k: int) -> bool {
        exists|p: int| 0 <= p < self.incremental.notified && #[trigger] trail_view(&self.assignment)[p] == l as int
            && in_level(level_start_view(&self.assignment), p, k) && self.observed_lit(l as int)
    }

    /// The observed trail literal at `p` is queued, or in the view at the level of its region.
    pub(crate) open spec fn position_notified(&self, vl: Seq<Seq<i32>>, p: int) -> bool {
        let l = trail_view(&self.assignment)[p] as i32;
        ||| self.incremental.assigned_at_root_but_not_yet_notified@.contains(l)
        ||| exists|k: int| in_level(level_start_view(&self.assignment), p, k) && #[trigger] vl[k].contains(l)
    }

    /// A queued root literal: an observed trail literal before the notified position, in no level
    /// of the view up to the current one.
    pub(crate) open spec fn queued_ok(&self, vl: Seq<Seq<i32>>, l: i32) -> bool {
        &&& exists|p: int| 0 <= p < self.incremental.notified && #[trigger] trail_view(&self.assignment)[p] == l as int
        &&& self.observed_lit(l as int)
        &&& forall|k: int| 0 <= k <= level_start_view(&self.assignment).len() ==> !(#[trigger] vl[k]).contains(l)
    }

    /// **The notification invariant**, against the notifications the propagator received
    /// (`notifications_received`):
    /// - the view has a level for each notified level, at least the current level;
    /// - every literal of the view at a level up to the current one is an observed trail literal
    ///   before the notified position, in the region of that level;
    /// - every observed trail literal before the notified position is in the view at the level
    ///   of its region, or queued to be notified (a root literal observed late);
    /// - queued literals are distinct, not yet in the view, and only queued at the root;
    /// - the notified position is inside the trail and at or after the current level's start.
    pub(crate) open spec fn notif_inv(&self, notifications: Seq<Notification>) -> bool {
        self.view_inv(view_levels(notifications))
    }

    /// The notification invariant, against the view levels `vl`.
    pub(crate) open spec fn view_inv(&self, vl: Seq<Seq<i32>>) -> bool {
        let t = trail_view(&self.assignment);
        let ls = level_start_view(&self.assignment);
        let inc = self.incremental;
        let n = inc.notified as int;
        let q = inc.assigned_at_root_but_not_yet_notified@;
        &&& vl.len() == inc.notified_level + 1
        &&& ls.len() <= inc.notified_level
        &&& n <= t.len()
        &&& ls.len() >= 1 ==> ls[ls.len() - 1] <= n
        &&& forall|k: int, i: int| 0 <= k <= ls.len() && 0 <= i < vl[k].len() ==> self.view_lit_ok(#[trigger] vl[k][i], k)
        &&& forall|p: int| 0 <= p < n && self.observed_lit(#[trigger] t[p]) ==> self.position_notified(vl, p)
        &&& forall|i: int| 0 <= i < q.len() ==> self.queued_ok(vl, #[trigger] q[i])
        &&& q.no_duplicates()
        &&& q.len() > 0 ==> ls.len() == 0
    }

    /// The notification invariant holds against what a connected propagator was told, `q` is
    /// well formed, and its observed variables are those the solver observes or still has queued
    /// (`observed_matches_propagator`).
    pub(crate) open spec fn prop_ok<P: ExternalPropagator>(&self, p: Option<Connected<P>>) -> bool {
        match p {
            Some(q) => self.notif_inv(q.notifications_received()) && q.wf() && self.observed_matches_propagator(q),
            None => true,
        }
    }

    /// The propagator `q` observes the variables the solver observes or still has queued.
    pub(crate) open spec fn observed_matches_propagator<P: ExternalPropagator>(&self, q: Connected<P>) -> bool {
        &&& forall|v: int| #[trigger] q.observed().contains(v) ==> self.observed_set().contains(v) || q.queued().contains(v)
        &&& forall|v: int| #[trigger] self.observed_set().contains(v) ==> q.observed().contains(v)
    }

    /// Whatever the propagator was told, the notification invariant carries from `old` to `self`,
    /// and the observed variables are unchanged.
    pub(crate) open spec fn notif_kept(&self, old: &Internal) -> bool {
        &&& self.notif_grown(old)
        &&& old.observed_grew(self)
    }

    /// As `notif_kept`, but more variables may be observed.
    pub(crate) open spec fn notif_grown(&self, old: &Internal) -> bool {
        &&& forall|notifications: Seq<Notification>| #[trigger] old.notif_inv(notifications) ==> self.notif_inv(notifications)
        &&& self.observed_grew(old)
        &&& forall|v: int| #[trigger] old.used_set().contains(v) ==> self.used_set().contains(v)
        &&& old.observed_used() ==> self.observed_used()
    }

    /// Nothing is left to observe or add, the propagator `q` accepted a model whose literals all
    /// hold, that is the assignment it was told of, and that assigns every observed variable, and
    /// the solver observes every variable `q` observes.
    pub(crate) open spec fn model_accepted<P: ExternalPropagator>(&self, q: Connected<P>) -> bool {
        &&& q.quiet()
        &&& q.accepted_model() matches Some(m) && {
            &&& forall|k: int| 0 <= k < m.len() ==> #[trigger] m[k] != 0 && m[k] != i32::MIN && self.holds(m[k] as int)
            &&& forall|v: int| #[trigger] self.observed_set().contains(v)
                ==> exists|k: int| 0 <= k < m.len() && var_of(m[k] as int) == v
            &&& model_is_view(q.notifications_received(), m)
        }
        &&& forall|v: int| #[trigger] q.observed().contains(v) ==> self.observed_set().contains(v)
    }

    /// `model_accepted` for the propagator in `p`, if any.
    pub(crate) open spec fn model_accepted_by<P: ExternalPropagator>(&self, p: Option<Connected<P>>) -> bool {
        match p {
            Some(q) => self.model_accepted(q),
            None => true,
        }
    }

    /// The observed variables of `old` are still observed, and if every observed variable of
    /// `old` was used, every observed variable is used.
    pub(crate) open spec fn observed_kept(&self, old: &Internal) -> bool {
        &&& self.observed_grew(old)
        &&& old.observed_used() ==> self.observed_used()
    }

    /// Every observed variable is a used variable.
    pub(crate) open spec fn observed_used(&self) -> bool {
        forall|v: int| #[trigger] self.observed_set().contains(v) ==> self.used_set().contains(v)
    }

    /// Only appended to the trail since `old`, at the same level starts; the notification
    /// cursors and queue are the same, and so is whether each literal before the notified
    /// position is observed.
    pub(crate) open spec fn notif_frame(&self, old: &Internal) -> bool {
        let t0 = trail_view(&old.assignment);
        let t1 = trail_view(&self.assignment);
        &&& t0.len() <= t1.len()
        &&& forall|p: int| 0 <= p < t0.len() ==> #[trigger] t1[p] == t0[p]
        &&& level_start_view(&self.assignment) == level_start_view(&old.assignment)
        &&& self.incremental.notified == old.incremental.notified
        &&& self.incremental.notified_level == old.incremental.notified_level
        &&& self.incremental.assigned_at_root_but_not_yet_notified == old.incremental.assigned_at_root_but_not_yet_notified
        &&& forall|p: int| 0 <= p < old.incremental.notified && p < t0.len() ==>
            #[trigger] self.observed_lit(t0[p]) == old.observed_lit(t0[p])
        &&& self.observed_grew(old)
        &&& old.observed_grew(self)
        &&& forall|v: int| #[trigger] old.used_set().contains(v) ==> self.used_set().contains(v)
    }

    /// The queued literals are trail literals before the notified position.
    pub(crate) open spec fn notif_inv_q(&self) -> bool {
        let q = self.incremental.assigned_at_root_but_not_yet_notified@;
        forall|j: int| 0 <= j < q.len() ==> self.before_notified(#[trigger] q[j])
    }

    /// `l` is on the trail before the notified position.
    pub(crate) open spec fn before_notified(&self, l: i32) -> bool {
        exists|p: int| 0 <= p < self.incremental.notified && #[trigger] trail_view(&self.assignment)[p] == l as int
    }

    /// `assigned` is the queue followed by distinct observed trail literals at positions from the
    /// notified one up to `k`, and holds every observed trail literal there.
    pub(crate) open spec fn assigned_ok(&self, assigned: Seq<i32>, k: int) -> bool {
        let t = trail_view(&self.assignment);
        let q = self.incremental.assigned_at_root_but_not_yet_notified@;
        let n0 = self.incremental.notified as int;
        &&& n0 <= k <= t.len()
        &&& q.len() <= assigned.len()
        &&& forall|j: int| 0 <= j < q.len() ==> #[trigger] assigned[j] == q[j]
        &&& forall|j: int| q.len() <= j < assigned.len() ==> self.observed_in(#[trigger] assigned[j], n0, k)
        &&& forall|p: int| n0 <= p < k && self.observed_lit(#[trigger] t[p]) ==> assigned.contains(t[p] as i32)
        &&& assigned.no_duplicates()
    }

    /// `l` is an observed trail literal at a position in `[i, k)`.
    pub(crate) open spec fn observed_in(&self, l: i32, i: int, k: int) -> bool {
        exists|p: int| i <= p < k && #[trigger] trail_view(&self.assignment)[p] == l as int && self.observed_lit(l as int)
    }

    /// Literal `l` is true and observed.
    pub(crate) open spec fn observed_true(&self, l: i32) -> bool {
        &&& trail_view(&self.assignment).contains(l as int)
        &&& self.observed_lit(l as int)
    }

    /// While `observed_model` is at variable `v`: `model` holds exactly the true literals of the
    /// observed variables below `v`, in increasing variable order.
    #[verifier::inline]
    pub(crate) open spec fn observed_model_inv(&self, model: Seq<i32>, v: int) -> bool {
        &&& 1 <= v <= self.num_vars + 1
        &&& forall|l: i32| #[trigger] model.contains(l) <==> (self.observed_true(l) && abs_i32(l) < v)
        &&& forall|i: int, j: int| 0 <= i < j < model.len() ==> abs_i32(#[trigger] model[i]) < abs_i32(#[trigger] model[j])
        &&& forall|i: int| 0 <= i < model.len() ==> 1 <= abs_i32(#[trigger] model[i]) < v
    }
}

/// The watching-order key of `l` (see `watch_key`).
pub(crate) open spec fn watch_key_spec(a: &Assignment, l: int) -> int {
    if trail_view(a).contains(l) {
        2 * 0x1_0000_0000 + (0xffff_ffff - level_view(a, abs_lit(l)))
    } else if trail_view(a).contains(-l) {
        level_view(a, abs_lit(l))
    } else {
        0x1_0000_0000
    }
}

/// The literals of `c` are in watching order: keys never increase.
pub(crate) open spec fn watch_sorted(a: &Assignment, c: Seq<i32>) -> bool {
    forall|p: int, q: int| 0 <= p < q < c.len() ==>
        watch_key_spec(a, #[trigger] c[p] as int) >= watch_key_spec(a, #[trigger] c[q] as int)
}

/// What `sort_for_watching` guarantees: `c` has the literals of `c0`, as many, all known, in
/// watching order.
pub(crate) open spec fn sort_for_watching_post(a: &Assignment, c: Seq<i32>, c0: Seq<i32>) -> bool {
    &&& c.len() == c0.len()
    &&& same_lits(view_clause(c), view_clause(c0))
    &&& forall|k: int| 0 <= k < c.len() ==> a.known_lit(#[trigger] c[k] as int)
    &&& watch_sorted(a, c)
}

/// `a1`'s trail starts with `a0`'s, each of those positions at its old level or moved to level 0.
pub(crate) open spec fn trail_extended(a0: &Assignment, a1: &Assignment) -> bool {
    let t0 = trail_view(a0);
    let t1 = trail_view(a1);
    &&& t0.len() <= t1.len()
    &&& forall|k: int| 0 <= k < t0.len() ==> #[trigger] t1[k] == t0[k]
        && (trail_levels(a1)[k] == trail_levels(a0)[k] || trail_levels(a1)[k] == 0)
}

/// The inputs of `rec0` begin the inputs of `rec`.
pub(crate) open spec fn inputs_grown_from(rec: &ProofRecorder<'_>, rec0: &ProofRecorder<'_>) -> bool {
    let f0 = originals(rec0.steps());
    let f = originals(rec.steps());
    &&& f0.len() <= f.len()
    &&& f.subrange(0, f0.len() as int) == f0
}

/// The input clauses recorded since `rec0` are the clauses added to the solver since `cr0`, in
/// order, and `cr` and `cr0` describe the same start of the solve.
pub(crate) open spec fn inputs_added(rec: &ProofRecorder<'_>, rec0: &ProofRecorder<'_>, cr: PropagatorProgress, cr0: PropagatorProgress) -> bool {
    &&& cr.returned_at_start == cr0.returned_at_start
    &&& cr.returned_with_flags_at_start == cr0.returned_with_flags_at_start
    &&& cr.pending_at_start == cr0.pending_at_start
    &&& cr.observed_at_start == cr0.observed_at_start
    &&& cr.notified_at_start == cr0.notified_at_start
    &&& cr0.added_to_solver.len() <= cr.added_to_solver.len()
    &&& cr.added_to_solver.subrange(0, cr0.added_to_solver.len() as int) == cr0.added_to_solver
    &&& originals(rec.steps()) == originals(rec0.steps()) + cr.added_to_solver.subrange(cr0.added_to_solver.len() as int, cr.added_to_solver.len() as int)
}

/// Position `p`, with level starts `ls`, is in the trail region of decision level `k`.
pub(crate) open spec fn in_level(ls: Seq<int>, p: int, k: int) -> bool {
    &&& 0 <= k <= ls.len()
    &&& k == 0 || ls[k - 1] <= p
    &&& k == ls.len() || p < ls[k]
}

impl Internal {
    /// What `add_observed_var(var)` guarantees, from `old`: the search can go on, `var` is now
    /// observed and used, no variable was assigned, and the trail is unchanged unless it
    /// backjumped.
    pub(crate) open spec fn observe_post(&self, old: &Internal, var: int) -> bool {
        &&& self.preserved_from(old)
        &&& self.incremental.assumptions == old.incremental.assumptions
        &&& self.notif_grown(old)
        &&& self.observed_grew(old)
        &&& self.observed_set().contains(var)
        &&& self.observed_set() == old.observed_set().insert(var)
        &&& self.used_set() == old.used_set().insert(var)
        &&& self.assigned_shrank(old)
        &&& old.watches_complete() ==> self.watches_complete()
        &&& self.same_trail_unless_backjumped(old)
    }

    /// Before `add_observed_var(var)` looks at `var` (`self`, from `old`): as `observe_post`, but
    /// `var` is not yet observed, and the trail is unchanged.
    pub(crate) open spec fn observe_started(&self, old: &Internal, var: int) -> bool {
        &&& self.cdcl_invariant()
        &&& self.preserved_from(old)
        &&& self.incremental.assumptions == old.incremental.assumptions
        &&& self.notif_grown(old)
        &&& self.observed_set() == old.observed_set()
        &&& self.used_set() == old.used_set().insert(var)
        &&& self.assigned_shrank(old)
        &&& old.watches_complete() ==> self.watches_complete()
        &&& self.same_trail_unless_backjumped(old)
        &&& 1 <= var <= self.num_vars
        &&& self.incremental.observed@.len() == self.num_vars + 1
    }
}

impl Internal {
}

/// How far a solve got with its propagator: the propagator's clauses the solver added since the
/// solve started, and the state of the propagator and its queues when the solve started.
#[allow(dead_code)]
pub(crate) ghost struct PropagatorProgress {
    pub added_to_solver: Seq<Clause>,
    pub returned_at_start: Seq<Clause>,
    pub returned_with_flags_at_start: Seq<(Clause, bool)>,
    pub pending_at_start: Seq<Clause>,
    pub observed_at_start: ISet<int>,
    pub notified_at_start: Seq<Notification>,
}

/// The progress of the propagator in `p`; with no propagator, nothing.
pub(crate) open spec fn propagator_progress<P: ExternalPropagator>(p: Option<Connected<P>>) -> PropagatorProgress {
    match p {
        Some(q) => q.progress(),
        None => PropagatorProgress {
            added_to_solver: Seq::empty(),
            returned_at_start: Seq::empty(),
            returned_with_flags_at_start: Seq::empty(),
            pending_at_start: Seq::empty(),
            observed_at_start: ISet::empty(),
            notified_at_start: Seq::empty(),
        },
    }
}

/// Every entry of `vs` is a variable: one of `1..=i32::MAX`.
pub(crate) open spec fn all_vars(vs: Seq<usize>) -> bool {
    forall|j: int| 0 <= j < vs.len() ==> 1 <= #[trigger] vs[j] <= 0x7fff_ffff
}

/// No clause of `cs` has an entry `0` or `i32::MIN`.
pub(crate) open spec fn all_wf(cs: Seq<Vec<i32>>) -> bool {
    forall|k: int| 0 <= k < cs.len() ==> crate::internal::add_clause::lits_wf(#[trigger] cs[k]@)
}

/// The entries of `vs`, as numbers.
pub(crate) open spec fn var_view(vs: Seq<usize>) -> Seq<int> {
    vs.map_values(|v: usize| v as int)
}

impl<P: ExternalPropagator> Connected<P> {
    /// The variables are variables, no clause has an entry `0` or `i32::MIN`, every variable to
    /// observe is one the propagator observes, the clauses added to the solver, then those still to
    /// add, are those still to add at the start, then those the propagator returned since, and the
    /// propagator's observed variables and notifications only grew since the start.
    pub(crate) closed spec fn wf(&self) -> bool {
        let r = returned_clauses(self.prop.external_clauses_added());
        &&& all_vars(self.vars@)
        &&& all_wf(self.clauses@)
        &&& forall|v: int| #[trigger] var_view(self.vars@).contains(v) ==> self.prop.observed_variables().contains(v)
        &&& self.returned_at_start@.is_prefix_of(r)
        &&& self.returned_with_flags_at_start@.is_prefix_of(self.prop.external_clauses_added())
        &&& self.added_to_solver@ + view(self.clauses@) == self.pending_at_start@ + r.skip(self.returned_at_start@.len() as int)
        &&& self.observed_at_start@.subset_of(self.prop.observed_variables())
        &&& self.notified_at_start@.is_prefix_of(self.prop.notifications_received())
    }

    /// The propagator.
    pub(crate) closed spec fn prop(&self) -> P {
        self.prop
    }

    /// Every notification the propagator received.
    pub(crate) open spec fn notifications_received(&self) -> Seq<Notification> {
        self.prop().notifications_received()
    }

    /// The variables the propagator observes.
    pub(crate) open spec fn observed(&self) -> ISet<int> {
        self.prop().observed_variables()
    }

    /// The model the propagator accepted, if any.
    pub(crate) open spec fn accepted_model(&self) -> Option<Seq<i32>> {
        self.prop().accepted_model()
    }

    /// The variables the solver has yet to observe
    pub(crate) closed spec fn queued(&self) -> Seq<int> {
        var_view(self.vars@)
    }

    /// The clauses the solver has yet to add
    pub(crate) closed spec fn pending_clauses(&self) -> Seq<Clause> {
        view(self.clauses@)
    }

    /// The propagator's clauses the solver added since the solve started
    pub(crate) closed spec fn added_to_solver(&self) -> Seq<Clause> {
        self.added_to_solver@
    }

    /// The propagator's clauses when the solve started.
    pub(crate) closed spec fn returned_at_start(&self) -> Seq<Clause> {
        self.returned_at_start@
    }

    /// The propagator's clauses, with their forgettable flags, when the solve started.
    pub(crate) closed spec fn returned_with_flags_at_start(&self) -> Seq<(Clause, bool)> {
        self.returned_with_flags_at_start@
    }

    /// The clauses still to add when the solve started.
    pub(crate) closed spec fn pending_at_start(&self) -> Seq<Clause> {
        self.pending_at_start@
    }

    /// The variables the propagator observed when the solve started.
    pub(crate) closed spec fn observed_at_start(&self) -> ISet<int> {
        self.observed_at_start@
    }

    /// The notifications the propagator had received when the solve started.
    pub(crate) closed spec fn notified_at_start(&self) -> Seq<Notification> {
        self.notified_at_start@
    }

    /// The clauses added to the solver since the solve started, and what it started from.
    pub(crate) open spec fn progress(&self) -> PropagatorProgress {
        PropagatorProgress {
            added_to_solver: self.added_to_solver(),
            returned_at_start: self.returned_at_start(),
            returned_with_flags_at_start: self.returned_with_flags_at_start(),
            pending_at_start: self.pending_at_start(),
            observed_at_start: self.observed_at_start(),
            notified_at_start: self.notified_at_start(),
        }
    }

    /// Nothing is left to observe or add.
    pub(crate) open spec fn quiet(&self) -> bool {
        &&& self.queued().len() == 0
        &&& self.pending_clauses().len() == 0
    }

    /// What a callback (`self`, from `old`) keeps: it only appended to what is queued and pending,
    /// observed only what it queued, and added no clause to the solver.
    pub(crate) open spec fn answered(&self, old: Connected<P>) -> bool {
        &&& old.queued().is_prefix_of(self.queued())
        &&& forall|v: int| #[trigger] self.observed().contains(v) ==> old.observed().contains(v) || self.queued().contains(v)
        &&& forall|v: int| #[trigger] old.observed().contains(v) ==> self.observed().contains(v)
        &&& old.pending_clauses().is_prefix_of(self.pending_clauses())
        &&& self.added_to_solver() == old.added_to_solver()
        &&& self.returned_at_start() == old.returned_at_start()
        &&& self.returned_with_flags_at_start() == old.returned_with_flags_at_start()
        &&& self.pending_at_start() == old.pending_at_start()
        &&& self.observed_at_start() == old.observed_at_start()
        &&& self.notified_at_start() == old.notified_at_start()
    }

    /// `wf`, for callers.
    pub(crate) proof fn lemma_wf(&self)
        requires
            self.wf(),
        ensures
            forall|v: int| #[trigger] self.queued().contains(v) ==> self.observed().contains(v),
            self.returned_at_start().is_prefix_of(returned_clauses(self.prop().external_clauses_added())),
            self.returned_with_flags_at_start().is_prefix_of(self.prop().external_clauses_added()),
            self.added_to_solver() + self.pending_clauses()
                == self.pending_at_start() + returned_clauses(self.prop().external_clauses_added()).skip(self.returned_at_start().len() as int),
            self.observed_at_start().subset_of(self.observed()),
            self.notified_at_start().is_prefix_of(self.notifications_received()),
    {
    }
}

/// Queuing a response (`v1`, `c1`, from `v0`, `c0`): what is queued and pending grew by the
/// response, and every queued variable is one the propagator `p1` observes.
proof fn lemma_queued_propagator_response<P: ExternalPropagator>(
    v0: Seq<usize>,
    v1: Seq<usize>,
    c0: Seq<Vec<i32>>,
    c1: Seq<Vec<i32>>,
    resp: CallbackResponse,
    p0: P,
    p1: P,
)
    requires
        resp.well_formed(),
        all_vars(v0),
        v1 == v0 + resp.new_observed_vars@.map_values(|v: i32| v as usize),
        c1.len() == c0.len() + resp.new_external_clauses@.len(),
        forall|j: int| 0 <= j < c0.len() ==> #[trigger] c1[j] == c0[j],
        forall|j: int| 0 <= j < resp.new_external_clauses@.len() ==> #[trigger] c1[c0.len() + j]@ == resp.new_external_clauses@[j].lits@,
        forall|v: int| #[trigger] var_view(v0).contains(v) ==> p0.observed_variables().contains(v),
        p1.observed_variables() == p0.observed_variables().union(resp.new_vars_to_observe()),
    ensures
        all_vars(v1),
        var_view(v0).is_prefix_of(var_view(v1)),
        forall|v: int| #[trigger] var_view(v1).contains(v) ==> var_view(v0).contains(v) || resp.new_vars_to_observe().contains(v),
        forall|v: int| #[trigger] resp.new_vars_to_observe().contains(v) ==> var_view(v1).contains(v),
        forall|v: int| #[trigger] var_view(v1).contains(v) ==> p1.observed_variables().contains(v),
        view(c1) == view(c0) + returned_clauses(resp.new_clauses_to_add()),
        resp.new_observed_vars@.len() == 0 ==> var_view(v1) == var_view(v0),
{
    let n = resp.new_observed_vars@;
    assert forall|j: int| 0 <= j < v1.len() implies 1 <= #[trigger] v1[j] <= 0x7fff_ffff by {
        if j >= v0.len() {
            assert(is_var(n[j - v0.len()]));
        }
    }
    assert(var_view(v1).subrange(0, var_view(v0).len() as int) =~= var_view(v0));
    assert forall|v: int| #[trigger] var_view(v1).contains(v) implies var_view(v0).contains(v) || resp.new_vars_to_observe().contains(v) by {
        let i = choose|i: int| 0 <= i < var_view(v1).len() && var_view(v1)[i] == v;
        if i < v0.len() {
            assert(var_view(v0)[i] == v);
        } else {
            assert(is_var(n[i - v0.len()]));
            assert(n[i - v0.len()] as int == v);
        }
    }
    assert forall|v: int| #[trigger] resp.new_vars_to_observe().contains(v) implies var_view(v1).contains(v) by {
        let k = choose|k: int| 0 <= k < n.len() && n[k] as int == v;
        assert(is_var(n[k]));
        assert(var_view(v1)[v0.len() + k] == v);
    }
    assert forall|j: int| 0 <= j < c1.len() implies #[trigger] view(c1)[j]
        == (view(c0) + returned_clauses(resp.new_clauses_to_add()))[j] by {
        if j >= c0.len() {
            assert(c1[c0.len() + (j - c0.len())]@ == resp.new_external_clauses@[j - c0.len()].lits@);
        }
    }
    assert(view(c1) =~= view(c0) + returned_clauses(resp.new_clauses_to_add()));
    if n.len() == 0 {
        assert(var_view(v1) =~= var_view(v0));
    }
}

/// An `Accept` answer queues nothing: the propagator `p1` returned what `p0` did.
proof fn lemma_queued_nothing<P: ExternalPropagator>(p1: P, p0: P)
    requires
        p1.observed_variables() == p0.observed_variables().union(ISet::empty()),
        p1.external_clauses_added() == p0.external_clauses_added() + Seq::<(Clause, bool)>::empty(),
    ensures
        p1.observed_variables() == p0.observed_variables(),
        p1.external_clauses_added() == p0.external_clauses_added(),
{
    assert(p0.observed_variables().union(ISet::empty()) =~= p0.observed_variables());
    assert(p0.external_clauses_added() + Seq::<(Clause, bool)>::empty() =~= p0.external_clauses_added());
}

/// The clauses of a concatenation.
proof fn lemma_returned_append(a: Seq<(Clause, bool)>, b: Seq<(Clause, bool)>)
    ensures
        returned_clauses(a + b) == returned_clauses(a) + returned_clauses(b),
{
    assert(returned_clauses(a + b) =~= returned_clauses(a) + returned_clauses(b));
}
} // verus!

// The lemmas for this file are in `src/proof/internal/external_propagate.rs`.
#[allow(unused_imports)]
pub(crate) use crate::proof::internal::external_propagate::*;
