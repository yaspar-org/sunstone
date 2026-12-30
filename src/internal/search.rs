// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! CDCL search loop, result assembly, and the Luby restart schedule.

use super::assume::FailedCore;
use super::external_propagate::ExternalPropOutcome;
#[allow(unused_imports)]
use super::incremental::IncrementalState;
use super::{CdclOutcome, Internal, Reason};
use crate::Terminator;
use crate::Tracer;
#[allow(unused_imports)]
use crate::incremental::ExternalPropagator;
use crate::incremental::SolveResult;
#[allow(unused_imports)]
use crate::incremental::*;
#[allow(unused_imports)]
use crate::incremental::*;
#[allow(unused_imports)]
use crate::proof::notifications::*;
#[allow(unused_imports)]
use crate::proof::protocol::*;
use crate::proof_log::ProofStep;
#[allow(unused_imports)]
use crate::specs::protocol::*;
use crate::tracer::ProofRecorder;
#[allow(unused_imports)]
use ipasir_spec::notifications::*;
use std::time::Instant;

/// A bounded budget for callers that want guaranteed termination; pass to
/// [`run_cdcl_search_with_budget`]. `run_cdcl_search` is unbounded and does not use it.
pub const BOUNDED_CONFLICT_BUDGET: u64 = 20_000_000;

verus! {
/// The level cut off for chrono backtracking. That is, if backjumping would undo more than so many
/// levels, just go back one level so that you keep the rest of the trail.
///
/// We are just setting this to zero for now, so turning on chronological backtracking in most
/// situations. This seems to be beneficial on many SMT benchmarks so it's a safe default for us,
/// but most likely we should figure out a useful way to control this on the SMT side; for example,
/// letting the SMT solver inform us when backjumping would force it to redo a lot of work.
/// We could certainly expose an option to just set this directly but we can do better.
const CHRONO_LEVEL_LIMIT: u32 = 0;
} // verus!

/// Solve with no conflict limit. An UNSAT result carries a proof that refutes the formula. A
/// formula with a literal 0 or `i32::MIN` gets `Unknown` (as for every `run_cdcl_search*`).
pub fn run_cdcl_search(formula: &[Vec<i32>]) -> CdclOutcome {
    run_cdcl_search_with_budget(formula, None)
}

/// Solve with no conflict limit while reporting proof events in real time. An UNSAT result
/// carries a proof that refutes the formula.
pub fn run_cdcl_search_with_tracer(formula: &[Vec<i32>], tracer: &mut dyn Tracer) -> CdclOutcome {
    run_cdcl_search_with_budget_and_tracer(formula, None, tracer)
}

/// Solve with an explicit budget: `Some(n)` returns `Unknown` after `n`
/// conflicts, `None` is unbounded.
pub fn run_cdcl_search_with_budget(formula: &[Vec<i32>], budget: Option<u64>) -> CdclOutcome {
    run_cdcl_search_recording(formula, budget, None, true)
}

/// Solve with an explicit conflict budget while reporting proof events.
pub fn run_cdcl_search_with_budget_and_tracer(
    formula: &[Vec<i32>],
    budget: Option<u64>,
    tracer: &mut dyn Tracer,
) -> CdclOutcome {
    run_cdcl_search_recording(formula, budget, Some(tracer), true)
}

verus! {
/// Run CDCL, record its proof operations, and optionally forward the same
/// events to a caller-provided tracer. An UNSAT result owns the recorded proof.
/// The search is one-shot, so with `report_stats` it prints its stats to stdout
/// before being dropped. A formula with a literal 0 or `i32::MIN` gets `Unknown`.
pub fn run_cdcl_search_recording(
    formula: &[Vec<i32>],
    budget: Option<u64>,
    tracer: Option<&mut dyn Tracer>,
    report_stats: bool,
) -> (outcome: CdclOutcome)
    requires
        tracer matches Some(t) ==> t.received().len() == 0,
    ensures
        !crate::specs::satisfiability::well_formed(crate::specs::satisfiability::view(formula@)) ==> outcome is Unknown,
        outcome matches CdclOutcome::Unsat(proof) ==> {
            &&& crate::specs::proof_semantics::originals(proof.steps_view()) == crate::specs::satisfiability::view(formula@)
            &&& crate::specs::proof_semantics::has_live_empty(proof.steps_view())
            &&& !proof.late_inputs()
        },
        outcome matches CdclOutcome::Sat(m) ==>
            crate::specs::satisfiability::formula_satisfied(crate::specs::satisfiability::assignment_of(m@), crate::specs::satisfiability::view(formula@)),
{
    if !crate::solver::input_is_well_formed(formula) {
        return CdclOutcome::Unknown;
    }
    let mut lrat_tracer = ProofRecorder::new(tracer);
    let mut search = Internal::new(formula, &mut lrat_tracer);
    let outcome = search.run(budget, &mut lrat_tracer);
    if report_stats {
        print_report(&search.stats);
    }
    outcome
}
} // verus!

/// Count one chronological backtrack.
pub(crate) fn count_chrono_backtrack(stats: &mut crate::stats::Stats) {
    stats.chrono_backtracks += 1;
}

/// Count one decision.
pub(crate) fn count_decision(stats: &mut crate::stats::Stats) {
    stats.decisions += 1;
}

/// Restart and reduction bookkeeping
pub(crate) struct Schedule {
    restart_num: u64,
    conf_since_restart: u64,
    restart_unit: u64,
    reduce_at: u64,
}

impl Schedule {
    pub(crate) fn new() -> Schedule {
        Schedule {
            restart_num: 1,
            conf_since_restart: 0,
            restart_unit: 100,
            reduce_at: 300,
        }
    }

    fn reset_restarts(&mut self) {
        self.restart_num = 1;
        self.conf_since_restart = 0;
    }

    /// Whether enough conflicts have accrued since the last restart.
    fn restart_due(&self) -> bool {
        self.conf_since_restart >= luby(self.restart_num) * self.restart_unit
    }

    /// Advance the restart schedule past a restart.
    fn restarted(&mut self) {
        self.restart_num += 1;
        self.conf_since_restart = 0;
    }

    /// Count one conflict toward the next restart.
    fn count_conflict(&mut self) {
        self.conf_since_restart += 1;
    }

    /// Whether enough conflicts have accrued to shrink the database.
    fn reduce_due(&self, stats: &crate::stats::Stats) -> bool {
        stats.conflicts >= self.reduce_at
    }

    /// Schedule the next reduction `25 * sqrt(conflicts)` conflicts from now.
    fn delay_reduce(&mut self, stats: &crate::stats::Stats) {
        let delta = (25.0 * (stats.conflicts as f64).sqrt()) as u64;
        self.reduce_at = stats.conflicts + delta.max(1);
    }
}

verus! {
impl Internal {
    pub(crate) fn run(
        &mut self,
        budget: Option<u64>,
        tracer: &mut ProofRecorder<'_>,
    ) -> (outcome: CdclOutcome)
        requires
            old(self).run_pre(old(tracer)),
        ensures
            unsat_from(outcome, old(tracer)),
            sat_from(outcome, old(tracer)),
    {
        // Construction already ran root propagation.
        if let Some(conflict) = self.root_conflict {
            self.finish_unsat(conflict, tracer);
            return CdclOutcome::Unsat(tracer.take_proof());
        }
        let ghost pre_propagate = *self;
        if let Some(conflict) = self.propagate() {
            proof { pre_propagate.lemma_root_propagated(self, tracer); }
            self.finish_unsat(conflict, tracer);
            return CdclOutcome::Unsat(tracer.take_proof());
        }
        proof { pre_propagate.lemma_root_propagated(self, tracer); }
        self.begin_solving();
        proof { super::external_propagate::lemma_observed_kept_frame(old(self), self); }
        match self.search_loop(&[], budget, tracer, &mut None::<Connected<crate::incremental::NoPropagator>>, None) {
            SearchEnd::Sat => {
                let model = self.extract_model();
                proof { self.lemma_model_of_trail(tracer, model@); }
                tracer.conclude_sat(&model);
                CdclOutcome::Sat(model)
            }
            SearchEnd::UnsatRoot(conflict) => {
                self.finish_unsat(conflict, tracer);
                CdclOutcome::Unsat(tracer.take_proof())
            }
            SearchEnd::UnsatCore(_) => unreachable!("no assumptions: no core end"),
            SearchEnd::Unknown => {
                tracer.conclude_unknown(self.assignment.trail());
                CdclOutcome::Unknown
            }
        }
    }

    /// Solve under the current assumptions, reusing learned clauses from prior
    /// solves. Backtracks to root first; assumptions are consumed (cleared)
    /// when the solve returns.
    pub(crate) fn solve_incremental<P: ExternalPropagator>(
        &mut self,
        budget: Option<u64>,
        tracer: &mut ProofRecorder<'_>,
        propagator: &mut Option<Connected<P>>,
        terminator: Option<&mut (dyn Terminator + '_)>,
    ) -> (r: SolveResult)
        requires
            old(self).observed_used(),
            old(self).cdcl_invariant(),
            assumptions_ok(old(self).incremental.assumptions@, old(self).num_vars as int),
            old(self).watches_complete_unless_refuted(),
            old(self).proof_consistent(old(tracer)),
            old(self).root_conflict matches Some(c) ==> old(self).root_refuted(c as int),
            old(self).prop_ok(*old(propagator)),
        ensures
            final(self).observed_grew(old(self)),
            r is Sat ==> final(self).model_accepted_by(*final(propagator)),
            final(self).observed_used(),
            final(self).solved_from(old(self), final(tracer), old(tracer), r),
            final(self).prop_ok(*final(propagator)),
            (*final(propagator) is Some) == (*old(propagator) is Some),
            *old(propagator) is None ==> inputs_kept_from(final(tracer), old(tracer)),
            inputs_added(final(tracer), old(tracer), propagator_progress(*final(propagator)), propagator_progress(*old(propagator))),
    {
        self.backjump(0);
        proof { old(self).lemma_restarted_at_root(self, tracer, *propagator); }
        let ghost after_backjump = *self;
        self.incremental.failed_core.clear();

        // A root conflict recorded at construction or by clause addition refutes
        // the formula outright, independent of any assumption.
        if let Some(conflict) = self.root_conflict {
            self.reset_assumptions();
            self.finish_unsat(conflict, tracer);
            proof {
                after_backjump.lemma_frame_prop_kept(self, *propagator);
                lemma_inputs_added_none(tracer, old(tracer), propagator_progress(*propagator));
            }
            return SolveResult::Unsat;
        }
        let ghost pre_cursor_reset = *self;
        self.propagated = 0;
        proof { lemma_watch_complete_reset(watch_lists(self.watches@), db_view(&self.clauses), trail_view(&self.assignment), trail_levels(&self.assignment), level_start_view(&self.assignment), pre_cursor_reset.propagated as int); }
        let ghost pre_propagate = *self;
        let root = self.propagate();
        proof { pre_propagate.lemma_root_propagated(self, tracer); }
        if let Some(conflict) = root {
            self.root_conflict = Some(conflict);
            self.reset_assumptions();
            self.finish_unsat(conflict, tracer);
            proof {
                after_backjump.lemma_frame_prop_kept(self, *propagator);
                lemma_inputs_added_none(tracer, old(tracer), propagator_progress(*propagator));
            }
            return SolveResult::Unsat; // formula refuted at root
        }

        let assumptions = self.take_assumptions();
        self.begin_solving();
        let ghost pre_search = *self;
        proof { after_backjump.lemma_frame_prop_kept(self, *propagator); }
        let ghost pre_search_tracer = *tracer;
        let end = self.search_loop(&assumptions, budget, tracer, propagator, terminator);
        let ghost (after_search, after_search_tracer) = (*self, *tracer);
        // Only `end` says which assumptions failed.
        self.incremental.failed_core.clear();
        self.reset_assumptions();
        proof { after_search.lemma_search_end_frame(self, assumptions@, old(self).incremental.assumptions@); }
        let r = match end {
            SearchEnd::Sat => {
                let ghost pre_conclude = *tracer;
                tracer.conclude_sat(&self.extract_model());
                proof { self.lemma_concluded(tracer, &pre_conclude); }
                SolveResult::Sat
            }
            SearchEnd::UnsatRoot(conflict) => {
                self.root_conflict = Some(conflict);
                self.finish_unsat(conflict, tracer);
                SolveResult::Unsat
            }
            SearchEnd::UnsatCore(found) => match found {
                FailedCore::Clash(a) => {
                    let ghost pre_conclude = *tracer;
                    tracer.conclude_assumptions(None);
                    proof { self.lemma_concluded(tracer, &pre_conclude); }
                    self.incremental.failed_core = vec![a, -a];
                    proof { lemma_clash_core(assumptions@, self.incremental.failed_core@, a, tracer.steps()); }
                    SolveResult::Unsat
                }
                FailedCore::Derived { core, clause, ants } => {
                    let id = self.record_core(&clause, &ants, tracer);
                    let ghost pre_conclude = *tracer;
                    tracer.conclude_assumptions(Some(id));
                    proof {
                        self.lemma_concluded(tracer, &pre_conclude);
                        lemma_derived_core(
                            assumptions@, pre_search.num_vars as int, core@, clause@, id as int, pre_conclude.steps(), tracer.steps(),
                        );
                    }
                    self.incremental.failed_core = core;
                    SolveResult::Unsat
                }
                FailedCore::Unjustified => {
                    let ghost pre_conclude = *tracer;
                    tracer.conclude_unknown(self.assignment.trail());
                    proof { self.lemma_concluded(tracer, &pre_conclude); }
                    SolveResult::Unknown
                }
            },
            SearchEnd::Unknown => {
                let ghost pre_conclude = *tracer;
                tracer.conclude_unknown(self.assignment.trail());
                proof { self.lemma_concluded(tracer, &pre_conclude); }
                SolveResult::Unknown
            },
        };
        proof {
            lemma_model_accepted_frame(&after_search, self, *propagator);
            after_search.lemma_frame_prop_kept(self, *propagator);
            lemma_inputs_added_same(tracer, &after_search_tracer, &pre_search_tracer, propagator_progress(*propagator), propagator_progress(*old(propagator)));
        }
        r
    }

    /// Move to the search state `to` along an edge of the IPASIR-UP state machine.
    pub(crate) fn enter(&mut self, Ghost(to): Ghost<SearchState>)
        requires
            search_state_transition(old(self).search_state@, to),
        ensures
            *final(self) == (Internal { search_state: Ghost(to), ..*old(self) }),
    {
        self.search_state = Ghost(to);
    }

    /// Enter `SOLVING`, which starts with propagation.
    fn begin_solving(&mut self)
        ensures
            *final(self) == (Internal { search_state: Ghost(SearchState::Bcp), ..*old(self) }),
    {
        self.search_state = Ghost(SearchState::Bcp);
    }

    /// Take and clear the pending assumptions, checking they are literals of the variables.
    fn take_assumptions(&mut self) -> (a: Vec<i32>)
        requires
            old(self).cdcl_invariant(),
            assumptions_ok(old(self).incremental.assumptions@, old(self).num_vars as int),
        ensures
            *final(self) == (Internal { incremental: final(self).incremental, ..*old(self) }),
            final(self).incremental == (IncrementalState { assumptions: final(self).incremental.assumptions, ..old(self).incremental }),
            final(self).incremental.assumptions@.len() == 0,
            a@ == old(self).incremental.assumptions@,
            assumptions_ok(a@, old(self).num_vars as int),
    {
        let a = std::mem::take(&mut self.incremental.assumptions);
        for &l in it: &a
            invariant
                forall|j: int| 0 <= j < it.index() ==> lit_ok(#[trigger] a@[j] as int, self.num_vars as int),
                assumptions_ok(a@, self.num_vars as int),
        {
            proof { assert(l == a@[it.index()]); }
            if l == 0 || l == i32::MIN || l.unsigned_abs() as usize > self.num_vars {
                crate::specs::standard_library::contract_broken("an assumption is not a literal of the solver's variables");
            }
        }
        a
    }

    /// Record the negations of a failed-assumption core in the proof. It has no clause DB entry.
    /// Returns its ID.
    pub(crate) fn record_core(&mut self, clause: &[i32], antecedents: &[i64], tracer: &mut ProofRecorder<'_>) -> (id: i64)
        requires
            old(self).proof_consistent(old(tracer)),
            proper_lrup_step(proof_clauses(old(tracer).steps()), view_clause(clause@), antecedents@),
            all_live(old(tracer).steps(), antecedents@),
        ensures
            final(self).proof_consistent(final(tracer)),
            inputs_kept_from(final(tracer), old(tracer)),
            id as int == proof_clauses(final(tracer).steps()).len(),
            live(final(tracer).steps(), id as int),
            proof_clauses(final(tracer).steps()) == proof_clauses(old(tracer).steps()).push(view_clause(clause@)),
            *final(self) == (Internal { next_clause_id: final(self).next_clause_id, ..*old(self) }),
    {
        let ghost pre_record_steps = tracer.steps();
        let id = self.fresh_clause_id();
        tracer.add_assumption_rup(id, clause, antecedents);
        proof { lemma_proof_step_added(db_view(&self.clauses), pre_record_steps, tracer.steps()); }
        id
    }

    /// The shared CDCL search loop, driving both the main and incremental
    /// solves. `assumptions` are decided (in order) before free branching; an
    /// empty slice is a plain solve. The caller maps the [`SearchEnd`] to its
    /// public result and reads the model / proof as needed.
    #[verifier::exec_allows_no_decreases_clause]
    pub(crate) fn search_loop<P: ExternalPropagator>(
        &mut self,
        assumptions: &[i32],
        budget: Option<u64>,
        tracer: &mut ProofRecorder<'_>,
        propagator: &mut Option<Connected<P>>,
        mut terminator: Option<&mut (dyn Terminator + '_)>,
    ) -> (end: SearchEnd)
        requires
            old(self).observed_used(),
            old(self).cdcl_invariant(),
            old(self).watches_complete_unless_refuted(),
            old(self).proof_consistent(old(tracer)),
            old(self).root_conflict is None,
            cur_level_view(&old(self).assignment) == 0,
            assumptions_ok(assumptions@, old(self).num_vars as int),
            old(self).prop_ok(*old(propagator)),
            old(self).search_state@ is Bcp,
        ensures
            final(self).observed_grew(old(self)),
            end is Sat ==> final(self).model_accepted_by(*final(propagator)),
            final(self).observed_used(),
            final(self).search_loop_post(old(self), final(tracer), old(tracer), end, assumptions@, *old(propagator) is None),
            final(self).prop_ok(*final(propagator)),
            (*final(propagator) is Some) == (*old(propagator) is Some),
            inputs_added(final(tracer), old(tracer), propagator_progress(*final(propagator)), propagator_progress(*old(propagator))),
    {
        self.schedule.reset_restarts();
        self.incremental.next_assumption = 0;
        let budget = ConflictBudget::new(budget, &self.stats);
        // A falsified external clause, found outside propagation, that still
        // has to go through conflict analysis.
        let mut pending_conflict: Option<usize> = None;
        let ghost no_prop = *propagator is None;
        proof {
            self.lemma_search_start(old(self), tracer, assumptions@, no_prop);
            super::external_propagate::lemma_notif_refl(old(self));
            super::external_propagate::lemma_notif_kept_frame(old(self), old(self), self);
            super::external_propagate::lemma_prop_kept(old(self), self, *propagator);
            lemma_inputs_added_none(tracer, tracer, propagator_progress(*propagator));
        }

        loop
            invariant
                self.assumptions_placed(assumptions@),
                self.search_loop_inv(old(self), tracer, old(tracer), pending_conflict, assumptions@, no_prop),
                no_prop == (*propagator is None),
                no_prop == (*old(propagator) is None),
                self.observed_used(),
                self.observed_grew(old(self)),
                self.prop_ok(*propagator),
                !(self.search_state@ is ConflictAnalysis),
                inputs_added(tracer, old(tracer), propagator_progress(*propagator), propagator_progress(*old(propagator))),
        {
            let ghost pre_enter = *self;
            self.enter(Ghost(SearchState::Bcp));
            proof { super::external_propagate::lemma_observed_kept_frame(&pre_enter, self); }
            // A pending conflict is analyzed before any restart, as the
            // restart's backjump would unfalsify it.
            if pending_conflict.is_none() {
                let ghost pre_restart = *self;
                self.maybe_restart();
                proof {
                    assert(pre_restart.assumptions_placed(assumptions@));
                    pre_restart.lemma_search_kept(self, old(self), tracer, old(tracer), assumptions@, no_prop);
                    super::external_propagate::lemma_prop_kept(&pre_restart, self, *propagator);
                }
            }

            // Propagate to fixpoint, resolving every conflict it triggers.
            let ghost (pre_propagate, pre_propagate_tracer) = (*self, *tracer);
            let pending = pending_conflict;
            pending_conflict = None;
            proof { assert(pre_propagate.assumptions_placed(assumptions@)); }
            let outcome = self.propagate_to_fixpoint(pending, &budget, tracer);
            proof {
                lemma_inputs_added_same(tracer, &pre_propagate_tracer, old(tracer), propagator_progress(*propagator), propagator_progress(*old(propagator)));
                super::external_propagate::lemma_prop_kept(&pre_propagate, self, *propagator);
                assert(self.assumptions_placed(assumptions@));
            }
            match outcome {
                PropOutcome::Ok => {
                    proof { pre_propagate.lemma_search_searched(self, &pre_propagate_tracer, tracer, old(self), old(tracer), assumptions@, no_prop); }
                }
                PropOutcome::UnsatRoot(conflict) => {
                    proof { pre_propagate.lemma_search_searched(self, &pre_propagate_tracer, tracer, old(self), old(tracer), assumptions@, no_prop); }
                    return SearchEnd::UnsatRoot(conflict);
                }
                PropOutcome::Budget => {
                    proof { pre_propagate.lemma_search_searched(self, &pre_propagate_tracer, tracer, old(self), old(tracer), assumptions@, no_prop); }
                    return SearchEnd::Unknown;
                }
            }

            // After propagation, so that no conflict is left pending. (Nested, not a `let` chain,
            // which Verus does not support.)
            #[allow(clippy::collapsible_if)]
            if let Some(terminator) = terminator.as_deref_mut() {
                if terminator.terminated() {
                    return SearchEnd::Unknown;
                }
            }

            if let Some(p) = propagator {
                let ghost (pre_external, pre_external_tracer) = (*self, *tracer);
                let ghost pre_external_progress = p.progress();
                let outcome = self.external_propagate(p, tracer);
                proof {
                    lemma_inputs_added_trans(tracer, &pre_external_tracer, old(tracer), p.progress(), pre_external_progress, propagator_progress(*old(propagator)));
                    pre_external.lemma_search_external(self, &pre_external_tracer, tracer, old(self), old(tracer), assumptions@, outcome);
                    assert(self.assumptions_placed(assumptions@));
                    if outcome is Ok {
                        reveal(watch_complete);
                    }
                }
                match outcome {
                    ExternalPropOutcome::Ok => {}
                    ExternalPropOutcome::AssignmentChanged => continue,
                    ExternalPropOutcome::FalsifiedClause(conflict) => {
                        if self.assignment.cur_level() == 0 {
                            // False at the root: the clauses are unsatisfiable.
                            let ghost pre_enter = *self;
                            self.enter(Ghost(SearchState::Bcp));
                            self.enter(Ghost(SearchState::ConflictAnalysis));
                            proof {
                                super::external_propagate::lemma_observed_kept_frame(&pre_enter, self);
                                pre_enter.lemma_notif_frame(self);
                                super::external_propagate::lemma_prop_kept(&pre_enter, self, *propagator);
                            }
                            return SearchEnd::UnsatRoot(conflict);
                        }
                        pending_conflict = Some(conflict);
                        continue;
                    }
                }
            }

            // Place the next pending assumption (a decision) before free branching.
            let ghost pre_enter = *self;
            self.enter(Ghost(SearchState::Decide));
            proof { super::external_propagate::lemma_observed_kept_frame(&pre_enter, self); }
            let ghost pre_assumption = *self;
            let step = self.decide_next_assumption(assumptions, propagator, Ghost(tracer.steps()));
            proof { pre_assumption.lemma_search_kept(self, old(self), tracer, old(tracer), assumptions@, no_prop); }
            match step {
                AssumeStep::Placed => continue,
                AssumeStep::Core(core) => return SearchEnd::UnsatCore(core),
                AssumeStep::AllPlaced => {}
            }

            // Fixpoint, no conflict, all assumptions placed: pick the next
            // decision, or conclude SAT when everything is assigned.
            let ghost pre_decide = *self;
            let step = self.decide(propagator);
            proof { pre_decide.lemma_search_kept(self, old(self), tracer, old(tracer), assumptions@, no_prop); }
            match step {
                DecideStep::Decided => {}
                DecideStep::AllAssigned => {
                    let ghost pre_model = *self;
                    self.enter(Ghost(SearchState::SolutionAnalysis));
                    proof {
                        super::external_propagate::lemma_observed_kept_frame(&pre_model, self);
                        self.lemma_model_found(&pre_model, assumptions@);
                    }
                    if let Some(p) = propagator {
                        let level = self.assignment.cur_level();
                        let model = self.observed_model();
                        proof { self.lemma_model_view(p.notifications_received()); }
                        let ghost (pre_check, pre_check_prop) = (*self, *p);
                        // Something is left to observe or add: do that first.
                        if !p.is_quiet() {
                            proof {
                                pre_check.lemma_search_observed(self, old(self), tracer, old(tracer), assumptions@);
                                assert(pre_check.assumptions_placed(assumptions@));
                            }
                            continue;
                        }
                        proof {
                            pre_check.lemma_model_covers(model@);
                            pre_check.lemma_quiet_covers(*p, model@);
                            assert(call_ok(self.search_control(), Callback::CheckModel));
                        }
                        let accepted = p.cb_check_found_model(&model);
                        proof { pre_check.lemma_obs_kept(&pre_check, pre_check_prop, *p); }
                        let observed_any = self.add_new_observed_vars(p);
                        proof {
                            pre_check.lemma_search_observed(self, old(self), tracer, old(tracer), assumptions@);
                            assert(pre_check.notif_inv(p.notifications_received()));
                            assert(pre_check.assumptions_placed(assumptions@));
                        }
                        // Rejected, new variables to assign, something to notify, or the
                        // assignment moved.
                        if !accepted
                            || observed_any
                            || p.has_pending_clauses()
                            || self.notifications_pending()
                            || self.assignment.cur_level() != level
                        {
                            continue;
                        }
                        proof {
                            pre_check.lemma_model_accepted(self);
                            pre_check.lemma_model_covers(model@);
                        }
                    }
                    return SearchEnd::Sat;
                }
            }
        }
    }

    /// Propagate to fixpoint, resolving each conflict above root, starting
    /// with `pending` if there is one. On a level-0 conflict returns
    /// `UnsatRoot`; on exhausting `budget` returns `Budget`; otherwise `Ok`.
    #[verifier::exec_allows_no_decreases_clause]
    fn propagate_to_fixpoint(
        &mut self,
        pending: Option<usize>,
        budget: &ConflictBudget,
        tracer: &mut ProofRecorder<'_>,
    ) -> (r: PropOutcome)
        requires
            old(self).cdcl_invariant(),
            old(self).watches_complete_unless_refuted(),
            old(self).proof_consistent(old(tracer)),
            old(self).root_conflict is None,
            pending matches Some(c) ==> conflict_wf(
                trail_view(&old(self).assignment),
                db_view(&old(self).clauses),
                c as int,
            ),
            old(self).search_state@ is Bcp,
        ensures
            final(self).propagate_to_fixpoint_post(final(tracer), old(tracer), r),
            r is Ok ==> final(self).propagated_to_trail_end(),
            final(self).assumptions_placed_kept(old(self)),
            r is Ok ==> final(self).search_state@ is Bcp,
            !(r is Ok) ==> final(self).search_state@ is ConflictAnalysis,
            final(self).root_conflict == old(self).root_conflict,
            final(self).num_vars == old(self).num_vars,
            final(self).notif_kept(old(self)),
    {
        let mut next = match pending {
            Some(conflict) => Some(conflict),
            None => self.propagate(),
        };
        proof { old(self).lemma_propagated_kept(self, tracer.steps()); }
        while let Some(conflict) = next
            invariant
                self.fixpoint_inv(tracer, old(tracer), next),
                next is None ==> self.propagated_to_trail_end(),
                self.assumptions_placed_kept(old(self)),
                self.root_conflict is None,
                self.root_conflict == old(self).root_conflict,
                self.num_vars == old(self).num_vars,
                self.notif_kept(old(self)),
                self.search_state@ is Bcp,
            ensures
                next is None,
        {
            let ghost pre_enter = *self;
            self.enter(Ghost(SearchState::ConflictAnalysis));
            let conflict_level = self.max_level_of_clause(conflict);
            let ghost (conflict_assignment, at_conflict) = (self.assignment, *self);
            proof { super::external_propagate::lemma_notif_kept_frame(old(self), &pre_enter, &at_conflict); }
            if conflict_level < self.assignment.cur_level() {
                self.backjump(conflict_level);
            }
            proof { at_conflict.lemma_conflict_level_reached(self, old(self), conflict as int, conflict_level as int); }
            if self.assignment.cur_level() == 0 {
                return PropOutcome::UnsatRoot(conflict);
            }
            let ghost pre_count = *self;
            self.schedule.count_conflict();
            proof { pre_count.lemma_frame_trans(old(self), self); }
            if budget.exhausted(&self.stats) {
                return PropOutcome::Budget;
            }
            let ghost pre_handle = *self;
            self.handle_conflict(conflict, tracer);
            self.enter(Ghost(SearchState::Bcp));
            let ghost (after_handle_db, after_handle) = (db_view(&self.clauses), *self);
            next = self.propagate();
            proof { after_handle.lemma_conflict_handled(self, &pre_handle, old(self), tracer.steps()); }
        }
        PropOutcome::Ok
    }

    fn max_level_of_clause(&self, clause_index: usize) -> (max: u32)
        requires
            self.parts_ok(),
            clause_index < db_view(&self.clauses).len(),
            !db_view(&self.clauses)[clause_index as int].deleted,
        ensures
            self.max_level_at(clause_index as int, max as int),
    {
        let mut max = 0;
        for position in 0..self.clauses.clause_len(clause_index)
            invariant
                self.max_level_inv(clause_index as int, position as int, max as int),
        {
            let lit = self.clauses.lit(clause_index, position);
            proof { self.lemma_clause_lit(clause_index as int, position as int); }
            max = max.max(self.assignment.level_of(lit.unsigned_abs() as usize));
        }
        proof { self.lemma_max_level_done(clause_index as int, max as int); }
        max
    }

    /// Place the next pending assumption as a decision. Skips ones already true,
    /// returns `Core` when one is already falsified, `Placed` after assigning
    /// one, and `AllPlaced` when none remain.
    fn decide_next_assumption<P: ExternalPropagator>(
        &mut self,
        assumptions: &[i32],
        propagator: &mut Option<Connected<P>>,
        Ghost(steps): Ghost<Seq<ProofStep>>,
    ) -> (r: AssumeStep)
        requires
            old(self).cdcl_invariant(),
            old(self).search_state@ is Decide,
            assumptions_ok(assumptions@, old(self).num_vars as int),
            consistent(db_view(&old(self).clauses), steps),
            proof_clauses(steps).len() < i64::MAX,
            old(self).prop_ok(*old(propagator)),
        ensures
            final(self).observed_kept(old(self)),
            final(self).kept_from(old(self)),
            r matches AssumeStep::Core(c) ==> assumptions@.len() > 0 && failed_core_ok(c, assumptions@, steps),
            old(self).watches_complete() && old(self).propagated_to_trail_end() ==> final(self).watches_complete(),
            !(r is Placed) ==> final(self).same_assignment_and_watches(old(self)),
            !(r is Core) && old(self).assumptions_placed(assumptions@) ==> final(self).assumptions_placed(assumptions@),
            r is AllPlaced && old(self).assumptions_placed(assumptions@) ==>
                final(self).incremental.next_assumption == assumptions@.len(),
            final(self).prop_ok(*final(propagator)),
            (*final(propagator) is Some) == (*old(propagator) is Some),
            propagator_progress(*final(propagator)) == propagator_progress(*old(propagator)),
            r is AllPlaced ==> final(self).notifications_pending_spec() == old(self).notifications_pending_spec(),
            r is AllPlaced ==> *final(propagator) == *old(propagator),
    {
        proof { self.lemma_preserved_refl(); }
        while self.incremental.next_assumption < assumptions.len()
            invariant
                self.kept_from(old(self)),
                self.same_assignment_and_watches(old(self)),
                old(self).assumptions_placed(assumptions@) ==> self.assumptions_placed(assumptions@),
                assumptions_ok(assumptions@, old(self).num_vars as int),
                consistent(db_view(&old(self).clauses), steps),
                proof_clauses(steps).len() < i64::MAX,
                self.prop_ok(*propagator),
                (*propagator is Some) == (*old(propagator) is Some),
                propagator_progress(*propagator) == propagator_progress(*old(propagator)),
                self.notifications_pending_spec() == old(self).notifications_pending_spec(),
                self.observed_kept(old(self)),
                *propagator == *old(propagator),
            decreases assumptions.len() - self.incremental.next_assumption,
        {
            let a = assumptions[self.incremental.next_assumption];
            let ghost pre_next = *self;
            self.incremental.next_assumption += 1;
            proof {
                pre_next.lemma_next_assumption(self, assumptions@, old(self).num_vars as int, *propagator);
                super::external_propagate::lemma_observed_kept_frame(&pre_next, self);
            }
            match self.assignment.value(a) {
                1 => {
                    proof { lemma_placed_skip(&pre_next, self, assumptions@); }
                    continue // already true: skip
                },
                -1 => {
                    // Falsified under the assumptions already placed: the
                    // assumptions are jointly inconsistent.
                    return AssumeStep::Core(self.analyze_failed(assumptions, Ghost(steps)));
                }
                _ => {
                    // `assume` marked the assumption used; this keeps the decision a used variable.
                    self.mark_used(a.unsigned_abs() as usize);
                    let ghost pre_open = *self;
                    proof {
                        self.lemma_unset_used(a as int);
                        super::external_propagate::lemma_observed_kept_frame(&pre_next, self);
                    }
                    self.new_trail_level(propagator);
                    proof { pre_open.lemma_opened_parts(self); }
                    let ghost pre_assign = *self;
                    self.assign(a, Reason::Decision);
                    proof {
                        pre_next.lemma_assumption_decided(&pre_open, &pre_assign, self, assumptions@, *propagator);
                        super::external_propagate::lemma_observed_kept_frame(&pre_assign, self);
                    }
                    return AssumeStep::Placed;
                }
            }
        }
        AssumeStep::AllPlaced
    }

    /// Luby restart: if enough conflicts have accrued, discard the search tree
    /// (keeping learned clauses, activities and phases) to escape an
    /// unproductive region, and advance the schedule.
    fn maybe_restart(&mut self)
        requires
            old(self).cdcl_invariant(),
        ensures
            final(self).clauses_kept_from(old(self)),
            old(self).watches_complete() ==> final(self).watches_complete(),
            final(self).assumptions_placed_kept(old(self)),
            final(self).notif_kept(old(self)),
    {
        proof { super::external_propagate::lemma_notif_refl(self); }
        if self.schedule.restart_due() {
            self.backjump(0);
            let ghost after_backjump = *self;
            self.schedule.restarted();
            proof { after_backjump.lemma_trail_frame_kept(old(self), self); }
        }
    }

    fn decide<P: ExternalPropagator>(&mut self, propagator: &mut Option<Connected<P>>) -> (r: DecideStep)
        requires
            old(self).cdcl_invariant(),
            old(self).search_state@ is Decide,
            old(self).prop_ok(*old(propagator)),
            *old(propagator) is Some ==> !old(self).notifications_pending_spec(),
            *old(propagator) matches Some(p) ==> p.queued().len() == 0,
        ensures
            final(self).observed_kept(old(self)),
            final(self).kept_from(old(self)),
            final(self).prop_ok(*final(propagator)),
            (*final(propagator) is Some) == (*old(propagator) is Some),
            propagator_progress(*final(propagator)) == propagator_progress(*old(propagator)),
            r is AllAssigned && *final(propagator) is Some ==> !final(self).notifications_pending_spec(),
            old(self).watches_complete() && old(self).propagated_to_trail_end() ==> final(self).watches_complete(),
            r is AllAssigned ==> final(self).same_trail(old(self)) && final(self).propagated == old(self).propagated
                && final(self).incremental.next_assumption == old(self).incremental.next_assumption,
            r is AllAssigned ==> final(self).all_assigned(),
            forall|a: Seq<i32>| #[trigger] old(self).assumptions_placed(a) && old(self).incremental.next_assumption == a.len()
                ==> final(self).assumptions_placed(a),
    {
        let mut lit: Option<i32> = None;
        proof { self.lemma_preserved_refl(); }
        if let Some(p) = propagator {
            let ghost pre_ask = *self;
            lit = self.ask_decision(p);
            proof { lemma_preserved_trans(old(self), &pre_ask, self); }
        }
        let ghost pre_pick = *self;
        proof { lemma_asg_facts(&self.assignment); }
        let lit = match lit {
            Some(lit) => lit,
            None => match self.pick_branch() {
                Some(var) if self.phase[var] => var as i32,
                Some(var) => -(var as i32),
                None => {
                    proof { pre_pick.lemma_none_picked(self, *propagator); }
                    return DecideStep::AllAssigned;
                },
            },
        };
        let ghost picked = *self;
        proof { pre_pick.lemma_decision_ready(&picked, lit as int, *propagator); }
        self.place_decision(lit, propagator);
        DecideStep::Decided
    }

    /// Make `lit` a decision on a new level.
    fn place_decision<P: ExternalPropagator>(&mut self, lit: i32, propagator: &mut Option<Connected<P>>)
        requires
            old(self).cdcl_invariant_without_heap(),
            old(self).unassigned_in_decision_heap_except(abs_lit(lit as int)),
            old(self).prop_ok(*old(propagator)),
            cur_level_view(&old(self).assignment) < u32::MAX,
            lit_ok(lit as int, old(self).num_vars as int),
            old(self).is_used(abs_lit(lit as int)),
            !on_trail(&old(self).assignment, abs_lit(lit as int)),
        ensures
            final(self).observed_kept(old(self)),
            final(self).kept_from(old(self)),
            final(self).prop_ok(*final(propagator)),
            (*final(propagator) is Some) == (*old(propagator) is Some),
            propagator_progress(*final(propagator)) == propagator_progress(*old(propagator)),
            old(self).watches_complete() && old(self).propagated_to_trail_end() ==> final(self).watches_complete(),
            forall|a: Seq<i32>| #[trigger] old(self).assumptions_placed(a) && old(self).incremental.next_assumption == a.len()
                ==> final(self).assumptions_placed(a),
    {
        self.new_trail_level(propagator);
        proof { old(self).lemma_opened_parts(self); }
        let ghost pre_assign = *self;
        self.assign(lit, Reason::Decision);
        count_decision(&mut self.stats);
        proof { old(self).lemma_decision_placed(&pre_assign, self, lit as int, *propagator); }
    }

    /// Ask the propagator for a decision (`cb_decide`): its literal, or `None` for the solver's own
    /// choice. What else it returned stays queued for the next round of external propagation.
    fn ask_decision<P: ExternalPropagator>(&mut self, p: &mut Connected<P>) -> (r: Option<i32>)
        requires
            old(self).cdcl_invariant(),
            old(self).search_state@ is Decide,
            old(self).notif_inv(old(p).notifications_received()),
            !old(self).notifications_pending_spec(),
            old(p).wf(),
            old(self).observed_matches_propagator(*old(p)),
            old(p).queued().len() == 0,
        ensures
            final(self).observed_kept(old(self)),
            final(self).preserved_from(old(self)),
            final(self).notif_inv(final(p).notifications_received()),
            final(p).progress() == old(p).progress(),
            final(p).wf(),
            final(self).observed_matches_propagator(*final(p)),
            !final(self).notifications_pending_spec(),
            final(self).same_trail(old(self)) && final(self).propagated == old(self).propagated
                && final(self).incremental.next_assumption == old(self).incremental.next_assumption,
            r matches Some(l) ==> l != 0 && l != i32::MIN && 1 <= abs_lit(l as int) <= final(self).num_vars
                && !on_trail(&final(self).assignment, abs_lit(l as int)) && final(self).is_used(abs_lit(l as int)),
    {
        let ghost pre_decide_prop = *p;
        proof { assert(call_ok(self.search_control(), Callback::Decide)); }
        let suggested = p.cb_decide();
        proof { old(self).lemma_obs_kept(old(self), pre_decide_prop, *p); }
        if suggested == 0 {
            return None;
        }
        if !self.is_observed_lit(suggested) {
            panic_bad_decision(suggested);
        }
        proof { self.lemma_decision_answer(suggested); }
        if !self.assignment.var_unset(suggested.unsigned_abs() as usize) {
            panic_bad_decision(suggested);
        }
        // An observed variable is a variable of the solver.
        let ghost pre_mark = *self;
        self.mark_used(suggested.unsigned_abs() as usize);
        proof { pre_mark.lemma_decision_used(old(self), self, suggested as int); }
        Some(suggested)
    }

    /// Build the satisfying model, variable-indexed (index 0 unused): `model[v]` is whether `v` is
    /// on the trail.
    pub(crate) fn extract_model(&self) -> (model: Vec<bool>)
        requires
            self.parts_ok(),
        ensures
            self.model_of_trail(model@),
    {
        proof { lemma_asg_facts(&self.assignment); }
        let mut model: Vec<bool> = Vec::new();
        for v in 0..self.num_vars + 1
            invariant
                self.parts_ok(),
                model@.len() == v,
                forall|u: int| 1 <= u < v ==> (#[trigger] model@[u] <==> self.holds(u)),
        {
            model.push(self.assignment.var_value(v));
        }
        model
    }
}
} // verus!

verus! {
impl Internal {
    /// Handle one conflict above level 0: learn the 1-UIP clause, backjump,
    /// record it, decay activity, assert the learned literal, and periodically
    /// shrink the learned-clause database.
    fn handle_conflict(&mut self, conflict: usize, tracer: &mut ProofRecorder<'_>)
        requires
            old(self).cdcl_invariant(),
            old(self).watches_complete_unless_refuted(),
            old(self).proof_consistent(old(tracer)),
            old(self).root_conflict is None,
            old(self).conflict_at_level(conflict as int),
            old(self).search_state@ is ConflictAnalysis,
        ensures
            final(self).searched_from(final(tracer), old(tracer)),
            final(self).search_state@ is Learning,
            final(self).root_conflict == old(self).root_conflict,
            final(self).num_vars == old(self).num_vars,
            final(self).assumptions_placed_kept(old(self)),
            final(self).notif_kept(old(self)),
    {
        let ghost pre_analyze_steps = tracer.steps();
        proof { self.lemma_analyze_pre(conflict as int); }
        let learned = self.analyze(conflict);
        proof { old(self).lemma_notif_frame(self); }
        let ghost after_analyze = *self;
        self.enter(Ghost(SearchState::Learning));
        proof { after_analyze.lemma_frame_trans(old(self), self); }
        let asserting = *learned.clause.last().unwrap();
        let ghost c0 = learned.clause@;
        let mut clause = learned.clause;
        // Watch the asserting literal (slot 0) and the highest-level other literal (slot 1), so a
        // later backtrack that unassigns the asserting literal also unassigns a watch.
        self.order_for_watching(&mut clause);
        let target = self.backtrack_level(learned.backjump_level);
        let ghost pre_count = *self;
        if target != learned.backjump_level {
            count_chrono_backtrack(&mut self.stats);
        }
        proof { pre_count.lemma_frame_trans(old(self), self); }
        let ghost (pre_backjump_assignment, pre_backjump) = (self.assignment, *self);
        self.backjump(target);
        proof { old(self).lemma_learned_proper(pre_analyze_steps, conflict as int, c0, clause@, learned.antecedents@); }
        let ghost after_backjump = *self;
        proof { super::external_propagate::lemma_notif_trans(old(self), &pre_backjump, self); }
        let ci = self.record_learned(&clause, learned.lbd, &learned.antecedents, tracer);
        proof { after_backjump.lemma_learned_recorded(self, old(self), &pre_backjump_assignment, c0, clause@, learned.backjump_level as int); }
        let ghost after_record = *self;
        self.watch_clause(ci, &clause, true);
        self.decay();
        let ghost after_watch = *self;
        proof { self.lemma_asserting(&pre_backjump_assignment, cur_level_view(&old(self).assignment), c0, learned.backjump_level as int, target as int, view_clause(clause@), ci as int); }
        self.assign_lit_as_implied_by(asserting, ci);
        proof {
            after_backjump.lemma_learned_decision_heap(&pre_backjump_assignment, &after_watch, c0, clause@, ci as int);
            after_backjump.lemma_learned_complete(&after_record, &after_watch, self, ci as int, asserting as int);
        }
        let ghost after_assign = *self;
        self.reduce_if_due(tracer);
        proof { old(self).lemma_learned_kept(&pre_backjump, &after_backjump, &after_watch, &after_assign, self); }
    }

    /// Put the asserting literal (the last one) first and the highest-level other literal second.
    pub(crate) fn order_for_watching(&self, clause: &mut [i32])
        requires
            old(clause)@.len() >= 1,
            forall|k: int| 0 <= k < old(clause)@.len() ==>
                abs_lit(#[trigger] old(clause)@[k] as int) < num_vars_view(&self.assignment),
        ensures
            final(clause)@.len() == old(clause)@.len(),
            same_lits(view_clause(final(clause)@), view_clause(old(clause)@)),
            final(clause)@[0] == old(clause)@.last(),
            forall|k: int| 0 <= k < final(clause)@.len() ==>
                abs_lit(#[trigger] final(clause)@[k] as int) < num_vars_view(&self.assignment),
            forall|k: int| 1 <= k < final(clause)@.len() ==>
                level_view(&self.assignment, abs_lit(#[trigger] final(clause)@[k] as int))
                    <= level_view(&self.assignment, abs_lit(final(clause)@[1] as int)),
    {
        let ghost original = clause@;
        let last = clause.len() - 1;
        clause.swap(0, last);
        let ghost swapped = clause@;
        proof { lemma_swap_in_range(original, swapped, last as int, num_vars_view(&self.assignment)); }
        if clause.len() > 1 {
            // The highest level, the last one on a tie.
            let mut highest = 1usize;
            let mut best = self.assignment.level_of(clause[1].unsigned_abs() as usize);
            let mut k = 2usize;
            while k < clause.len()
                invariant
                    highest_level_inv(clause@, swapped, k as int, highest as int, num_vars_view(&self.assignment)),
                    best as int == level_view(&self.assignment, abs_lit(swapped[highest as int] as int)),
                    forall|t: int| 1 <= t < k ==> level_view(&self.assignment, abs_lit(#[trigger] swapped[t] as int)) <= best,
                decreases clause.len() - k,
            {
                let lvl = self.assignment.level_of(clause[k].unsigned_abs() as usize);
                if lvl >= best {
                    best = lvl;
                    highest = k;
                }
                k += 1;
            }
            clause.swap(1, highest);
            proof { lemma_two_swaps_same_lits(original, swapped, clause@, highest as int); }
        } else {
            proof { lemma_same_lits_trans(view_clause(original), view_clause(swapped), view_clause(clause@)); }
        }
    }
}
} // verus!

verus! {
impl Internal {
    /// Shrink the learned-clause database when enough clauses have been learned.
    pub(crate) fn reduce_if_due(&mut self, tracer: &mut ProofRecorder<'_>)
        requires
            old(self).cdcl_invariant(),
            old(self).watches_complete_unless_refuted(),
            old(self).proof_consistent(old(tracer)),
        ensures
            final(self).used == old(self).used,
            final(self).searched_from(final(tracer), old(tracer)),
            final(self).assignment == old(self).assignment,
            final(self).incremental == old(self).incremental,
            final(self).search_state == old(self).search_state,
            final(self).root_conflict == old(self).root_conflict,
            final(self).num_vars == old(self).num_vars,
    {
        if self.schedule.reduce_due(&self.stats) {
            let started = Instant::now();
            self.reduce_db(tracer);
            self.stats.add_reduce(started);
            self.schedule.delay_reduce(&self.stats);
        }
    }

    pub(crate) fn backtrack_level(&self, jump: u32) -> (target: u32)
        requires
            (jump as int) < cur_level_view(&self.assignment),
        ensures
            jump <= target,
            (target as int) < cur_level_view(&self.assignment),
    {
        let level = self.assignment.cur_level();
        let assumption_levels = self.incremental.next_assumption as u32;
        if level - jump > CHRONO_LEVEL_LIMIT && jump >= assumption_levels {
            level - 1
        } else {
            jump
        }
    }

    /// Derive the empty clause from a level-0 conflict and emit its LRUP step.
    fn finish_unsat(&mut self, conflict: usize, tracer: &mut ProofRecorder<'_>)
        requires
            old(self).cdcl_invariant(),
            old(self).proof_consistent(old(tracer)),
            old(self).root_refuted(conflict as int),
        ensures
            final(self).refuted_from_search(old(self), final(tracer), old(tracer)),
    {
        proof { self.lemma_root_trail(); }
        // Replay root assignments in their original propagation order, then
        // cite the conflicting clause.
        let mut antecedents: Vec<i64> = Vec::new();
        let mut included = vec![false; self.clauses.len()];
        let trail = self.assignment.trail();
        for &lit in it: trail
            invariant
                self.replay_inv(old(self), trail@, antecedents@, included@, it.index() as int),
        {
            let var = lit.unsigned_abs() as usize;
            proof { self.lemma_replay_lit(trail@, it.index() as int, lit); }
            if let Reason::Clause(reason) = self.assignment.reason_of(var) {
                proof { self.lemma_replay_reason(it.index() as int, reason, included@); }
                if !included[reason] {
                    included[reason] = true;
                    antecedents.push(self.clauses.id(reason));
                }
            }
        }
        antecedents.push(self.clauses.id(conflict));
        proof { lemma_root_refutation(tracer.steps(), db_view(&self.clauses), trail_view(&self.assignment), trail_reasons(&self.assignment), conflict as int, antecedents@); }
        proof { self.lemma_refutation_ants_live(tracer, antecedents@, conflict as int); }
        let empty_id = self.record_refutation(&antecedents, tracer);
        let ghost pre_conclude = *tracer;
        tracer.conclude_unsat(empty_id);
        proof { self.lemma_concluded(tracer, &pre_conclude); }
    }
}
} // verus!

verus! {
impl Internal {
    /// Undo every decision level above `new_level` and rewind the cursors that
    /// walk the trail: propagation, propagator notification, and the next
    /// assumption to place.
    pub(crate) fn backjump(&mut self, new_level: u32)
        requires
            old(self).cdcl_invariant(),
        ensures
            final(self).used == old(self).used,
            final(self).backjumped_from(old(self), new_level as int),
            final(self).incremental.assumptions == old(self).incremental.assumptions,
            final(self).incremental.failed_core == old(self).incremental.failed_core,
            old(self).watches_complete() ==> final(self).watches_complete(),
            final(self).assumptions_placed_kept(old(self)),
            final(self).incremental.observed == old(self).incremental.observed,
            final(self).notif_kept(old(self)),
    {
        let start_of_undone_levels = self
            .assignment
            .backtrack(new_level, &mut self.order, &self.activity);
        let ghost after_backtrack = *self;
        self.propagated = self.propagated.min(start_of_undone_levels);
        self.incremental.notified = self.incremental.notified.min(start_of_undone_levels);
        self.incremental.next_assumption = self
            .incremental
            .next_assumption
            .min(self.assignment.cur_level() as usize);
        proof { old(self).lemma_backjumped(&after_backtrack, self, new_level as int, start_of_undone_levels as int); }
    }
}
} // verus!
/// Conflict budget for one solve: `Some(limit)` gives up after `limit`
/// conflicts, counted from the solver's running total at the start.
struct ConflictBudget {
    limit: Option<u64>,
    conflicts_at_start: u64,
}

impl ConflictBudget {
    fn new(limit: Option<u64>, stats: &crate::stats::Stats) -> ConflictBudget {
        ConflictBudget {
            limit,
            conflicts_at_start: stats.conflicts,
        }
    }

    fn exhausted(&self, stats: &crate::stats::Stats) -> bool {
        self.limit
            .is_some_and(|limit| stats.conflicts - self.conflicts_at_start > limit)
    }
}

verus! {
/// Outcome of [`Internal::search_loop`], mapped to the public result by the
/// caller.
pub(crate) enum SearchEnd {
    /// Satisfiable; read the model with `extract_model`.
    Sat,
    /// Level-0 conflict; the index is the conflict clause for `finish_unsat`.
    UnsatRoot(usize),
    /// Unsatisfiable under the assumptions; carries the failed core.
    UnsatCore(FailedCore),
    /// Budget exhausted, or was terminated
    Unknown,
}

/// Result of one propagate-to-fixpoint step.
enum PropOutcome {
    /// Reached fixpoint with no conflict.
    Ok,
    /// Level-0 conflict; the index is the conflict clause.
    UnsatRoot(usize),
    /// Conflict budget exhausted.
    Budget,
}

/// Result of decide.
enum DecideStep {
    Decided,
    /// Every variable is assigned.
    AllAssigned,
}

/// Result of placing the next pending assumption.
enum AssumeStep {
    /// Assigned one assumption as a decision; re-propagate.
    Placed,
    /// No assumptions remain; proceed to free branching.
    AllPlaced,
    /// An assumption was already falsified; carries the failed core.
    Core(FailedCore),
}
} // verus!

/// The i-th term (i >= 1) of the Luby restart sequence: 1,1,2,1,1,2,4,...
fn luby(mut i: u64) -> u64 {
    let mut k = 1u64;
    loop {
        // Within a completed power-of-two block: i == 2^k - 1 gives 2^(k-1).
        if i == (1 << k) - 1 {
            return 1 << (k - 1);
        }
        // Otherwise recurse into the block by subtracting the prefix.
        if i < (1 << k) - 1 {
            i -= (1 << (k - 1)) - 1;
            k = 1;
            continue;
        }
        k += 1;
    }
}

verus! {
impl Internal {
    /// Record a learned clause in the proof and add it to the clause DB under the same ID.
    pub(crate) fn record_learned(
        &mut self,
        clause: &[i32],
        lbd: u32,
        antecedents: &[i64],
        tracer: &mut ProofRecorder<'_>,
    ) -> (ci: usize)
        requires
            old(self).proof_consistent(old(tracer)),
            proper_lrup_step(proof_clauses(old(tracer).steps()), view_clause(clause@), antecedents@),
            all_live(old(tracer).steps(), antecedents@),
        ensures
            final(self).used == old(self).used,
            final(self).derived_recorded_from(old(self), final(tracer), old(tracer), clause@),
            ci == db_view(&old(self).clauses).len(),
    {
        let ghost (pre_record_db, pre_record_steps) = (db_view(&self.clauses), tracer.steps());
        let id = self.fresh_clause_id();
        tracer.add_rup(id, clause.len() > 1, clause, antecedents);
        let ci = self.clauses.push(clause, true, lbd, id);
        proof {
            lemma_record_clause(pre_record_db, pre_record_steps, tracer.steps().last(), view_clause(clause@), true);
            lemma_push_step(pre_record_steps, tracer.steps().last());
        }
        ci
    }

    /// Record the empty clause in the proof. It has no clause DB entry. Returns its ID.
    pub(crate) fn record_refutation(&mut self, antecedents: &[i64], tracer: &mut ProofRecorder<'_>) -> (id: i64)
        requires
            old(self).proof_consistent(old(tracer)),
            proper_lrup_step(proof_clauses(old(tracer).steps()), Seq::<int>::empty(), antecedents@),
            all_live(old(tracer).steps(), antecedents@),
        ensures
            final(self).proof_consistent(final(tracer)),
            refuted_from(final(tracer), old(tracer)),
            live(final(tracer).steps(), id as int),
            proof_clauses(final(tracer).steps())[id - 1].len() == 0,
            *final(self) == (Internal { next_clause_id: final(self).next_clause_id, ..*old(self) }),
    {
        let ghost pre_record_steps = tracer.steps();
        let id = self.fresh_clause_id();
        let empty: &[i32] = &[];
        proof { lemma_empty_view(empty@); }
        tracer.add_rup(id, false, empty, antecedents);
        proof { lemma_proof_step_added(db_view(&self.clauses), pre_record_steps, tracer.steps()); }
        id
    }
}

/// Print `stats` to stdout. Opaque to Verus (formatting).
#[verifier::external_body]
fn print_report(stats: &crate::stats::Stats) {
    print!("{}", stats.report());
}

// Panics because a `cb_decide` answer is not an unassigned observed variable.
#[verifier::external_body]
fn panic_bad_decision(lit: i32)
    ensures
        false,
{
    panic!("cb_decide returned {lit}, which is not an unassigned observed variable")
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
use crate::specs::satisfiability::*;
#[allow(unused_imports)]
use super::clausedb::*;
#[allow(unused_imports)]
use super::assignment::*;
#[allow(unused_imports)]
use super::analyze::*;
#[allow(unused_imports)]
use crate::proof::analysis::*;
#[allow(unused_imports)]
use crate::proof::closure::*;
#[allow(unused_imports)]
use crate::specs::protocol::*;
#[allow(unused_imports)]
use crate::proof::refutation::*;
#[allow(unused_imports)]
use crate::proof::rup::*;
#[allow(unused_imports)]
use crate::proof::trail::*;
#[allow(unused_imports)]
use super::external_propagate::*;
#[allow(unused_imports)]
use super::assume::*;
#[allow(unused_imports)]
use super::heap::*;
#[allow(unused_imports)]
use super::watch::*;
#[allow(unused_imports)]
use super::*;
#[allow(unused_imports)]
use crate::tracer::*;

/// Opaque to Verus.
#[verifier::external_type_specification]
#[verifier::external_body]
#[allow(dead_code, unreachable_pub)]
pub(crate) struct ExSchedule(Schedule);

// Claims nothing: the schedule only decides when to restart and reduce.
#[allow(unsafe_code)]
pub(crate) assume_specification[ Schedule::new ]() -> Schedule;

/// Opaque to Verus.
#[verifier::external_type_specification]
#[verifier::external_body]
#[allow(dead_code, unreachable_pub)]
struct ExConflictBudget(ConflictBudget);

// These claim nothing: the schedule, the budget and the counters only decide when to restart,
// reduce or stop, and what to report. Each can only change the value it is given.
#[allow(unsafe_code)]
pub(crate) assume_specification[ Schedule::reset_restarts ](s: &mut Schedule);

#[allow(unsafe_code)]
pub(crate) assume_specification[ Schedule::restart_due ](s: &Schedule) -> bool;

#[allow(unsafe_code)]
pub(crate) assume_specification[ Schedule::restarted ](s: &mut Schedule);

#[allow(unsafe_code)]
pub(crate) assume_specification[ Schedule::count_conflict ](s: &mut Schedule);

#[allow(unsafe_code)]
pub(crate) assume_specification[ Schedule::reduce_due ](s: &Schedule, stats: &crate::stats::Stats) -> bool;

#[allow(unsafe_code)]
pub(crate) assume_specification[ Schedule::delay_reduce ](s: &mut Schedule, stats: &crate::stats::Stats);

#[allow(unsafe_code)]
assume_specification[ ConflictBudget::new ](limit: Option<u64>, stats: &crate::stats::Stats) -> ConflictBudget;

#[allow(unsafe_code)]
assume_specification[ ConflictBudget::exhausted ](b: &ConflictBudget, stats: &crate::stats::Stats) -> bool;

#[allow(unsafe_code)]
pub(crate) assume_specification[ count_chrono_backtrack ](stats: &mut crate::stats::Stats);

#[allow(unsafe_code)]
pub(crate) assume_specification[ count_decision ](stats: &mut crate::stats::Stats);

/// An UNSAT outcome's proof has the inputs `rec` had, contains a live empty clause, and has the
/// late flag `rec` had.
pub(crate) open spec fn unsat_from(o: CdclOutcome, rec: &ProofRecorder<'_>) -> bool {
    o matches CdclOutcome::Unsat(proof) ==> {
        &&& originals(proof.steps_view()) == originals(rec.steps())
        &&& has_live_empty(proof.steps_view())
        &&& proof.late_inputs() == rec.late_inputs()
    }
}

/// A SAT outcome's model satisfies the inputs `rec` had.
pub(crate) open spec fn sat_from(o: CdclOutcome, rec: &ProofRecorder<'_>) -> bool {
    o matches CdclOutcome::Sat(m) ==> formula_satisfied(assignment_of(m@), originals(rec.steps()))
}

/// `rec` contains a live empty clause, with the inputs and late flag of `rec0`.
pub(crate) open spec fn refuted_from(rec: &ProofRecorder<'_>, rec0: &ProofRecorder<'_>) -> bool {
    &&& has_live_empty(rec.steps())
    &&& originals(rec.steps()) == originals(rec0.steps())
    &&& rec.late_inputs() == rec0.late_inputs()
}

/// The negations of the literals of `core`.
pub(crate) open spec fn negated_core(core: Seq<i32>) -> Clause {
    Seq::new(core.len(), |k: int| -(core[k] as int))
}

/// `core` contains a literal and its negation.
pub(crate) open spec fn has_clash(core: Seq<i32>) -> bool {
    exists|j: int, k: int| 0 <= j < core.len() && 0 <= k < core.len() && #[trigger] core[j] as int == -(#[trigger] core[k] as int)
}

/// `core` is a justified failed-assumption core: nonempty, made of nonzero assumptions, and either
/// it contains a literal and its negation, or its negations are a live clause of `steps`.
pub(crate) open spec fn core_justified(assumptions: Seq<i32>, core: Seq<i32>, steps: Seq<ProofStep>) -> bool {
    &&& core.len() > 0
    &&& forall|k: int| 0 <= k < core.len() ==> assumptions.contains(#[trigger] core[k])
    &&& forall|k: int| 0 <= k < core.len() ==> #[trigger] core[k] != 0
    &&& has_clash(core) || exists|id: int| #[trigger] live(steps, id) && proof_clauses(steps)[id - 1] == negated_core(core)
}

/// Every model of `f` makes some literal of `core` false.
pub(crate) open spec fn core_refuted(f: Formula, core: Seq<i32>) -> bool {
    forall|a: crate::specs::satisfiability::Assignment| formula_satisfied(a, f) ==>
        exists|k: int| 0 <= k < core.len() && !lit_satisfied(a, #[trigger] core[k] as int)
}

/// Every assumption is a literal of the first `n` variables.
pub(crate) open spec fn assumptions_ok(assumptions: Seq<i32>, n: int) -> bool {
    forall|k: int| 0 <= k < assumptions.len() ==> lit_ok(#[trigger] assumptions[k] as int, n)
}

/// While `order_for_watching` looks for the highest-level literal from slot 2 on: the clause is
/// still `swapped`, the best slot so far is one of slots `1..`, and every literal is in range.
#[verifier::inline]
pub(crate) open spec fn highest_level_inv(c: Seq<i32>, swapped: Seq<i32>, k: int, highest: int, n: int) -> bool {
    &&& 2 <= k
    &&& 1 <= highest < c.len()
    &&& c == swapped
    &&& forall|j: int| 0 <= j < swapped.len() ==> abs_lit(#[trigger] swapped[j] as int) < n
}

impl Internal {
    /// `run`'s precondition: the invariant holds, the clause DB is consistent with the proof, no
    /// input came late, and the solver is at the root with any root conflict false.
    pub(crate) open spec fn run_pre(&self, rec: &ProofRecorder<'_>) -> bool {
        &&& self.cdcl_invariant()
        &&& self.watches_complete_unless_refuted()
        &&& self.proof_consistent(rec)
        &&& !rec.late_inputs()
        &&& self.at_root()
        &&& self.observed_used()
    }

    /// What `finish_unsat` guarantees, from `old`: the proof contains a live empty clause, with
    /// the inputs and late flag of `rec0`, the search is still ready, and only the clause ID
    /// counter changed.
    pub(crate) open spec fn refuted_from_search(&self, old: &Internal, rec: &ProofRecorder<'_>, rec0: &ProofRecorder<'_>) -> bool {
        &&& refuted_from(rec, rec0)
        &&& self.cdcl_invariant()
        &&& self.proof_consistent(rec)
        &&& *self == (Internal { next_clause_id: self.next_clause_id, ..*old })
    }

    /// What `solve_incremental` guarantees, from `old` and `rec0`: the search invariant, complete
    /// watches unless refuted, a consistent proof and a root conflict false at the root; the
    /// inputs are those of `rec0`, the pending assumptions are cleared, and
    /// - `Unsat` with no failed assumption: the proof has a live empty clause;
    /// - failed assumptions only with `Unsat`: they are assumptions of the solve, and contain a
    ///   literal and its negation or have their negations as a live clause (`core_justified`);
    /// - `Sat`: every clause of the DB that is not deleted has a true literal, and every assumption
    ///   of the solve is true.
    pub(crate) open spec fn solved_from(&self, old: &Internal, rec: &ProofRecorder<'_>, rec0: &ProofRecorder<'_>, r: SolveResult) -> bool {
        &&& self.cdcl_invariant()
        &&& self.watches_complete_unless_refuted()
        &&& self.proof_consistent(rec)
        &&& self.root_conflict matches Some(c) ==> self.root_refuted(c as int)
        &&& inputs_grown_from(rec, rec0)
        &&& self.incremental.assumptions@.len() == 0
        &&& r is Unsat && self.incremental.failed_core@.len() == 0 ==> has_live_empty(rec.steps())
        &&& self.incremental.failed_core@.len() > 0 ==> r is Unsat
            && core_justified(old.incremental.assumptions@, self.incremental.failed_core@, rec.steps())
        &&& r is Sat ==> self.model_ok() && self.all_assigned() && self.all_hold(old.incremental.assumptions@)
    }

    /// Literal `l` is true in the current assignment.
    pub(crate) open spec fn holds(&self, l: int) -> bool {
        trail_view(&self.assignment).contains(l)
    }

    /// `m` has one entry per variable slot, and `m[v]` is whether `v` is on the trail.
    pub(crate) open spec fn model_of_trail(&self, m: Seq<bool>) -> bool {
        &&& m.len() == self.num_vars + 1
        &&& forall|v: int| 1 <= v <= self.num_vars ==> (#[trigger] m[v] <==> self.holds(v))
    }

    /// Some literal of `c` is on the trail.
    pub(crate) open spec fn holds_some(&self, c: Clause) -> bool {
        exists|l: int| c.contains(l) && self.holds(l)
    }

    /// While the search loop runs, from `s0` and `rec0`: as `search_loop_progress`, and the watches
    /// are complete.
    pub(crate) open spec fn search_loop_kept(
        &self,
        s0: &Internal,
        rec: &ProofRecorder<'_>,
        rec0: &ProofRecorder<'_>,
        assumptions: Seq<i32>,
        no_propagator: bool,
    ) -> bool {
        &&& self.search_loop_progress(s0, rec, rec0, assumptions, no_propagator)
        &&& self.watches_complete_unless_refuted()
    }

    /// What the search loop keeps up to its end, from `s0` and `rec0`: the search invariant and a
    /// consistent proof, inputs were only appended (none without a propagator), the root conflict
    /// is that of `s0`, no variable is lost, and the assumptions are literals of the variables.
    pub(crate) open spec fn search_loop_progress(
        &self,
        s0: &Internal,
        rec: &ProofRecorder<'_>,
        rec0: &ProofRecorder<'_>,
        assumptions: Seq<i32>,
        no_propagator: bool,
    ) -> bool {
        &&& self.cdcl_invariant()
        &&& self.proof_consistent(rec)
        &&& inputs_grown_from(rec, rec0)
        &&& no_propagator ==> inputs_kept_from(rec, rec0)
        &&& self.root_conflict is None
        &&& self.root_conflict == s0.root_conflict
        &&& self.num_vars >= s0.num_vars
        &&& assumptions_ok(assumptions, s0.num_vars as int)
    }

    /// The search loop's invariant: as `search_loop_kept`, and a pending conflict is false.
    #[verifier::inline]
    pub(crate) open spec fn search_loop_inv(
        &self,
        s0: &Internal,
        rec: &ProofRecorder<'_>,
        rec0: &ProofRecorder<'_>,
        pending: Option<usize>,
        assumptions: Seq<i32>,
        no_propagator: bool,
    ) -> bool {
        &&& self.search_loop_kept(s0, rec, rec0, assumptions, no_propagator)
        &&& pending matches Some(c) ==> conflict_wf(trail_view(&self.assignment), db_view(&self.clauses), c as int)
    }

    /// `search_loop`'s promise, from `s0` and `rec0`: as `search_loop_kept`, a root conflict is
    /// false at the root, a failed-assumption core only comes with assumptions, and a model
    /// satisfies every clause of the DB that is not deleted.
    pub(crate) open spec fn search_loop_post(
        &self,
        s0: &Internal,
        rec: &ProofRecorder<'_>,
        rec0: &ProofRecorder<'_>,
        end: SearchEnd,
        assumptions: Seq<i32>,
        no_propagator: bool,
    ) -> bool {
        &&& self.search_loop_progress(s0, rec, rec0, assumptions, no_propagator)
        &&& !(end is UnsatRoot) ==> self.watches_complete_unless_refuted()
        &&& end matches SearchEnd::UnsatRoot(c) ==> self.root_refuted(c as int)
        &&& end matches SearchEnd::UnsatCore(c) ==> assumptions.len() > 0 && failed_core_ok(c, assumptions, rec.steps())
        &&& end is Sat ==> self.model_ok() && self.all_assigned() && self.all_hold(assumptions)
        &&& end is Sat ==> self.search_state@ is SolutionAnalysis
        &&& end is UnsatCore ==> self.search_state@ is Decide
        &&& end is UnsatRoot ==> self.search_state@ is ConflictAnalysis
    }

    /// The assignment, the propagation cursor, the watches and the clause DB are those of `old`.
    pub(crate) open spec fn same_assignment_and_watches(&self, old: &Internal) -> bool {
        &&& self.assignment == old.assignment
        &&& self.propagated == old.propagated
        &&& self.watches == old.watches
        &&& self.clauses == old.clauses
    }

    /// Every used variable is assigned: `v` or `-v` is on the trail.
    pub(crate) open spec fn all_assigned(&self) -> bool {
        forall|v: int| 1 <= v <= self.num_vars && self.is_used(v) ==> #[trigger] self.holds(v) || self.holds(-v)
    }

    /// Every literal of `lits` is on the trail.
    pub(crate) open spec fn all_hold(&self, lits: Seq<i32>) -> bool {
        forall|k: int| 0 <= k < lits.len() ==> trail_view(&self.assignment).contains(#[trigger] lits[k] as int)
    }

    /// Clause `c` has a true literal.
    pub(crate) open spec fn clause_true(&self, c: int) -> bool {
        exists|l: int| #[trigger] db_view(&self.clauses)[c].lits.contains(l) && trail_view(&self.assignment).contains(l)
    }

    /// Every clause of the DB that is not deleted has a true literal.
    pub(crate) open spec fn model_ok(&self) -> bool {
        forall|c: int| 0 <= c < db_view(&self.clauses).len() && !db_view(&self.clauses)[c].deleted
            ==> #[trigger] self.clause_true(c)
    }

    /// `propagate_to_fixpoint`'s promise: as `searched_from`, and a root conflict is false at the
    /// root.
    spec fn propagate_to_fixpoint_post(&self, rec: &ProofRecorder<'_>, rec0: &ProofRecorder<'_>, r: PropOutcome) -> bool {
        &&& self.searched_from(rec, rec0)
        &&& r matches PropOutcome::UnsatRoot(c) ==> self.root_refuted(c as int)
    }

    /// While `propagate_to_fixpoint` resolves conflicts: as `searched_from`, and the next conflict
    /// to handle is false.
    #[verifier::inline]
    pub(crate) open spec fn fixpoint_inv(&self, rec: &ProofRecorder<'_>, rec0: &ProofRecorder<'_>, next: Option<usize>) -> bool {
        &&& self.searched_from(rec, rec0)
        &&& next matches Some(c) ==> conflict_wf(trail_view(&self.assignment), db_view(&self.clauses), c as int)
    }

    /// `max` is the highest level of a literal of clause `ci` (0 for no literal at a higher level).
    pub(crate) open spec fn max_level_at(&self, ci: int, max: int) -> bool {
        let lits = db_view(&self.clauses)[ci].lits;
        &&& forall|m: int| #[trigger] lits.contains(m) ==> level_view(&self.assignment, abs_lit(m)) <= max
        &&& max == 0 || exists|m: int| #[trigger] lits.contains(m) && level_view(&self.assignment, abs_lit(m)) == max
    }

    /// While `max_level_of_clause` looks at the first `position` literals of clause `ci`: `max` is
    /// their highest level.
    #[verifier::inline]
    pub(crate) open spec fn max_level_inv(&self, ci: int, position: int, max: int) -> bool {
        let lits = db_view(&self.clauses)[ci].lits;
        &&& self.parts_ok()
        &&& 0 <= ci < db_view(&self.clauses).len()
        &&& !db_view(&self.clauses)[ci].deleted
        &&& forall|t: int| 0 <= t < position ==> level_view(&self.assignment, abs_lit(#[trigger] lits[t])) <= max
        &&& max == 0 || exists|t: int| 0 <= t < position && level_view(&self.assignment, abs_lit(#[trigger] lits[t])) == max
    }

    /// The invariant holds, and the clause DB, the next ID and the variables are those of `old`.
    pub(crate) open spec fn clauses_kept_from(&self, old: &Internal) -> bool {
        &&& self.cdcl_invariant()
        &&& self.clauses == old.clauses
        &&& self.next_clause_id == old.next_clause_id
        &&& self.num_vars == old.num_vars
        &&& self.root_conflict == old.root_conflict
        &&& self.search_state == old.search_state
    }

    /// The invariant holds, and the clause DB, the next ID, the root conflict and the search
    /// state are those of `old`, with no variable lost.
    pub(crate) open spec fn kept_from(&self, old: &Internal) -> bool {
        &&& self.cdcl_invariant()
        &&& self.clauses == old.clauses
        &&& self.next_clause_id == old.next_clause_id
        &&& self.root_conflict == old.root_conflict
        &&& self.num_vars >= old.num_vars
        &&& self.search_state == old.search_state
    }

    /// Every trail literal of `old` at a level up to the current one is still on the trail, at the
    /// same level, and the current level did not rise.
    pub(crate) open spec fn trail_kept_from(&self, old: &Internal) -> bool {
        let a0 = &old.assignment;
        let a1 = &self.assignment;
        &&& cur_level_view(a1) <= cur_level_view(a0)
        &&& forall|j: int| 0 <= j < trail_view(a0).len() && #[trigger] trail_levels(a0)[j] <= cur_level_view(a1) ==>
            exists|k: int| 0 <= k < trail_view(a1).len() && trail_view(a1)[k] == trail_view(a0)[j]
                && trail_levels(a1)[k] == trail_levels(a0)[j]
    }

    /// As `kept_from`, the trail only lost whole levels (`trail_kept_from`), complete watches stay
    /// complete, and placed assumptions stay placed.
    pub(crate) open spec fn preserved_from(&self, old: &Internal) -> bool {
        &&& self.kept_from(old)
        &&& self.trail_kept_from(old)
        &&& old.watches_complete() ==> self.watches_complete()
        &&& self.assumptions_placed_kept(old)
    }

    /// `backjump`'s promise: the invariant holds, the assignment is backjumped to `nl`, and only
    /// the assignment, the decision heap and the cursors changed.
    pub(crate) open spec fn backjumped_from(&self, old: &Internal, nl: int) -> bool {
        &&& self.cdcl_invariant()
        &&& backjumped(&old.assignment, &self.assignment, nl)
        &&& self.clauses == old.clauses
        &&& self.watches == old.watches
        &&& self.next_clause_id == old.next_clause_id
        &&& self.num_vars == old.num_vars
        &&& self.learned == old.learned
        &&& self.seen_stamp == old.seen_stamp
        &&& self.seen_gen == old.seen_gen
        &&& self.root_conflict == old.root_conflict
        &&& self.used == old.used
        &&& self.search_state == old.search_state
    }

    /// `record_learned`'s promise: the derived clause `clause` was appended to the clause DB and to
    /// the proof, which stay consistent; the inputs and late flag are unchanged; only the clause DB
    /// and the ID counter changed.
    pub(crate) open spec fn derived_recorded_from(
        &self,
        old: &Internal,
        rec: &ProofRecorder<'_>,
        rec0: &ProofRecorder<'_>,
        clause: Seq<i32>,
    ) -> bool {
        &&& self.proof_consistent(rec)
        &&& originals(rec.steps()) == originals(rec0.steps())
        &&& rec.late_inputs() == rec0.late_inputs()
        &&& *self == (Internal { clauses: self.clauses, next_clause_id: self.next_clause_id, ..*old })
        &&& db_view(&self.clauses) == db_view(&old.clauses).push(db_view(&self.clauses).last())
        &&& db_view(&self.clauses).last().lits == view_clause(clause)
        &&& !db_view(&self.clauses).last().deleted
        &&& db_view(&self.clauses).last().learned
    }

    /// While `finish_unsat` cites the reasons of the first `i` trail positions (`t` is the trail
    /// slice): nothing changed since `s0`, the trail is a root trail, `ants` cites exactly those
    /// reasons in order, and `inc` marks the clauses cited.
    #[verifier::inline]
    pub(crate) open spec fn replay_inv(&self, s0: &Internal, t: Seq<i32>, ants: Seq<i64>, inc: Seq<bool>, i: int) -> bool {
        let trail = trail_view(&self.assignment);
        let reasons = trail_reasons(&self.assignment);
        let db = db_view(&self.clauses);
        &&& *self == *s0
        &&& root_trail_wf(trail, reasons, db)
        &&& db_wf(&self.clauses)
        &&& forall|j: int| 0 <= j < trail.len() ==> abs_lit(#[trigger] trail[j]) < num_vars_view(&self.assignment)
        &&& trail == view_clause(t)
        &&& ants.len() == i
        &&& forall|k: int| 0 <= k < i ==> #[trigger] ants[k] as int == db[reasons[k]].id
        &&& inc.len() == db.len()
        &&& forall|ci: int| 0 <= ci < db.len() ==> (#[trigger] inc[ci] <==> exists|k: int| 0 <= k < i && reasons[k] == ci)
    }
}

impl Internal {
    /// The search keeps its invariant and the proof: the clause DB stays consistent with what
    /// `rec` records, which has the inputs of `rec0` and no change in whether they came late.
    pub(crate) open spec fn searched_from(&self, rec: &ProofRecorder<'_>, rec0: &ProofRecorder<'_>) -> bool {
        &&& self.cdcl_invariant()
        &&& self.watches_complete_unless_refuted()
        &&& self.proof_consistent(rec)
        &&& originals(rec.steps()) == originals(rec0.steps())
        &&& rec.late_inputs() == rec0.late_inputs()
    }

    /// At the root, clause `c` is false.
    pub(crate) open spec fn root_refuted(&self, c: int) -> bool {
        &&& cur_level_view(&self.assignment) == 0
        &&& conflict_wf(trail_view(&self.assignment), db_view(&self.clauses), c)
    }

    /// Above the root, clause `c` is false and has a literal false at the current level.
    pub(crate) open spec fn conflict_at_level(&self, c: int) -> bool {
        let t = trail_view(&self.assignment);
        &&& cur_level_view(&self.assignment) >= 1
        &&& conflict_wf(t, db_view(&self.clauses), c)
        &&& exists|j: int| 0 <= j < t.len() && #[trigger] db_view(&self.clauses)[c].lits.contains(-t[j])
            && trail_levels(&self.assignment)[j] == cur_level_view(&self.assignment)
    }
}
} // verus!

verus! {} // verus!

// The lemmas for this file are in `src/proof/internal/search.rs`.
#[allow(unused_imports)]
pub(crate) use crate::proof::internal::search::*;
