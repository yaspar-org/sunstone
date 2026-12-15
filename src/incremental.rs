// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! IPASIR-style incremental solving, with support for external (user) propagators. You can also
//! connect a terminator and a proof tracer.

use crate::Tracer;
use crate::internal::Internal;
#[allow(unused_imports)]
use crate::internal::external_propagate::*;
#[allow(unused_imports)]
use crate::internal::incremental::IncrementalState;
#[allow(unused_imports)]
use crate::internal::search::*;
#[allow(unused_imports)]
use crate::proof::equisat::*;
#[allow(unused_imports)]
use crate::proof::notifications::*;
#[allow(unused_imports)]
use crate::proof::protocol::*;
#[allow(unused_imports)]
use crate::proof::refutation::*;
#[allow(unused_imports)]
use crate::specs::proof_semantics::*;
pub use crate::specs::protocol::SolverState;
#[allow(unused_imports)]
use crate::specs::protocol::*;
#[allow(unused_imports)]
use crate::specs::satisfiability::*;
use crate::stats::Stats;
use crate::tracer::ProofRecorder;
#[allow(unused_imports)]
use ipasir_spec::notifications::*;
#[allow(unused_imports)]
use vstd::float::FloatBitsProperties;
#[allow(unused_imports)]
use vstd::prelude::*;

use crate::specs::standard_library::contract_broken;
pub use ipasir_spec::external_propagator::{
    CallbackResponse, CheckFoundModelOutcome, DecideResponse, ExternalClause, ExternalPropagator,
    PropagateResponse,
};
pub use ipasir_spec::ipasir::IpasirState as SolveResult;
use ipasir_spec::ipasir::IpasirState;

verus! {

pub struct Solver<'a, P: ExternalPropagator = NoPropagator> {
    internal: Internal,
    recorder: ProofRecorder<'a>,
    propagator: Option<P>,
    sent: Ghost<Seq<Notification>>,
    terminator: Option<&'a mut dyn Terminator>,
    state: IpasirState,
}

/// A solver with no propagator.
pub type PlainSolver<'a> = Solver<'a, NoPropagator>;


impl<'a, P: ExternalPropagator> Solver<'a, P> {
    /// Build a solver over `formula`, for a propagator of type `P` connected later. Panics on a
    /// literal that is `0` or `i32::MIN`.
    pub fn new(formula: &[Vec<i32>]) -> (s: Solver<'a, P>)
        ensures
            s.solver_invariant(),
            s.vars() == formula_vars(view(formula@)),
            s.clauses() == view(formula@),
            s.state() is Unknown,
            initial(s.control()),
            s.assumptions().len() == 0,
            !s.has_failed(),
            formula@.len() == 0 ==> forall|l: int| !s.holds(l),
            formula@.len() == 0 ==> s.proof_empty(),
            !s.is_external_propagator_connected(),
            s.observed() == ISet::<int>::empty(),
            s.notifications_sent().len() == 0,
    {
        if !crate::solver::input_is_well_formed(formula) {
            crate::specs::standard_library::die("a clause has a literal that is 0 or i32::MIN");
        }
        let mut recorder = ProofRecorder::new(None);
        let internal = Internal::new(formula, &mut recorder);
        let s = Solver {
            internal,
            recorder,
            propagator: None,
            sent: Ghost(Seq::empty()),
            terminator: None,
            state: IpasirState::Unknown,
        };
        proof { s.lemma_observed_empty(); }
        s
    }

    /// Add the clause `clause`. Panics on a literal that is `0` or `i32::MIN`.
    pub fn add_clause(&mut self, clause: &[i32])
        requires
            old(self).solver_invariant(),
        ensures
            final(self).state() is Unknown,
            transition(old(self).control(), Event::AddClause, final(self).control()),
            final(self).vars() == old(self).vars().union(clause_vars(view_clause(clause@))),
            final(self).clauses() == old(self).clauses().push(view_clause(clause@)),
            final(self).assumptions() == old(self).assumptions(),
            final(self).solver_invariant(),
            final(self).is_external_propagator_connected() == old(self).is_external_propagator_connected(),
            final(self).propagator() == old(self).propagator(),
            final(self).observed() == old(self).observed(),
            final(self).notifications_sent() == old(self).notifications_sent(),
            old(self).synced() ==> final(self).synced(),
    {
        check_lits(clause);
        let ghost s0 = self.internal;
        self.internal.backjump(0);
        proof {
            s0.lemma_backjumped_to_root(&self.internal);
        }
        let ghost s1 = self.internal;
        self.internal.add_clause(clause, &mut self.recorder);
        self.state = IpasirState::Unknown;
        proof {
            lemma_notif_trans(&s0, &s1, &self.internal);
            self.lemma_observing_kept(old(self));
            crate::internal::lemma_lit_vars_view(clause@);
        }
    }

    /// Assume `lit` in the next solve. Panics when `lit` is `0` or `i32::MIN`.
    pub fn assume(&mut self, lit: i32)
        requires
            old(self).solver_invariant(),
        ensures
            final(self).state() is Unknown,
            transition(old(self).control(), Event::Assume, final(self).control()),
            final(self).vars() == old(self).vars().insert(var_of(lit as int)),
            final(self).clauses() == old(self).clauses(),
            final(self).assumptions() == old(self).assumptions().push(lit),
            final(self).solver_invariant(),
            final(self).is_external_propagator_connected() == old(self).is_external_propagator_connected(),
            final(self).propagator() == old(self).propagator(),
            final(self).observed() == old(self).observed(),
            final(self).notifications_sent() == old(self).notifications_sent(),
            old(self).synced() ==> final(self).synced(),
    {
        panic_if_not_literal(lit);
        let ghost s0 = self.internal;
        self.internal.assume(lit);
        self.state = IpasirState::Unknown;
        proof {
            s0.lemma_root_conflict_kept(&self.internal);
            self.lemma_observing_kept(old(self));
        }
    }

    /// Solve under the current assumptions, then clear them.
    pub fn solve(&mut self) -> (r: SolveResult)
        requires
            old(self).solver_invariant(),
            old(self).synced(),
        ensures
            old(self).clauses().len() <= final(self).clauses().len(),
            final(self).clauses().subrange(0, old(self).clauses().len() as int) == old(self).clauses(),
            !old(self).is_external_propagator_connected() ==> final(self).clauses() == old(self).clauses(),
            final(self).assumptions().len() == 0,
            forall|l: i32| #[trigger] final(self).is_failed(l) ==> old(self).assumptions().contains(l),
            final(self).has_failed() ==> final(self).state() is Unsat,
            final(self).state() is Sat ==> forall|k: int| 0 <= k < old(self).assumptions().len() ==>
                final(self).holds(#[trigger] old(self).assumptions()[k] as int),
            final(self).solver_invariant(),
            final(self).state() == r,
            !old(self).is_external_propagator_connected() ==> !final(self).is_external_propagator_connected(),
            old(self).is_external_propagator_connected() ==> final(self).is_external_propagator_connected(),
            final(self).synced(),
            old(self).observed().subset_of(final(self).observed()),
            old(self).notifications_sent().is_prefix_of(final(self).notifications_sent()),
            added_grew(old(self).propagator(), final(self).propagator()),
            final(self).clauses() == old(self).clauses() + returned_since(old(self).propagator(), final(self).propagator()),
            final(self).state() is Sat && final(self).propagator() is Some
                ==> final(self).model_accepted(final(self).propagator()->Some_0),
    {
        self.solve_with_budget(None)
    }

    /// Same as `solve` but you can specify a conflict budget, after which solver returns `Unknown`
    pub fn solve_with_budget(&mut self, budget: Option<u64>) -> (r: SolveResult)
        requires
            old(self).solver_invariant(),
            old(self).synced(),
        ensures
            old(self).clauses().len() <= final(self).clauses().len(),
            final(self).clauses().subrange(0, old(self).clauses().len() as int) == old(self).clauses(),
            !old(self).is_external_propagator_connected() ==> final(self).clauses() == old(self).clauses(),
            final(self).assumptions().len() == 0,
            forall|l: i32| #[trigger] final(self).is_failed(l) ==> old(self).assumptions().contains(l),
            final(self).has_failed() ==> final(self).state() is Unsat,
            final(self).state() is Sat ==> forall|k: int| 0 <= k < old(self).assumptions().len() ==>
                final(self).holds(#[trigger] old(self).assumptions()[k] as int),
            final(self).solver_invariant(),
            final(self).state() == r,
            !old(self).is_external_propagator_connected() ==> !final(self).is_external_propagator_connected(),
            old(self).is_external_propagator_connected() ==> final(self).is_external_propagator_connected(),
            final(self).synced(),
            old(self).observed().subset_of(final(self).observed()),
            old(self).notifications_sent().is_prefix_of(final(self).notifications_sent()),
            added_grew(old(self).propagator(), final(self).propagator()),
            final(self).clauses() == old(self).clauses() + returned_since(old(self).propagator(), final(self).propagator()),
            final(self).state() is Sat && final(self).propagator() is Some
                ==> final(self).model_accepted(final(self).propagator()->Some_0),
    {
        let mut held: Option<P> = None;
        std::mem::swap(&mut self.propagator, &mut held);
        let ghost pre_solve = self.internal;
        let mut leftover_vars: Vec<usize> = Vec::new();
        let mut leftover_clauses: Vec<Vec<i32>> = Vec::new();
        let r = match held {
            Some(q) => {
                proof { old(self).lemma_synced_connect(q); }
                let mut connected = Some(Connected::<P>::new(q, Vec::new(), std::collections::VecDeque::new()));
                let ghost c0 = connected->Some_0;
                proof { pre_solve.lemma_connected_start(c0, old(self).sent@); }
                let r = self.internal.solve_incremental(budget, &mut self.recorder, &mut connected, self.terminator.as_deref_mut());
                match connected {
                    Some(c) => {
                        let ghost c1 = c;
                        proof { c1.lemma_wf(); }
                        let (q, vars, clauses) = c.into_parts();
                        self.propagator = Some(q);
                        self.sent = Ghost(q.notifications_received());
                        leftover_vars = vars;
                        leftover_clauses = clauses;
                        proof { self.lemma_connected_end(old(self), c0, c1, r, leftover_vars@, leftover_clauses@); }
                    },
                    None => vstd::pervasive::unreached(),
                }
                r
            },
            None => {
                let mut connected: Option<Connected<P>> = None;
                self.internal.solve_incremental(budget, &mut self.recorder, &mut connected, self.terminator.as_deref_mut())
            },
        };
        self.recorder.certify();
        self.state = r;
        proof {
            self.internal.lemma_solved_theorems(&old(self).internal, &self.recorder, &old(self).recorder, r);
            self.lemma_solved(old(self), r);
        }
        self.apply_leftovers(leftover_vars, leftover_clauses);
        r
    }

    /// The value of `lit` in the solver's current model. If `lit` is assigned true you get `lit`.
    /// If it is assigned false you get `-lit`. You may also get `0` if the model doesn't assign it.
    /// Panics unless the last solve returned `Sat` and the solver has not changed since.
    pub fn val(&self, lit: i32) -> (r: i32)
        requires
            self.solver_invariant(),
            self.state() is Sat,
        ensures
            lit != 0 && self.holds(lit as int) ==> r == lit,
            lit != 0 && lit != i32::MIN && self.holds(-(lit as int)) ==> r == -lit,
            !self.holds(lit as int) && !self.holds(-(lit as int)) ==> r == 0,
    {
        match self.state {
            IpasirState::Sat => {},
            _ => contract_broken("current state must be SAT in order to call val"),
        }
        self.internal.val(lit)
    }

    /// Whether `lit` is a failed assumption of the last solve. Panics unless the last solve
    /// returned `Unsat` and the solver has not changed since.
    pub fn failed(&self, lit: i32) -> (r: bool)
        requires
            self.solver_invariant(),
            self.state() is Unsat,
        ensures
            r == self.is_failed(lit),
    {
        match self.state {
            IpasirState::Unsat => {},
            _ => contract_broken("current state must be UNSAT in order to call val"),
        }
        self.internal.failed(lit)
    }

    /// Clear the current assumptions (without solving)
    pub fn reset_assumptions(&mut self)
        requires
            old(self).solver_invariant(),
        ensures
            final(self).state() is Unknown,
            transition(old(self).control(), Event::ResetAssumptions, final(self).control()),
            final(self).clauses() == old(self).clauses(),
            final(self).assumptions().len() == 0,
            final(self).solver_invariant(),
    {
        let ghost s0 = self.internal;
        self.internal.reset_assumptions();
        self.state = IpasirState::Unknown;
        proof {
            s0.lemma_notif_frame(&self.internal);
            self.lemma_observing_kept(old(self));
        }
    }
}

} // verus!

verus! {

impl<'a, P: ExternalPropagator> Solver<'a, P> {
    /// Connect a `propagator`, which the solver then owns. The solver may backjump to the root.
    pub fn connect_external_propagator(&mut self, propagator: P)
        requires
            old(self).solver_invariant(),
            propagator.notifications_received().len() == 0,
            propagator.observed_variables() == ISet::<int>::empty(),
        ensures
            final(self).state() is Unknown,
            final(self).vars() == old(self).vars(),
            final(self).clauses() == old(self).clauses(),
            final(self).assumptions() == old(self).assumptions(),
            final(self).observed() == ISet::<int>::empty(),
            final(self).notifications_sent() == Seq::<Notification>::empty(),
            final(self).synced(),
            old(self).control().external_propagator_connected ==> steps(old(self).control(),
                seq![Event::Disconnect, Event::Connect], final(self).control()),
            !old(self).control().external_propagator_connected ==>
                transition(old(self).control(), Event::Connect, final(self).control()),
            final(self).solver_invariant(),
            final(self).propagator() == Some(propagator),
    {
        let ghost c0 = self.control();
        self.disconnect_external_propagator();
        let ghost s_mid = *self;
        let ghost s0 = self.internal;
        self.internal.connect_propagator();
        proof {
            s0.lemma_root_conflict_kept(&self.internal);
            assert(propagator.notifications_received() =~= Seq::<Notification>::empty());
            assert(self.internal.observed_set() =~= s_mid.observed());
        }
        self.propagator = Some(propagator);
        self.sent = Ghost(Seq::empty());
        self.state = IpasirState::Unknown;
        proof { self.lemma_observed_same_as(&s_mid); }
        proof {
            let mid = ProtocolState { external_propagator_connected: false, ..c0 };
            if c0.external_propagator_connected {
                assert(transition(c0, Event::Disconnect, mid));
                assert(transition(mid, Event::Connect, self.control()));
                lemma_steps_none(c0);
                lemma_steps_push(c0, Seq::empty(), c0, Event::Disconnect, mid);
                assert(Seq::<Event>::empty().push(Event::Disconnect) =~= seq![Event::Disconnect]);
                lemma_steps_push(c0, seq![Event::Disconnect], mid, Event::Connect, self.control());
                assert(seq![Event::Disconnect].push(Event::Connect)
                    =~= seq![Event::Disconnect, Event::Connect]);
            }
        }
    }

    /// Disconnect the propagator and give it back. This clears the list of observed variables.
    pub fn disconnect_external_propagator(&mut self) -> (r: Option<P>)
        requires
            old(self).solver_invariant(),
        ensures
            r == old(self).propagator(),
            final(self).state() == old(self).state(),
            final(self).vars() == old(self).vars(),
            final(self).clauses() == old(self).clauses(),
            final(self).assumptions() == old(self).assumptions(),
            final(self).observed() == ISet::<int>::empty(),
            final(self).notifications_sent() == Seq::<Notification>::empty(),
            final(self).propagator() is None,
            old(self).control().external_propagator_connected ==> transition(old(self).control(), Event::Disconnect, final(self).control()),
            !old(self).control().external_propagator_connected ==> final(self).control() == old(self).control(),
            final(self).solver_invariant(),
    {
        let ghost s0 = *self;
        let mut r = None;
        std::mem::swap(&mut self.propagator, &mut r);
        self.internal.clear_observed();
        self.sent = Ghost(Seq::empty());
        proof {
            self.lemma_state_kept(&s0);
            self.lemma_observed_empty();
        }
        r
    }

    /// Make `var` an observed variable. This may cause backtracking in the solver. Panics when no
    /// propagator is connected, or if `var` is not in `1..=i32::MAX`.
    pub fn add_observed_var(&mut self, var: i32)
        requires
            old(self).solver_invariant(),
            old(self).control().external_propagator_connected,
            is_var(var),
        ensures
            final(self).state() is Unknown,
            transition(old(self).control(), Event::AddObserved, final(self).control()),
            final(self).vars() == old(self).vars().insert(var as int),
            final(self).clauses() == old(self).clauses(),
            final(self).assumptions() == old(self).assumptions(),
            final(self).observed() == old(self).observed().insert(var as int),
            final(self).solver_invariant(),
            final(self).notifications_sent() == old(self).notifications_sent(),
            old(self).synced() ==> final(self).synced(),
            final(self).propagator() matches Some(q) && {
                let q0 = old(self).propagator()->Some_0;
                &&& q.notifications_received() == q0.notifications_received()
                &&& q.observed_variables() == q0.observed_variables().insert(var as int)
                &&& q.external_clauses_added() == q0.external_clauses_added()
                &&& q.accepted_model() == q0.accepted_model()
            },
    {
        panic_if_not_variable(var);
        match &mut self.propagator {
            Some(q) => q.add_observed_var(var),
            None => contract_broken("connect a propagator before observing variables"),
        }
        let ghost s0 = self.internal;
        self.internal.add_observed_var(var as usize);
        self.state = IpasirState::Unknown;
        proof {
            s0.lemma_root_conflict_kept(&self.internal);
            self.lemma_observed_added(old(self), var as int);
        }
    }

}

} // verus!

verus! {
/// Only used internally for creating an incremental solver that doesn't have a user propagator.
pub struct NoPropagator(());

impl ExternalPropagator for NoPropagator {
    open spec fn notifications_received(&self) -> Seq<Notification> {
        Seq::empty()
    }

    open spec fn observed_variables(&self) -> ISet<int> {
        ISet::empty()
    }

    open spec fn external_clauses_added(&self) -> Seq<(Clause, bool)> {
        Seq::empty()
    }

    open spec fn accepted_model(&self) -> Option<Seq<i32>> {
        None
    }

    fn add_observed_var(&mut self, _var: i32) {
        never()
    }

    fn notify_assignment(&mut self, _lits: &[i32]) -> (r: CallbackResponse) {
        never()
    }

    fn notify_new_decision_level(&mut self) -> (r: CallbackResponse) {
        never()
    }

    fn notify_backtrack(&mut self, _new_level: usize) -> (r: CallbackResponse) {
        never()
    }

    fn cb_check_found_model(&mut self, _model: &[i32]) -> (r: CheckFoundModelOutcome) {
        never()
    }

    fn cb_decide(&mut self) -> (r: DecideResponse) {
        never()
    }

    fn cb_propagate(&mut self) -> (r: PropagateResponse) {
        never()
    }
}

/// `NoPropagator` has no values, so no method of it runs.
fn never<T>() -> (r: T)
    ensures
        false,
{
    crate::specs::standard_library::die("a NoPropagator has no values");
    vstd::pervasive::unreached()
}

} // verus!

/// A CaDiCaL-style terminator. The solver checks the value of `terminated` (somewhat) regularly and
/// will stop solving if it sees "true" returned.
pub trait Terminator {
    fn terminated(&mut self) -> bool;
}

verus! {

impl<'a, P: ExternalPropagator> Solver<'a, P> {
    /// Report proof events to `tracer`. Panics when something is already recorded in the proof.
    pub fn connect_proof_tracer(&mut self, tracer: &'a mut dyn Tracer)
        requires
            old(self).solver_invariant(),
            initial(old(self).control()),
            old(self).proof_empty(),
            tracer.received().len() == 0,
        ensures
            transition(old(self).control(), Event::ConnectTracer, final(self).control()),
            final(self).clauses() == old(self).clauses(),
            final(self).assumptions() == old(self).assumptions(),
            final(self).proof_empty(),
            final(self).solver_invariant(),
    {
        if !self.recorder.nothing_recorded() {
            contract_broken("connect the proof tracer before adding clauses or solving");
        }
        let ghost s0 = *self;
        self.recorder.connect(tracer);
        proof { self.lemma_state_kept(&s0); }
    }

    pub fn disconnect_proof_tracer(&mut self)
        requires
            old(self).solver_invariant(),
        ensures
            final(self).solver_invariant(),
            final(self).clauses() == old(self).clauses(),
            final(self).assumptions() == old(self).assumptions(),
            final(self).state() == old(self).state(),
    {
        let ghost s0 = *self;
        self.recorder.disconnect();
        proof { self.lemma_state_kept(&s0); }
    }

    pub fn connect_terminator(&mut self, terminator: &'a mut dyn Terminator)
        requires
            old(self).solver_invariant(),
        ensures
            final(self).solver_invariant(),
            final(self).proof_empty() == old(self).proof_empty(),
            final(self).clauses() == old(self).clauses(),
            final(self).assumptions() == old(self).assumptions(),
            final(self).control() == old(self).control(),
    {
        let ghost s0 = *self;
        self.terminator = Some(terminator);
        proof { self.lemma_state_kept(&s0); }
    }

    pub fn disconnect_terminator(&mut self)
        requires
            old(self).solver_invariant(),
        ensures
            final(self).solver_invariant(),
            final(self).clauses() == old(self).clauses(),
            final(self).assumptions() == old(self).assumptions(),
            final(self).state() == old(self).state(),
    {
        let ghost s0 = *self;
        self.terminator = None;
        proof { self.lemma_state_kept(&s0); }
    }

    /// Whether `lit` is a literal assigned by a decision.
    pub fn is_decision(&self, lit: i32) -> (r: bool)
        requires
            self.solver_invariant(),
        ensures
            transition(self.control(), Event::IsDecision, self.control()),
            r <==> lit != 0 && lit != i32::MIN && self.assigned_by_decision(abs_lit(lit as int)),
    {
        self.internal.is_decision(lit)
    }

    /// Counters and runtimes accumulated over every solve on this solver.
    pub fn stats(&self) -> &Stats {
        &self.internal.stats
    }
}

/// Check that no literal of `clause` is `0` or `i32::MIN`; panic otherwise.
pub(crate) fn check_lits(clause: &[i32])
    ensures
        crate::internal::add_clause::lits_wf(clause@),
{
    for &l in it: clause
        invariant
            forall|j: int| 0 <= j < it.index() ==> #[trigger] clause@[j] != 0 && clause@[j] != i32::MIN,
    {
        proof {
            assert(l == clause@[it.index()]);
        }
        panic_if_not_literal(l);
    }
}

/// Panics unless `l` is a literal: neither `0` nor `i32::MIN`.
fn panic_if_not_literal(l: i32)
    ensures
        is_lit(l),
{
    if l == 0 || l == i32::MIN {
        not_a_literal(l);
    }
}

/// Panics unless `v` is a variable: one of `1..=i32::MAX`.
pub(crate) fn panic_if_not_variable(v: i32)
    ensures
        is_var(v),
{
    if v <= 0 {
        not_a_variable(v);
    }
}

#[verifier::external_body]
fn not_a_literal(l: i32)
    ensures
        false,
{
    panic!("{l} is not a literal")
}

#[verifier::external_body]
fn not_a_variable(v: i32)
    ensures
        false,
{
    panic!("{v} is not a variable: not one of 1..=i32::MAX")
}

} // verus!

verus! {

impl<'a, P: ExternalPropagator> Solver<'a, P> {
    /// The solver invariant: the internal invariant and the state invariant. The internal invariant
    /// includes the notification invariant: what the connected propagator was notified of agrees
    /// with the assignment.
    pub open spec fn solver_invariant(&self) -> bool {
        &&& self.internal_invariant()
        &&& self.state_invariant()
    }

    pub closed spec fn internal_invariant(&self) -> bool {
        &&& self.internal.cdcl_invariant()
        &&& self.internal.watches_complete_unless_refuted()
        &&& self.internal.proof_consistent(&self.recorder)
        &&& self.internal.root_conflict matches Some(c) ==> self.internal.root_refuted(c as int)
        &&& assumptions_ok(self.internal.incremental.assumptions@, self.internal.num_vars as int)
        &&& self.propagator is Some ==> self.internal.notif_inv(self.sent@)
        &&& self.internal.observed_used()
    }

    /// The solver's control state in the IPASIR-UP protocol (`crate::protocol`). Between calls, no
    /// callback runs.
    pub closed spec fn control(&self) -> ProtocolState {
        ProtocolState {
            solver_state: SolverState::Idle(self.state()),
            external_propagator_connected: self.propagator is Some,
            callback_in_progress: None,
        }
    }

    /// The IPASIR state.
    pub closed spec fn state(&self) -> IpasirState {
        self.state
    }

    /// The state invariant:
    /// 1. if the state is `Unknown`, nothing;
    /// 2. if the state is `Sat`, every clause has a literal that holds;
    /// 3. if the state is `Unsat`, every assignment that satisfies the clauses makes some failed
    ///    assumption false. With no failed assumption, the clauses have no model.
    ///
    /// Between calls the state is never `Solving`: that state exists only inside a solve.
    pub open spec fn state_invariant(&self) -> bool {
        match self.state() {
            IpasirState::Unknown => true,
            IpasirState::Sat => forall|k: int| 0 <= k < self.clauses().len() ==> self.some_holds(#[trigger] self.clauses()[k]),
            IpasirState::Unsat => forall|a: Assignment| #[trigger] formula_satisfied(a, self.clauses()) ==>
                exists|l: i32| #[trigger] self.is_failed(l) && !lit_satisfied(a, l as int),
        }
    }

    /// The variables: those of the clauses and the assumptions given so far.
    pub closed spec fn vars(&self) -> ISet<int> {
        self.internal.used_set()
    }

    /// The variables the solver observes.
    pub closed spec fn observed(&self) -> ISet<int> {
        self.internal.observed_set()
    }

    /// Every notification sent to the connected propagator
    pub closed spec fn notifications_sent(&self) -> Seq<Notification> {
        self.sent@
    }

    /// The connected propagator, if any, received the notifications sent and observes the observed
    /// variables.
    pub open spec fn synced(&self) -> bool {
        match self.propagator() {
            Some(q) => {
                &&& q.notifications_received() == self.notifications_sent()
                &&& q.observed_variables() == self.observed()
            },
            None => true,
        }
    }

    /// The connected propagator, if any.
    pub closed spec fn propagator(&self) -> Option<P> {
        self.propagator
    }

    /// The propagator `q` accepted a model of literals that all hold, that is the assignment it was
    /// told of, and that assigns every observed variable.
    pub open spec fn model_accepted(&self, q: P) -> bool {
        &&& q.accepted_model() matches Some(m) && {
            &&& forall|k: int| 0 <= k < m.len() ==> #[trigger] m[k] != 0 && m[k] != i32::MIN && self.holds(m[k] as int)
            &&& forall|v: int| #[trigger] self.observed().contains(v)
                ==> exists|k: int| 0 <= k < m.len() && var_of(m[k] as int) == v
            &&& model_is_view(q.notifications_received(), m)
        }
    }

    /// The connected propagator, if any.
    pub fn connected_propagator(&self) -> (r: Option<&P>)
        ensures
            r matches Some(q) ==> self.propagator() == Some(*q),
            r is None ==> self.propagator() is None,
    {
        match &self.propagator {
            Some(q) => Some(q),
            None => None,
        }
    }

    /// The connected propagator, to change between solves. The solver's own state is unchanged; the
    /// next solve needs the propagator `synced` again.
    pub fn connected_propagator_mut(&mut self) -> (r: &mut P)
        requires
            old(self).solver_invariant(),
            old(self).propagator() is Some,
        ensures
            final(self).solver_invariant(),
            old(self).propagator() == Some(*r),
            final(self).propagator() == Some(*final(r)),
            final(self).state() == old(self).state(),
            final(self).vars() == old(self).vars(),
            final(self).clauses() == old(self).clauses(),
            final(self).assumptions() == old(self).assumptions(),
            final(self).model() == old(self).model(),
            forall|l: int| #[trigger] final(self).holds(l) == old(self).holds(l),
            forall|l: i32| final(self).is_failed(l) == old(self).is_failed(l),
            final(self).observed() == old(self).observed(),
            final(self).notifications_sent() == old(self).notifications_sent(),
            final(self).control() == old(self).control(),
    {
        proof { self.lemma_state_frame(); }
        match &mut self.propagator {
            Some(q) => q,
            None => vstd::pervasive::unreached(),
        }
    }

    /// The state invariant holds of every solver with the same internal state, proof and state.
    proof fn lemma_state_frame(&self)
        ensures
            forall|s1: Self| s1.internal == self.internal && s1.recorder == self.recorder && s1.state == self.state
                ==> (#[trigger] s1.state_invariant() == self.state_invariant()),
    {
        assert forall|s1: Self| s1.internal == self.internal && s1.recorder == self.recorder && s1.state == self.state
            implies (#[trigger] s1.state_invariant() == self.state_invariant()) by {
            assert(s1.clauses() == self.clauses());
            assert forall|c: Clause| #[trigger] s1.some_holds(c) == self.some_holds(c) by {
                assert forall|l: int| s1.holds(l) == self.holds(l) by {}
            }
            assert forall|l: i32| s1.is_failed(l) == self.is_failed(l) by {}
        }
    }
}

/// The clauses of a propagator's `external_clauses_added`, without their forgettable flags.
pub open spec fn returned_clauses(s: Seq<(Clause, bool)>) -> Seq<Clause> {
    s.map_values(|c: (Clause, bool)| c.0)
}

/// The clauses the propagator returned from `p0` to `p1`, or none without a propagator.
pub open spec fn returned_since<P: ExternalPropagator>(p0: Option<P>, p1: Option<P>) -> Seq<Clause> {
    match (p0, p1) {
        (Some(a), Some(b)) => returned_clauses(b.external_clauses_added()).skip(returned_clauses(a.external_clauses_added()).len() as int),
        _ => Seq::empty(),
    }
}

/// The clauses the propagator returned, with their forgettable flags, only grew from `p0` to `p1`.
pub open spec fn added_grew<P: ExternalPropagator>(p0: Option<P>, p1: Option<P>) -> bool {
    match (p0, p1) {
        (Some(a), Some(b)) => a.external_clauses_added().is_prefix_of(b.external_clauses_added()),
        _ => true,
    }
}

impl<'a, P: ExternalPropagator> Solver<'a, P> {

    pub closed spec fn is_external_propagator_connected(&self) -> bool {
        self.propagator is Some
    }

    /// A propagator is connected exactly when the solver holds one.
    pub proof fn lemma_connected(&self)
        ensures
            self.is_external_propagator_connected() == (self.propagator() is Some),
            self.control().external_propagator_connected == (self.propagator() is Some),
    {
    }

    /// Nothing is recorded in the proof yet, so a tracer may be connected.
    pub closed spec fn proof_empty(&self) -> bool {
        self.recorder.steps() == Seq::<crate::proof_log::ProofStep>::empty()
    }

    /// All clauses: the inputs of `new` and `add_clause`.
    pub closed spec fn clauses(&self) -> Formula {
        originals(self.recorder.steps())
    }

    /// The assumptions for the next solve.
    pub closed spec fn assumptions(&self) -> Seq<i32> {
        self.internal.incremental.assumptions@
    }

    /// The solver's current assignment: variable `v` is true when the literal `v` is.
    pub closed spec fn model(&self) -> Assignment {
        |v: int| self.internal.holds(v)
    }

    /// Literal `lit` is true in the solver's current assignment.
    pub closed spec fn holds(&self, lit: int) -> bool {
        self.internal.holds(lit)
    }

    /// Lemma: if `lit` is assigned true then (1) it is not zero and (2) `-lit` is not also true
    pub proof fn assignment_consistency_lemma(&self, lit: int)
        requires
            self.solver_invariant(),
        ensures
            self.holds(lit) ==> lit != 0 && !self.holds(-lit),
    {
        let a = &self.internal.assignment;
        crate::internal::assignment::lemma_asg_facts(a);
        let t = crate::internal::assignment::trail_view(a);
        if t.contains(lit) {
            let i = choose|i: int| 0 <= i < t.len() && t[i] == lit;
            assert(t[i] != 0);
            if t.contains(-lit) {
                let j = choose|j: int| 0 <= j < t.len() && t[j] == -lit;
                assert(abs_lit(t[i]) == abs_lit(t[j]));
            }
        }
    }

    /// Some literal of `c` holds in the current assignment.
    pub open spec fn some_holds(&self, c: Clause) -> bool {
        exists|l: int| c.contains(l) && self.holds(l)
    }

    /// `lit` is in the failed-assumption core of the last solve.
    pub closed spec fn is_failed(&self, lit: i32) -> bool {
        self.internal.incremental.failed_core@.contains(lit)
    }

    /// The last solve found failed assumptions.
    pub closed spec fn has_failed(&self) -> bool {
        self.internal.incremental.failed_core@.len() > 0
    }

    pub closed spec fn assigned_by_decision(&self, v: int) -> bool {
        &&& crate::internal::assignment::on_trail(&self.internal.assignment, v)
        &&& crate::internal::assignment::level_view(&self.internal.assignment, v) > 0
        &&& crate::internal::assignment::reason_view(&self.internal.assignment, v) is Decision
    }

    /// The state keeps its meaning when only the tracer, the propagator or the terminator change.
    proof fn lemma_state_kept(&self, old: &Solver<'a, P>)
        requires
            old.state_invariant(),
            crate::internal::assignment::trail_view(&self.internal.assignment)
                == crate::internal::assignment::trail_view(&old.internal.assignment),
            self.internal.incremental.failed_core == old.internal.incremental.failed_core,
            self.clauses() == old.clauses(),
            self.state() == old.state(),
        ensures
            self.state_invariant(),
    {
        assert forall|l: int| self.holds(l) == old.holds(l) by {}
        assert forall|l: i32| self.is_failed(l) == old.is_failed(l) by {}
        if self.state() is Sat {
            assert forall|k: int| 0 <= k < self.clauses().len() implies self.some_holds(#[trigger] self.clauses()[k]) by {
                assert(old.some_holds(old.clauses()[k]));
            }
        }
        if self.state() is Unsat {
            assert forall|a: Assignment| #[trigger] formula_satisfied(a, self.clauses()) implies
                exists|l: i32| #[trigger] self.is_failed(l) && !lit_satisfied(a, l as int) by {
                assert(formula_satisfied(a, old.clauses()));
                let l = choose|l: i32| #[trigger] old.is_failed(l) && !lit_satisfied(a, l as int);
                assert(self.is_failed(l));
            }
        }
    }

    /// Observe the variables `vars` and add the clauses `clauses` that the propagator returned in
    /// a solve but the solve stopped before using. The state stays that of the solve.
    fn apply_leftovers(&mut self, vars: Vec<usize>, clauses: Vec<Vec<i32>>)
        requires
            old(self).solver_invariant(),
            all_vars(vars@),
            all_wf(clauses@),
            old(self).propagator() is None ==> vars@.len() == 0 && clauses@.len() == 0,
            old(self).propagator() matches Some(q) ==> {
                &&& q.notifications_received() == old(self).notifications_sent()
                &&& q.observed_variables()
                    == old(self).observed().union(ISet::new(|v: int| var_view(vars@).contains(v)))
            },
            old(self).state() is Sat ==> vars@.len() == 0 && clauses@.len() == 0,
        ensures
            final(self).solver_invariant(),
            final(self).synced(),
            final(self).state() == old(self).state(),
            final(self).clauses() == old(self).clauses() + view(clauses@),
            final(self).assumptions() == old(self).assumptions(),
            final(self).internal.incremental.failed_core == old(self).internal.incremental.failed_core,
            final(self).propagator() == old(self).propagator(),
            final(self).notifications_sent() == old(self).notifications_sent(),
            final(self).control() == old(self).control(),
            old(self).observed().subset_of(final(self).observed()),
            vars@.len() == 0 && clauses@.len() == 0 ==> *final(self) == *old(self),
    {
        if vars.is_empty() && clauses.is_empty() {
            proof {
                assert(var_view(vars@) =~= Seq::<int>::empty());
                assert(old(self).observed().union(ISet::new(|v: int| var_view(vars@).contains(v)))
                    =~= old(self).observed());
                assert(view(clauses@) =~= Seq::<Clause>::empty());
                assert(old(self).clauses() + Seq::<Clause>::empty() =~= old(self).clauses());
            }
            return;
        }
        let ghost s0 = *self;
        for &var in it: &vars
            invariant
                self.internal_invariant(),
                self.propagator == s0.propagator,
                self.sent == s0.sent,
                self.state == s0.state,
                self.clauses() == s0.clauses(),
                self.assumptions() == s0.assumptions(),
                self.internal.incremental.failed_core == s0.internal.incremental.failed_core,
                all_vars(vars@),
                self.observed()
                    == s0.observed().union(ISet::new(|v: int| var_view(vars@.take(it.index() as int)).contains(v))),
        {
            proof { assert(var == vars@[it.index() as int]); }
            let ghost pre = *self;
            self.observe_returned_var(var);
            proof {
                let i = it.index() as int;
                assert(vars@.take(i + 1) =~= vars@.take(i).push(var));
                assert(var_view(vars@.take(i + 1)) =~= var_view(vars@.take(i)).push(var as int));
                let u = s0.observed().union(ISet::new(|v: int| var_view(vars@.take(i + 1)).contains(v)));
                assert forall|v: int| #[trigger] self.observed().contains(v) == u.contains(v) by {
                    if v == var as int { assert(var_view(vars@.take(i + 1))[i] == v); }
                    let t0 = var_view(vars@.take(i));
                    let t1 = var_view(vars@.take(i + 1));
                    if t1.contains(v) && v != var as int {
                        let j = choose|j: int| 0 <= j < t1.len() && #[trigger] t1[j] == v;
                        assert(t0[j] == v);
                    }
                    if t0.contains(v) {
                        let j = choose|j: int| 0 <= j < t0.len() && #[trigger] t0[j] == v;
                        assert(t1[j] == v);
                    }
                }
                assert(self.observed() =~= u);
            }
        }
        proof { assert(vars@.take(vars@.len() as int) =~= vars@); }
        let ghost s1 = *self;
        for clause in it: &clauses
            invariant
                self.internal_invariant(),
                self.propagator == s0.propagator,
                self.sent == s0.sent,
                self.state == s0.state,
                self.clauses() == s0.clauses() + view(clauses@.take(it.index() as int)),
                self.assumptions() == s0.assumptions(),
                self.internal.incremental.failed_core == s0.internal.incremental.failed_core,
                all_wf(clauses@),
                self.observed() == s1.observed(),
        {
            proof { assert(*clause == clauses@[it.index() as int]); }
            self.add_returned_clause(clause.as_slice());
            proof {
                let i = it.index() as int;
                assert(clauses@.take(i + 1) =~= clauses@.take(i).push(*clause));
                assert(view(clauses@.take(i + 1)) =~= view(clauses@.take(i)).push(view_clause(clause@)));
            }
        }
        proof {
            assert(clauses@.take(clauses@.len() as int) =~= clauses@);
            if s0.state() is Unsat {
                assert forall|a: Assignment| #[trigger] formula_satisfied(a, self.clauses()) implies
                    exists|l: i32| #[trigger] self.is_failed(l) && !lit_satisfied(a, l as int) by {
                    assert forall|k: int| 0 <= k < s0.clauses().len() implies clause_satisfied(a, #[trigger] s0.clauses()[k]) by {
                        assert(self.clauses()[k] == s0.clauses()[k]);
                    }
                    assert(formula_satisfied(a, s0.clauses()));
                    let l = choose|l: i32| #[trigger] s0.is_failed(l) && !lit_satisfied(a, l as int);
                    assert(self.is_failed(l));
                }
            }
        }
    }

    /// Observe `var`, which the propagator already observes.
    fn observe_returned_var(&mut self, var: usize)
        requires
            old(self).internal_invariant(),
            1 <= var <= 0x7fff_ffff,
        ensures
            final(self).internal_invariant(),
            final(self).propagator == old(self).propagator,
            final(self).sent == old(self).sent,
            final(self).state == old(self).state,
            final(self).clauses() == old(self).clauses(),
            final(self).assumptions() == old(self).assumptions(),
            final(self).internal.incremental.failed_core == old(self).internal.incremental.failed_core,
            final(self).observed() == old(self).observed().insert(var as int),
    {
        let ghost s0 = self.internal;
        self.internal.add_observed_var(var);
        proof {
            s0.lemma_root_conflict_kept(&self.internal);
            assert(self.observed() =~= old(self).observed().insert(var as int));
        }
    }

    /// Add the clause `clause`, which the propagator returned.
    fn add_returned_clause(&mut self, clause: &[i32])
        requires
            old(self).internal_invariant(),
            crate::internal::add_clause::lits_wf(clause@),
        ensures
            final(self).internal_invariant(),
            final(self).propagator == old(self).propagator,
            final(self).sent == old(self).sent,
            final(self).state == old(self).state,
            final(self).clauses() == old(self).clauses().push(view_clause(clause@)),
            final(self).assumptions() == old(self).assumptions(),
            final(self).internal.incremental.failed_core == old(self).internal.incremental.failed_core,
            final(self).observed() == old(self).observed(),
    {
        let ghost s0 = self.internal;
        self.internal.backjump(0);
        proof { s0.lemma_backjumped_to_root(&self.internal); }
        let ghost s1 = self.internal;
        self.internal.add_clause(clause, &mut self.recorder);
        proof {
            lemma_notif_trans(&s0, &s1, &self.internal);
            self.lemma_observing_kept(old(self));
        }
    }

    /// With nothing observed internally, nothing is observed.
    proof fn lemma_observed_empty(&self)
        requires
            self.internal.observed_set() == ISet::<int>::empty(),
        ensures
            self.observed() == ISet::<int>::empty(),
    {
    }

    /// The same internal observed variables give the same observed variables.
    proof fn lemma_observed_same_as(&self, old: &Solver<'a, P>)
        requires
            self.internal.observed_set() == old.internal.observed_set(),
        ensures
            self.observed() == old.observed(),
    {
    }

    /// A step that kept what the propagator was told (`notif_kept`), the propagator and the
    /// notifications sent (`self`, from `old`) keeps their invariant and `synced`.
    proof fn lemma_observing_kept(&self, old: &Solver<'a, P>)
        requires
            self.internal.notif_kept(&old.internal),
            self.propagator == old.propagator,
            self.sent == old.sent,
            old.propagator is Some ==> old.internal.notif_inv(old.sent@),
        ensures
            self.propagator is Some ==> self.internal.notif_inv(self.sent@),
            self.observed() == old.observed(),
            old.synced() ==> self.synced(),
    {
        assert(self.internal.observed_set() =~= old.internal.observed_set());
    }

    /// Observing `var` in both the solver and its propagator (`self`, from `old`) keeps their
    /// invariant and `synced`.
    proof fn lemma_observed_added(&self, old: &Solver<'a, P>, var: int)
        requires
            self.internal.notif_grown(&old.internal),
            self.internal.observed_set() == old.internal.observed_set().insert(var),
            self.sent == old.sent,
            self.propagator is Some,
            old.propagator is Some,
            old.internal.notif_inv(old.sent@),
            self.propagator->Some_0.observed_variables() == old.propagator->Some_0.observed_variables().insert(var),
            self.propagator->Some_0.notifications_received() == old.propagator->Some_0.notifications_received(),
        ensures
            self.internal.notif_inv(self.sent@),
            self.observed() == old.observed().insert(var),
            old.synced() ==> self.synced(),
    {
        assert(self.observed() =~= old.observed().insert(var));
    }

    /// A `synced` propagator `q` can start a solve.
    proof fn lemma_synced_connect(&self, q: P)
        requires
            self.internal_invariant(),
            self.synced(),
            self.propagator == Some(q),
        ensures
            all_vars(Seq::<usize>::empty()),
            all_wf(Seq::<Vec<i32>>::empty()),
            forall|v: int| #[trigger] var_view(Seq::<usize>::empty()).contains(v) ==> q.observed_variables().contains(v),
            q.notifications_received() == self.sent@,
            self.internal.notif_inv(self.sent@),
            forall|v: int| #[trigger] q.observed_variables().contains(v)
                ==> self.internal.observed_set().contains(v) || var_view(Seq::<usize>::empty()).contains(v),
            forall|v: int| #[trigger] self.internal.observed_set().contains(v) ==> q.observed_variables().contains(v),
            view(Seq::<Vec<i32>>::empty()) == Seq::<Clause>::empty(),
    {
        assert(var_view(Seq::<usize>::empty()) =~= Seq::<int>::empty());
        assert(view(Seq::<Vec<i32>>::empty()) =~= Seq::<Clause>::empty());
    }

    /// After a solve with the propagator `c` (`self`, from `old`), with the variables `vars` and
    /// the clauses `clauses` left over: the propagator observes the observed variables and
    /// `vars`, the clauses and `clauses` are those the propagator returned, and the
    /// notifications sent and the observed variables only grew.
    proof fn lemma_connected_end(
        &self,
        old: &Solver<'a, P>,
        c0: Connected<P>,
        c: Connected<P>,
        r: SolveResult,
        vars: Seq<usize>,
        clauses: Seq<Vec<i32>>,
    )
        requires
            c0.added_to_solver() == Seq::<Clause>::empty(),
            inputs_added(&self.recorder, &old.recorder, c.progress(), c0.progress()),
            c.wf(),
            self.internal.prop_ok(Some(c)),
            self.propagator == Some(c.prop()),
            var_view(vars) == c.queued(),
            view(clauses) == c.pending_clauses(),
            self.sent@ == c.notifications_received(),
            old.propagator is Some,
            c.returned_at_start() == returned_clauses(old.propagator->Some_0.external_clauses_added()),
            c.returned_with_flags_at_start() == old.propagator->Some_0.external_clauses_added(),
            c.pending_at_start() == Seq::<Clause>::empty(),
            c.notified_at_start() == old.sent@,
            c.observed_at_start() == old.propagator->Some_0.observed_variables(),
            old.synced(),
            r is Sat ==> self.internal.model_accepted(c),
        ensures
            self.internal.notif_inv(self.sent@),
            self.propagator->Some_0.notifications_received() == self.sent@,
            self.propagator->Some_0.observed_variables()
                == self.observed().union(ISet::new(|v: int| var_view(vars).contains(v))),
            old.observed().subset_of(self.propagator->Some_0.observed_variables()),
            old.notifications_sent().is_prefix_of(self.notifications_sent()),
            added_grew(old.propagator(), self.propagator()),
            self.clauses() + view(clauses) == old.clauses() + returned_since(old.propagator(), self.propagator()),
            r is Sat ==> vars.len() == 0 && clauses.len() == 0 && self.model_accepted(c.prop()),
    {
        c.lemma_wf();
        let q = c.prop();
        assert(c.added_to_solver().subrange(0, 0) =~= Seq::<Clause>::empty());
        assert(c.added_to_solver().subrange(0, c.added_to_solver().len() as int) =~= c.added_to_solver());
        assert(originals(self.recorder.steps()) == originals(old.recorder.steps()) + c.added_to_solver());
        assert(q.observed_variables() =~= self.observed().union(ISet::new(|v: int| var_view(vars).contains(v))));
        let rs = returned_since(old.propagator(), self.propagator());
        assert(rs == returned_clauses(q.external_clauses_added()).skip(c.returned_at_start().len() as int));
        assert(self.clauses() + view(clauses) =~= old.clauses() + (c.added_to_solver() + c.pending_clauses()));
        assert(Seq::<Clause>::empty() + rs =~= rs);
        if r is Sat {
            assert(vars.len() == var_view(vars).len());
            assert(clauses.len() == view(clauses).len());
        }
    }

    /// The search's promises after a solve give the ensures of `solve_with_budget`.
    proof fn lemma_solved(&self, old: &Solver<'a, P>, r: SolveResult)
        requires
            self.internal.solved_from(&old.internal, &self.recorder, &old.recorder, r),
            self.propagator is Some ==> self.internal.notif_inv(self.sent@),
            !old.is_external_propagator_connected() ==> !self.is_external_propagator_connected()
                && crate::tracer::inputs_kept_from(&self.recorder, &old.recorder),
            r is Unsat && self.internal.incremental.failed_core@.len() == 0 ==> !is_satisfiable(self.clauses()),
            self.internal.incremental.failed_core@.len() > 0 ==> core_refuted(self.clauses(), self.internal.incremental.failed_core@),
            r is Sat ==> formula_satisfied(|v: int| self.internal.holds(v), self.clauses()),
            r is Sat ==> forall|k: int| 0 <= k < self.clauses().len() ==> self.internal.holds_some(#[trigger] self.clauses()[k]),
            self.state() == r,
            self.internal.observed_used(),
        ensures
            old.clauses().len() <= self.clauses().len(),
            self.clauses().subrange(0, old.clauses().len() as int) == old.clauses(),
            !old.is_external_propagator_connected() ==> self.clauses() == old.clauses(),
            self.assumptions().len() == 0,
            forall|l: i32| #[trigger] self.is_failed(l) ==> old.assumptions().contains(l),
            self.has_failed() ==> self.state() is Unsat,
            self.state() is Sat ==> forall|k: int| 0 <= k < old.assumptions().len() ==>
                self.holds(#[trigger] old.assumptions()[k] as int),
            self.solver_invariant(),
            self.state() == r,
    {
        let core = self.internal.incremental.failed_core@;
        let f = self.clauses();
        assert(self.internal_invariant());
        assert(crate::internal::external_propagate::inputs_grown_from(&self.recorder, &old.recorder));
        if core.len() > 0 {
            assert(core_justified(old.assumptions(), core, self.recorder.steps()));
        }
        assert forall|l: i32| #[trigger] self.is_failed(l) implies old.assumptions().contains(l) by {
            let k = choose|k: int| 0 <= k < core.len() && core[k] == l;
        }
        if r is Unsat {
            assert forall|a: Assignment| #[trigger] formula_satisfied(a, f) implies
                exists|l: i32| #[trigger] self.is_failed(l) && !lit_satisfied(a, l as int) by {
                if core.len() == 0 {
                    assert(is_satisfiable(f));
                } else {
                    let k = choose|k: int| 0 <= k < core.len() && !lit_satisfied(a, #[trigger] core[k] as int);
                    assert(self.is_failed(core[k]));
                }
            }
        }
        if r is Sat {
            assert forall|k: int| 0 <= k < f.len() implies self.some_holds(#[trigger] f[k]) by {
                assert(self.internal.holds_some(f[k]));
            }
            assert(self.model() == |v: int| self.internal.holds(v));
            assert forall|k: int| 0 <= k < old.assumptions().len() implies self.holds(#[trigger] old.assumptions()[k] as int) by {
                assert(self.internal.all_hold(old.internal.incremental.assumptions@));
            }
        }
    }
}

/// The user's terminator is opaque to Verus
#[verifier::external_trait_specification]
#[allow(unreachable_pub)]
pub trait ExTerminator {
    type ExternalTraitSpecificationFor: Terminator;

    fn terminated(&mut self) -> bool;
}

} // verus!
