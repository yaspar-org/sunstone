// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Spec for an IPASIR-UP-style external propagator. This is somewhat different than how external
//! propagators are defined in CaDiCaL, which is done intentionally to make things easier in Rust.
//! In C++, it's possible to have a sequence of calls such as: Solver::solve, which in the middle
//! calls Propagator::notify_assignment, which itself then calls Solver::add_observed_var, all of
//! which happens during Solver::solve. However this is not so easy in Rust since both solve and
//! add_observed_var most likely mutate the solver. Instead, we just have `notify_assignment` and
//! others return a `CallbackResponse` which can include a vec of new variables to observe. If there
//! are more solver-mutating things that should be possible within a callback, we can extend these
//! types to capture the important information.

#[allow(unused_imports)]
use crate::notifications::*;
#[allow(unused_imports)]
use crate::satisfiability::*;
use vstd::prelude::*;

verus! {

pub struct ExternalClause {
    pub lits: Vec<i32>,
    pub forgettable: bool,
}

impl ExternalClause {
    pub open spec fn view(&self) -> (Clause, bool) {
        (view_clause(self.lits@), self.forgettable)
    }

    pub open spec fn well_formed(&self) -> bool {
        forall|k: int| 0 <= k < self.lits@.len() ==> is_lit(#[trigger] self.lits@[k])
    }
}

pub struct CallbackResponse {
    pub new_external_clauses: Vec<ExternalClause>,
    pub new_observed_vars: Vec<i32>,
}

impl CallbackResponse {
    pub open spec fn new_clauses_to_add(&self) -> Seq<(Clause, bool)> {
        self.new_external_clauses@.map_values(|c: ExternalClause| c.view())
    }

    pub open spec fn new_vars_to_observe(&self) -> ISet<int> {
        ISet::new(|v: int| exists|k: int| 0 <= k < self.new_observed_vars@.len() && #[trigger] self.new_observed_vars@[k] as int == v)
    }

    pub open spec fn is_empty_response(&self) -> bool {
        self.new_external_clauses@.len() == 0 && self.new_observed_vars@.len() == 0
    }

    pub open spec fn well_formed(&self) -> bool {
        &&& forall|k: int| 0 <= k < self.new_external_clauses@.len() ==> (#[trigger] self.new_external_clauses@[k]).well_formed()
        &&& forall|k: int| 0 <= k < self.new_observed_vars@.len() ==> is_var(#[trigger] self.new_observed_vars@[k])
    }

    pub fn empty() -> (r: CallbackResponse)
        ensures
            r.is_empty_response(),
            r.well_formed(),
    {
        CallbackResponse { new_external_clauses: Vec::new(), new_observed_vars: Vec::new() }
    }

    pub proof fn lemma_empty_response(&self)
        requires
            self.is_empty_response(),
        ensures
            self.new_clauses_to_add() == Seq::<(Clause, bool)>::empty(),
            self.new_vars_to_observe() == ISet::<int>::empty(),
    {
        assert(self.new_clauses_to_add() =~= Seq::<(Clause, bool)>::empty());
        assert(self.new_vars_to_observe() =~= ISet::<int>::empty());
    }
}

pub enum CheckFoundModelOutcome {
    Accept,
    Reject(CallbackResponse),
}

impl CheckFoundModelOutcome {
    pub open spec fn new_clauses_to_add(&self) -> Seq<(Clause, bool)> {
        match self {
            CheckFoundModelOutcome::Accept => Seq::empty(),
            CheckFoundModelOutcome::Reject(r) => r.new_clauses_to_add(),
        }
    }

    pub open spec fn new_vars_to_observe(&self) -> ISet<int> {
        match self {
            CheckFoundModelOutcome::Accept => ISet::empty(),
            CheckFoundModelOutcome::Reject(r) => r.new_vars_to_observe(),
        }
    }

    pub open spec fn well_formed(&self) -> bool {
        match self {
            CheckFoundModelOutcome::Accept => true,
            CheckFoundModelOutcome::Reject(r) => r.well_formed() && !r.is_empty_response(),
        }
    }
}

pub struct DecideResponse {
    pub lit: Option<i32>,
    pub r: CallbackResponse,
}

pub struct PropagateResponse {
    pub lit: Option<i32>,
    pub r: CallbackResponse,
}

impl PropagateResponse {
    pub open spec fn justified(&self, notifications: Seq<Notification>) -> bool {
        match self.lit {
            None => true,
            Some(l) => exists|k: int| 0 <= k < self.r.new_external_clauses@.len() && {
                let c = (#[trigger] self.r.new_external_clauses@[k]).lits@;
                &&& c.contains(l)
                &&& forall|j: int| 0 <= j < c.len() && #[trigger] c[j] != l ==> lit_notified(notifications, (-(c[j] as int)) as i32)
            },
        }
    }
}

pub trait ExternalPropagator {
    spec fn notifications_received(&self) -> Seq<Notification>;

    spec fn observed_variables(&self) -> ISet<int>;

    spec fn external_clauses_added(&self) -> Seq<(Clause, bool)>;

    spec fn accepted_model(&self) -> Option<Seq<i32>>;

    fn add_observed_var(&mut self, var: i32)
        requires
            is_var(var),
        ensures
            final(self).notifications_received() == old(self).notifications_received(),
            final(self).observed_variables() == old(self).observed_variables().insert(var as int),
            final(self).external_clauses_added() == old(self).external_clauses_added(),
            final(self).accepted_model() == old(self).accepted_model();

    fn notify_assignment(&mut self, lits: &[i32]) -> (r: CallbackResponse)
        requires
            lits_unassigned(old(self).notifications_received(), lits@),
            forall|i: int| 0 <= i < lits@.len() ==> old(self).observed_variables().contains(var_of(#[trigger] lits@[i] as int)),
        ensures
            r.well_formed(),
            final(self).notifications_received() == old(self).notifications_received().push(Notification::Assigned { lits: lits@ }),
            final(self).observed_variables() == old(self).observed_variables().union(r.new_vars_to_observe()),
            final(self).external_clauses_added() == old(self).external_clauses_added() + r.new_clauses_to_add(),
            final(self).accepted_model() is None;

    fn notify_new_decision_level(&mut self) -> (r: CallbackResponse)
        ensures
            r.well_formed(),
            final(self).notifications_received() == old(self).notifications_received().push(Notification::NewLevel),
            final(self).observed_variables() == old(self).observed_variables().union(r.new_vars_to_observe()),
            final(self).external_clauses_added() == old(self).external_clauses_added() + r.new_clauses_to_add(),
            final(self).accepted_model() is None;

    fn notify_backtrack(&mut self, new_level: usize) -> (r: CallbackResponse)
        requires
            0 <= new_level < view_levels(old(self).notifications_received()).len() - 1,
        ensures
            r.well_formed(),
            final(self).notifications_received() == old(self).notifications_received().push(Notification::Backtrack { level: new_level as int }),
            final(self).observed_variables() == old(self).observed_variables().union(r.new_vars_to_observe()),
            final(self).external_clauses_added() == old(self).external_clauses_added() + r.new_clauses_to_add(),
            final(self).accepted_model() is None;

    fn cb_check_found_model(&mut self, model: &[i32]) -> (r: CheckFoundModelOutcome)
        requires
            model_is_view(old(self).notifications_received(), model@),
            forall|v: int| #[trigger] old(self).observed_variables().contains(v) ==> exists|k: int| 0 <= k < model@.len() && var_of(#[trigger] model@[k] as int) == v,
        ensures
            r.well_formed(),
            final(self).notifications_received() == old(self).notifications_received(),
            final(self).observed_variables() == old(self).observed_variables().union(r.new_vars_to_observe()),
            final(self).external_clauses_added() == old(self).external_clauses_added() + r.new_clauses_to_add(),
            final(self).accepted_model() == if r is Accept { Some(model@) } else { None };

    fn cb_decide(&mut self) -> (r: DecideResponse)
        ensures
            r.r.well_formed(),
            r.lit matches Some(l) ==> is_lit(l) && old(self).observed_variables().contains(var_of(l as int))
                && !var_notified(old(self).notifications_received(), var_of(l as int)),
            final(self).notifications_received() == old(self).notifications_received(),
            final(self).observed_variables() == old(self).observed_variables().union(r.r.new_vars_to_observe()),
            final(self).external_clauses_added() == old(self).external_clauses_added() + r.r.new_clauses_to_add(),
            final(self).accepted_model() == old(self).accepted_model(),
    {
        let r = DecideResponse { lit: None, r: CallbackResponse::empty() };
        proof {
            r.r.lemma_empty_response();
            assert(self.observed_variables().union(r.r.new_vars_to_observe()) =~= self.observed_variables());
            assert(self.external_clauses_added() + r.r.new_clauses_to_add() =~= self.external_clauses_added());
        }
        r
    }

    fn cb_propagate(&mut self) -> (r: PropagateResponse)
        ensures
            r.r.well_formed(),
            r.lit matches Some(l) ==> old(self).observed_variables().contains(var_of(l as int))
                && !lit_notified(old(self).notifications_received(), l),
            r.justified(old(self).notifications_received()),
            final(self).notifications_received() == old(self).notifications_received(),
            final(self).observed_variables() == old(self).observed_variables().union(r.r.new_vars_to_observe()),
            final(self).external_clauses_added() == old(self).external_clauses_added() + r.r.new_clauses_to_add(),
            final(self).accepted_model() == old(self).accepted_model(),
    {
        let r = PropagateResponse { lit: None, r: CallbackResponse::empty() };
        proof {
            r.r.lemma_empty_response();
            assert(self.observed_variables().union(r.r.new_vars_to_observe()) =~= self.observed_variables());
            assert(self.external_clauses_added() + r.r.new_clauses_to_add() =~= self.external_clauses_added());
        }
        r
    }
}

} // verus!
