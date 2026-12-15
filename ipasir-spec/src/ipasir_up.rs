// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Spec for an incremental solving interface with an external propagator (IPASIR-UP)

use crate::external_propagator::ExternalPropagator;
use crate::ipasir::{IpasirState, SolverConfiguration};
#[allow(unused_imports)]
use crate::notifications::*;
#[allow(unused_imports)]
use crate::satisfiability::*;
use vstd::prelude::*;

verus! {

pub struct SolverWithPropagatorConfiguration {
    pub solver_configuration: SolverConfiguration,
    pub observed_variables: ISet<int>,
    pub external_clauses_added: Seq<(Clause, bool)>,
    pub notifications_sent: Seq<Notification>,
    pub accepted_model: Option<Seq<i32>>,
}

impl SolverWithPropagatorConfiguration {
    pub open spec fn init(self) -> bool {
        &&& self.solver_configuration.init()
        &&& self.observed_variables == ISet::<int>::empty()
        &&& self.external_clauses_added.len() == 0
        &&& self.notifications_sent.len() == 0
        &&& self.accepted_model.is_none()
    }

    pub open spec fn all_clauses(self) -> Formula {
        self.solver_configuration.clauses + self.external_clauses_added.map_values(|c: (Clause, bool)| c.0)
    }

    pub open spec fn result_is_sound(self) -> bool {
        let sc = self.solver_configuration;
        &&& sc.state is Unsat ==> (SolverConfiguration { clauses: self.all_clauses(), ..sc }).result_is_sound()
        &&& sc.state is Sat ==> sc.result_is_sound()
        &&& sc.state is Sat ==> forall|k: int| 0 <= k < self.external_clauses_added.len() && !self.external_clauses_added[k].1 ==>
            forall|a: Assignment| #[trigger] extends(a, sc.model) ==> clause_satisfied(a, #[trigger] self.external_clauses_added[k].0)
        &&& sc.state is Sat ==> {
            &&& self.accepted_model matches Some(m)
            &&& model_is_view(self.notifications_sent, m)
            &&& forall|k: int| 0 <= k < m.len() ==> model_val(sc.model, #[trigger] m[k] as int) == m[k] as int
            &&& forall|v: int| #[trigger] self.observed_variables.contains(v) ==> exists|k: int| 0 <= k < m.len() && var_of(m[k] as int) == v
        }
    }

    pub open spec fn synced_with<P: ExternalPropagator>(self, p: P) -> bool {
        &&& p.notifications_received() == self.notifications_sent
        &&& p.observed_variables() == self.observed_variables
    }
}

pub trait IpasirUpSolver<P: ExternalPropagator>: Sized {
    spec fn configuration(&self) -> SolverWithPropagatorConfiguration;

    spec fn propagator(&self) -> Option<P>;

    spec fn solver_invariant(&self) -> bool;

    proof fn lemma_result_is_sound(&self)
        requires
            self.solver_invariant(),
        ensures
            self.configuration().result_is_sound();

    fn new() -> (s: Self)
        ensures
            s.solver_invariant(),
            s.configuration().init(),
            s.propagator() is None;

    fn connect_external_propagator(&mut self, p: P)
        requires
            old(self).solver_invariant(),
            old(self).propagator() is None,
            p.notifications_received().len() == 0,
            p.observed_variables() == ISet::<int>::empty(),
        ensures
            final(self).solver_invariant(),
            final(self).propagator() == Some(p),
            final(self).configuration() == (SolverWithPropagatorConfiguration {
                solver_configuration: SolverConfiguration {
                    state: IpasirState::Unknown,
                    ..old(self).configuration().solver_configuration
                },
                observed_variables: ISet::<int>::empty(),
                notifications_sent: Seq::<Notification>::empty(),
                ..old(self).configuration()
            });

    fn disconnect_external_propagator(&mut self) -> (p: P)
        requires
            old(self).solver_invariant(),
            old(self).propagator() is Some,
        ensures
            final(self).solver_invariant(),
            old(self).propagator() == Some(p),
            final(self).propagator() is None,
            final(self).configuration() == (SolverWithPropagatorConfiguration {
                solver_configuration: SolverConfiguration {
                    state: IpasirState::Unknown,
                    ..old(self).configuration().solver_configuration
                },
                observed_variables: ISet::<int>::empty(),
                notifications_sent: Seq::<Notification>::empty(),
                ..old(self).configuration()
            });

    fn get_propagator(&self) -> (r: &P)
        requires
            self.solver_invariant(),
            self.propagator() is Some,
        ensures
            self.propagator() == Some(*r);

    fn get_propagator_mut(&mut self) -> (r: &mut P)
        requires
            old(self).solver_invariant(),
            old(self).propagator() is Some,
        ensures
            final(self).solver_invariant(),
            old(self).propagator() == Some(*r),
            final(self).propagator() == Some(*final(r)),
            final(self).configuration() == old(self).configuration();

    fn add_clause(&mut self, clause: &[i32])
        requires
            old(self).solver_invariant(),
            forall|k: int| 0 <= k < clause@.len() ==> is_lit(#[trigger] clause@[k]),
        ensures
            final(self).solver_invariant(),
            final(self).propagator() == old(self).propagator(),
            final(self).configuration() == (SolverWithPropagatorConfiguration {
                solver_configuration: SolverConfiguration {
                    state: IpasirState::Unknown,
                    clauses: old(self).configuration().solver_configuration.clauses.push(view_clause(clause@)),
                    ..old(self).configuration().solver_configuration
                },
                ..old(self).configuration()
            });

    fn assume(&mut self, lit: i32)
        requires
            old(self).solver_invariant(),
            is_lit(lit),
        ensures
            final(self).solver_invariant(),
            final(self).propagator() == old(self).propagator(),
            final(self).configuration() == (SolverWithPropagatorConfiguration {
                solver_configuration: SolverConfiguration {
                    state: IpasirState::Unknown,
                    assumptions: old(self).configuration().solver_configuration.assumptions.push(lit as int),
                    ..old(self).configuration().solver_configuration
                },
                ..old(self).configuration()
            });

    fn add_observed_var(&mut self, var: i32)
        requires
            old(self).solver_invariant(),
            old(self).propagator() is Some,
            is_var(var),
        ensures
            final(self).solver_invariant(),
            final(self).configuration() == (SolverWithPropagatorConfiguration {
                solver_configuration: SolverConfiguration {
                    state: IpasirState::Unknown,
                    ..old(self).configuration().solver_configuration
                },
                observed_variables: old(self).configuration().observed_variables.insert(var as int),
                ..old(self).configuration()
            }),
            final(self).propagator() matches Some(p) && {
                let old_p = old(self).propagator()->Some_0;
                &&& p.notifications_received() == old_p.notifications_received()
                &&& p.observed_variables() == old_p.observed_variables().insert(var as int)
                &&& p.external_clauses_added() == old_p.external_clauses_added()
                &&& p.accepted_model() == old_p.accepted_model()
            };

    fn solve(&mut self) -> (r: IpasirState)
        requires
            old(self).solver_invariant(),
            old(self).propagator() matches Some(p) && old(self).configuration().synced_with(p),
        ensures
            final(self).solver_invariant(),
            final(self).propagator() matches Some(p) && final(self).configuration().synced_with(p),
            final(self).configuration().solver_configuration.state == r,
            final(self).configuration().solver_configuration.clauses == old(self).configuration().solver_configuration.clauses,
            final(self).configuration().solver_configuration.assumptions.len() == 0,
            final(self).configuration().solver_configuration.assumptions_at_last_solve == old(self).configuration().solver_configuration.assumptions,
            ({
                let old_p = old(self).propagator()->Some_0;
                let final_p = final(self).propagator()->Some_0;
                &&& old_p.external_clauses_added().is_prefix_of(final_p.external_clauses_added())
                &&& final(self).configuration().external_clauses_added == old(self).configuration().external_clauses_added
                    + final_p.external_clauses_added().skip(old_p.external_clauses_added().len() as int)
                &&& r is Sat ==> final_p.accepted_model() == final(self).configuration().accepted_model
            }),
            old(self).configuration().observed_variables.subset_of(final(self).configuration().observed_variables),
            old(self).configuration().notifications_sent.is_prefix_of(final(self).configuration().notifications_sent),
            final(self).configuration().result_is_sound();

    fn val(&self, lit: i32) -> (r: i32)
        requires
            self.solver_invariant(),
            self.configuration().solver_configuration.state is Sat,
            is_lit(lit),
        ensures
            r as int == model_val(self.configuration().solver_configuration.model, lit as int);

    fn failed(&self, lit: i32) -> (r: bool)
        requires
            self.solver_invariant(),
            self.configuration().solver_configuration.state is Unsat,
            is_lit(lit),
            self.configuration().solver_configuration.assumptions_at_last_solve.contains(lit as int),
        ensures
            r == self.configuration().solver_configuration.failed.contains(lit as int);
}

} // verus!
