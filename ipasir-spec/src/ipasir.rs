// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Spec for an IPASIR-like incremental solving interface

use crate::satisfiability::*;
use vstd::prelude::*;

verus! {

#[derive(Clone, Copy)]
pub enum IpasirState {
    Unknown,
    Sat,
    Unsat,
}

pub struct SolverConfiguration {
    pub state: IpasirState,
    pub clauses: Formula,
    pub assumptions: Seq<int>,
    pub assumptions_at_last_solve: Seq<int>,
    pub model: IMap<int, bool>,
    pub failed: ISet<int>,
}

impl SolverConfiguration {
    pub open spec fn init(self) -> bool {
        &&& self.state is Unknown
        &&& self.clauses.len() == 0
        &&& self.assumptions.len() == 0
        &&& self.assumptions_at_last_solve.len() == 0
    }

    pub open spec fn result_is_sound(self) -> bool {
        &&& self.state is Sat ==> implicant(self.model, self.clauses + self.assumptions_at_last_solve.map_values(|l: int| seq![l]))
        &&& self.state is Unsat ==> {
            &&& forall|l: int| #[trigger] self.failed.contains(l) ==> self.assumptions_at_last_solve.contains(l)
            &&& unsat_assuming(self.clauses, self.failed)
        }
    }
}

pub trait IpasirSolver: Sized {
    spec fn configuration(&self) -> SolverConfiguration;

    spec fn solver_invariant(&self) -> bool;

    proof fn lemma_result_is_sound(&self)
        requires
            self.solver_invariant(),
        ensures
            self.configuration().result_is_sound();

    fn new() -> (s: Self)
        ensures
            s.solver_invariant(),
            s.configuration().init();

    fn add_clause(&mut self, clause: &[i32])
        requires
            old(self).solver_invariant(),
            forall|k: int| 0 <= k < clause@.len() ==> is_lit(#[trigger] clause@[k]),
        ensures
            final(self).solver_invariant(),
            final(self).configuration().state is Unknown,
            final(self).configuration().clauses == old(self).configuration().clauses.push(view_clause(clause@)),
            final(self).configuration().assumptions == old(self).configuration().assumptions,
            final(self).configuration().assumptions_at_last_solve == old(self).configuration().assumptions_at_last_solve;

    fn assume(&mut self, lit: i32)
        requires
            old(self).solver_invariant(),
            is_lit(lit),
        ensures
            final(self).solver_invariant(),
            final(self).configuration().state is Unknown,
            final(self).configuration().clauses == old(self).configuration().clauses,
            final(self).configuration().assumptions == old(self).configuration().assumptions.push(lit as int),
            final(self).configuration().assumptions_at_last_solve == old(self).configuration().assumptions_at_last_solve;

    fn solve(&mut self) -> (r: IpasirState)
        requires
            old(self).solver_invariant(),
        ensures
            final(self).solver_invariant(),
            final(self).configuration().state == r,
            final(self).configuration().clauses == old(self).configuration().clauses,
            final(self).configuration().assumptions.len() == 0,
            final(self).configuration().assumptions_at_last_solve == old(self).configuration().assumptions,
            final(self).configuration().result_is_sound();

    fn val(&self, lit: i32) -> (r: i32)
        requires
            self.solver_invariant(),
            self.configuration().state is Sat,
            is_lit(lit),
        ensures
            r as int == model_val(self.configuration().model, lit as int);

    fn failed(&self, lit: i32) -> (r: bool)
        requires
            self.solver_invariant(),
            self.configuration().state is Unsat,
            is_lit(lit),
            self.configuration().assumptions_at_last_solve.contains(lit as int),
        ensures
            r == self.configuration().failed.contains(lit as int);
}

} // verus!
