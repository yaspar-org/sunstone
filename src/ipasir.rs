// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

#[allow(unused_imports)]
use crate::incremental::ExternalPropagator;
use crate::incremental::{SolveResult, Solver};
#[allow(unused_imports)]
use crate::specs::satisfiability::*;
use ipasir_spec::ipasir::*;
use vstd::prelude::*;

verus! {

pub open spec fn model<P: ExternalPropagator>(s: &Solver<'_, P>) -> IMap<int, bool> {
    IMap::new(|v: int| s.holds(v) || s.holds(-v), |v: int| s.holds(v))
}

/// Lemma: if the current model assigns `l` to true, and `a` is a total assignment extending the
/// current model, then `a` also assigns `l` to true.
pub(crate) proof fn total_assignment_extension_lemma<P: ExternalPropagator>(s: &Solver<'_, P>, a: Assignment, l: int)
    requires
        Solver::solver_invariant(s),
        s.holds(l),
        extends(a, model(s)),
    ensures
        lit_satisfied(a, l),
{
    s.assignment_consistency_lemma(l);
    let v = var_of(l);
    assert(model(s).contains_key(v));
}

pub struct SunstoneIpasir {
    solver: Solver<'static>,
    assumptions_at_last_solve: Ghost<Seq<int>>,
}

impl IpasirSolver for SunstoneIpasir {
    closed spec fn configuration(&self) -> SolverConfiguration {
        let s = &self.solver;
        SolverConfiguration {
            state: s.state(),
            clauses: s.clauses(),
            assumptions: s.assumptions().map_values(|l: i32| l as int),
            assumptions_at_last_solve: self.assumptions_at_last_solve@,
            model: model(s),
            failed: ISet::new(|l: int| i32::MIN <= l <= i32::MAX && s.is_failed(l as i32)),
        }
    }

    closed spec fn solver_invariant(&self) -> bool {
        let s = &self.solver;
        &&& s.solver_invariant()
        &&& !s.is_external_propagator_connected()
        &&& s.state() is Sat ==> forall|k: int|
            0 <= k < self.assumptions_at_last_solve@.len() ==> s.holds(#[trigger] self.assumptions_at_last_solve@[k])
        &&& s.state() is Unsat ==> forall|l: i32|
            #[trigger] s.is_failed(l) ==> self.assumptions_at_last_solve@.contains(l as int)
    }

    proof fn lemma_result_is_sound(&self) {
        let s = &self.solver;
        let c = self.configuration();
        if s.state() is Sat {
            let g = c.clauses + c.assumptions_at_last_solve.map_values(|l: int| seq![l]);
            assert forall|a: Assignment| #[trigger] extends(a, c.model) implies formula_satisfied(a, g) by {
                assert forall|i: int| 0 <= i < g.len() implies clause_satisfied(a, #[trigger] g[i]) by {
                    if i < c.clauses.len() {
                        let cl = s.clauses()[i];
                        assert(g[i] == cl);
                        assert(s.some_holds(cl));
                        let l = choose|l: int| cl.contains(l) && s.holds(l);
                        total_assignment_extension_lemma(s, a, l);
                        let k = choose|k: int| 0 <= k < cl.len() && cl[k] == l;
                        assert(lit_satisfied(a, cl[k]));
                    } else {
                        let l = self.assumptions_at_last_solve@[i - c.clauses.len()];
                        assert(g[i] == seq![l]);
                        total_assignment_extension_lemma(s, a, l);
                        assert(lit_satisfied(a, g[i][0]));
                    }
                }
            }
        }
        if s.state() is Unsat {
            assert forall|l: int| #[trigger] c.failed.contains(l) implies c.assumptions_at_last_solve.contains(l) by {
                assert(s.is_failed(l as i32));
            }
            assert forall|a: Assignment| #[trigger] formula_satisfied(a, c.clauses) implies
                exists|l: int| #[trigger] c.failed.contains(l) && !lit_satisfied(a, l) by {
                let l = choose|l: i32| #[trigger] s.is_failed(l) && !lit_satisfied(a, l as int);
                assert(c.failed.contains(l as int));
            }
        }
    }

    fn new() -> (r: Self) {
        let empty: Vec<Vec<i32>> = Vec::new();
        let solver = Solver::new(empty.as_slice());
        SunstoneIpasir { solver, assumptions_at_last_solve: Ghost(Seq::empty()) }
    }

    fn add_clause(&mut self, clause: &[i32]) {
        self.solver.add_clause(clause);
    }

    fn assume(&mut self, lit: i32) {
        self.solver.assume(lit);
        proof {
            assert(self.configuration().assumptions =~= old(self).configuration().assumptions.push(lit as int));
        }
    }

    fn solve(&mut self) -> (r: IpasirState) {
        let ghost a0 = self.solver.assumptions();
        let ghost assumptions = self.configuration().assumptions;
        proof { self.solver.lemma_connected(); }
        let result = self.solver.solve();
        self.assumptions_at_last_solve = Ghost(assumptions);
        proof {
            let s = &self.solver;
            if s.state() is Sat {
                assert forall|k: int|
                    0 <= k < self.assumptions_at_last_solve@.len() implies s.holds(#[trigger] self.assumptions_at_last_solve@[k]) by {
                    assert(s.holds(a0[k] as int));
                }
            }
            assert forall|l: i32| #[trigger] s.is_failed(l) implies self.assumptions_at_last_solve@.contains(l as int) by {
                let k = choose|k: int| 0 <= k < a0.len() && a0[k] == l;
                assert(self.assumptions_at_last_solve@[k] == l as int);
            }
            self.lemma_result_is_sound();
        }
        match result {
            SolveResult::Sat => IpasirState::Sat,
            SolveResult::Unsat => IpasirState::Unsat,
            SolveResult::Unknown => IpasirState::Unknown,
        }
    }

    fn val(&self, lit: i32) -> (r: i32) {
        let r = self.solver.val(lit);
        proof {
            let s = &self.solver;
            s.assignment_consistency_lemma(lit as int);
            s.assignment_consistency_lemma(-(lit as int));
            let v = var_of(lit as int);
            assert(model(s).contains_key(v) == (s.holds(v) || s.holds(-v)));
        }
        r
    }

    fn failed(&self, lit: i32) -> (r: bool) {
        self.solver.failed(lit)
    }
}

} // verus!
