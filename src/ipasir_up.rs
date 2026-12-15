// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

use crate::incremental::Solver;
#[allow(unused_imports)]
use crate::incremental::*;
#[allow(unused_imports)]
use crate::ipasir::*;
#[allow(unused_imports)]
use crate::specs::satisfiability::*;
#[allow(unused_imports)]
use ipasir_spec::external_propagator::*;
#[allow(unused_imports)]
use ipasir_spec::ipasir::*;
#[allow(unused_imports)]
use ipasir_spec::ipasir_up::*;
#[allow(unused_imports)]
use ipasir_spec::notifications::*;
use vstd::prelude::*;

verus! {

/// Sunstone as an `IpasirUpSolver`, with the propagator `P` and the extensions `X`.
pub struct SunstoneIpasirUp<P: ExternalPropagator> {
    solver: Solver<'static, P>,
    clauses: Ghost<Seq<Clause>>,
    external: Ghost<Seq<(Clause, bool)>>,
    state: Ghost<IpasirState>,
    model: Ghost<IMap<int, bool>>,
    failed: Ghost<ISet<int>>,
    assumptions_at_last_solve: Ghost<Seq<int>>,
    accepted: Ghost<Option<Seq<i32>>>,
}

impl<P: ExternalPropagator> IpasirUpSolver<P> for SunstoneIpasirUp<P> {
    fn new() -> (s: Self) {
        let empty: Vec<Vec<i32>> = Vec::new();
        let solver = Solver::new(empty.as_slice());
        let s = SunstoneIpasirUp {
            solver,
            clauses: Ghost(Seq::empty()),
            external: Ghost(Seq::empty()),
            state: Ghost(IpasirState::Unknown),
            model: Ghost(IMap::empty()),
            failed: Ghost(ISet::empty()),
            assumptions_at_last_solve: Ghost(Seq::empty()),
            accepted: Ghost(None),
        };
        proof {
            s.solver.lemma_connected();
            assert(s.all_clauses() =~= Seq::<Clause>::empty());
            assert(s.solver.notifications_sent() =~= Seq::<Notification>::empty());
        }
        s
    }

    fn connect_external_propagator(&mut self, p: P) {
        self.solver.connect_external_propagator(p);
        self.state = Ghost(IpasirState::Unknown);
        proof { self.lemma_clauses_kept(old(self)); }
    }

    fn disconnect_external_propagator(&mut self) -> (p: P) {
        let q = match self.solver.disconnect_external_propagator() {
            Some(q) => q,
            None => vstd::pervasive::unreached(),
        };
        self.state = Ghost(IpasirState::Unknown);
        proof { self.lemma_clauses_kept(old(self)); }
        q
    }

    fn get_propagator(&self) -> (r: &P) {
        match self.solver.connected_propagator() {
            Some(q) => q,
            None => vstd::pervasive::unreached(),
        }
    }

    fn get_propagator_mut(&mut self) -> (r: &mut P) {
        proof { self.lemma_frame(); }
        self.solver.connected_propagator_mut()
    }

    fn add_clause(&mut self, clause: &[i32]) {
        self.solver.add_clause(clause);
        self.clauses = Ghost(self.clauses@.push(view_clause(clause@)));
        self.state = Ghost(IpasirState::Unknown);
        proof { self.lemma_clause_added(old(self), view_clause(clause@)); }
    }

    fn assume(&mut self, lit: i32) {
        self.solver.assume(lit);
        self.state = Ghost(IpasirState::Unknown);
        proof {
            self.lemma_clauses_kept(old(self));
            assert(self.configuration().solver_configuration.assumptions
                =~= old(self).configuration().solver_configuration.assumptions.push(lit as int));
        }
    }

    fn add_observed_var(&mut self, var: i32) {
        proof { self.solver.lemma_connected(); }
        self.solver.add_observed_var(var);
        self.state = Ghost(IpasirState::Unknown);
        proof { self.lemma_clauses_kept(old(self)); }
    }

    fn solve(&mut self) -> (r: IpasirState) {
        let ghost (a0, assumptions) = (self.solver.assumptions(), self.configuration().solver_configuration.assumptions);
        proof { self.solver.lemma_connected(); }
        let ghost q0 = self.solver.propagator()->Some_0;
        let r = self.solver.solve();
        proof { self.solver.lemma_connected(); }
        let ghost q = self.solver.propagator()->Some_0;
        let ghost added = q.external_clauses_added().skip(q0.external_clauses_added().len() as int);
        self.assumptions_at_last_solve = Ghost(assumptions);
        self.state = Ghost(r);
        self.model = Ghost(model(&self.solver));
        self.failed = Ghost(ISet::new(|l: int| i32::MIN <= l <= i32::MAX && self.solver.is_failed(l as i32)));
        self.accepted = Ghost(q.accepted_model());
        self.external = Ghost(old(self).external@ + added);
        proof { self.lemma_solved(old(self), q0, q, a0); }
        r
    }

    fn val(&self, lit: i32) -> (r: i32) {
        let r = self.solver.val(lit);
        proof {
            let s = &self.solver;
            s.assignment_consistency_lemma(lit as int);
            s.assignment_consistency_lemma(-(lit as int));
            assert(self.model@ =~= model(s));
            let v = var_of(lit as int);
            assert(model(s).contains_key(v) == (s.holds(v) || s.holds(-v)));
        }
        r
    }

    fn failed(&self, lit: i32) -> (r: bool) {
        self.solver.failed(lit)
    }

    closed spec fn configuration(&self) -> SolverWithPropagatorConfiguration {
        let s = &self.solver;
        SolverWithPropagatorConfiguration {
            solver_configuration: SolverConfiguration {
                state: self.state@,
                clauses: self.clauses@,
                assumptions: s.assumptions().map_values(|l: i32| l as int),
                assumptions_at_last_solve: self.assumptions_at_last_solve@,
                model: self.model@,
                failed: self.failed@,
            },
            observed_variables: s.observed(),
            external_clauses_added: self.external@,
            notifications_sent: s.notifications_sent(),
            accepted_model: self.accepted@,
        }
    }

    closed spec fn propagator(&self) -> Option<P> {
        self.solver.propagator()
    }

    closed spec fn solver_invariant(&self) -> bool {
        let s = &self.solver;
        let st = self.state@;
        let a = self.assumptions_at_last_solve@;
        &&& s.solver_invariant()
        &&& s.propagator() is None ==> s.observed() == ISet::<int>::empty()
        &&& self.clauses_ok()
        &&& !(st is Unknown) ==> s.state() == st
        &&& st is Sat ==> forall|v: int| #[trigger] self.model@.contains_key(v) == (s.holds(v) || s.holds(-v))
        &&& st is Sat ==> forall|v: int| #[trigger] self.model@.contains_key(v) ==> self.model@[v] == s.holds(v)
        &&& st is Sat ==> forall|k: int| 0 <= k < a.len() ==> s.holds(#[trigger] a[k])
        &&& st is Sat ==> (self.accepted@ matches Some(m) && {
            &&& forall|k: int| 0 <= k < m.len() ==> #[trigger] m[k] != 0 && m[k] != i32::MIN && s.holds(m[k] as int)
            &&& forall|v: int| #[trigger] s.observed().contains(v)
                ==> exists|k: int| 0 <= k < m.len() && var_of(m[k] as int) == v
            &&& model_is_view(s.notifications_sent(), m)
        })
        &&& st is Unsat ==> forall|l: int|
            #[trigger] self.failed@.contains(l) == (i32::MIN <= l <= i32::MAX && s.is_failed(l as i32))
        &&& st is Unsat ==> forall|l: i32| #[trigger] s.is_failed(l) ==> a.contains(l as int)
    }

    proof fn lemma_result_is_sound(&self) { self.lemma_sound(); }
}

impl<P: ExternalPropagator> SunstoneIpasirUp<P> {
    /// The clauses added, then those the propagators returned.
    pub closed spec fn all_clauses(&self) -> Seq<Clause> {
        self.clauses@ + returned_clauses(self.external@)
    }

    /// The solver's clauses are those added or returned.
    pub closed spec fn clauses_ok(&self) -> bool {
        let s = &self.solver;
        &&& forall|c: Clause| #[trigger] s.clauses().contains(c) ==> self.all_clauses().contains(c)
        &&& forall|c: Clause| #[trigger] self.all_clauses().contains(c) ==> s.clauses().contains(c)
    }
}

impl<P: ExternalPropagator> SunstoneIpasirUp<P> {
    /// The invariant gives a sound result.
    proof fn lemma_sound(&self)
        requires
            self.solver_invariant(),
        ensures
            self.configuration().result_is_sound(),
    {
        let s = &self.solver;
        let c = self.configuration();
        let sc = c.solver_configuration;
        let all = self.all_clauses();
        if self.state@ is Sat {
            assert(self.model@ =~= model(s));
            let g = sc.clauses + sc.assumptions_at_last_solve.map_values(|l: int| seq![l]);
            assert forall|a: Assignment| #[trigger] extends(a, sc.model) implies formula_satisfied(a, g) by {
                assert forall|i: int| 0 <= i < g.len() implies clause_satisfied(a, #[trigger] g[i]) by {
                    if i < sc.clauses.len() {
                        let cl = sc.clauses[i];
                        assert(g[i] == cl);
                        assert(all[i] == cl);
                        lemma_holds_in_solver(s, all, cl);
                        let l = choose|l: int| cl.contains(l) && s.holds(l);
                        total_assignment_extension_lemma(s, a, l);
                        let k = choose|k: int| 0 <= k < cl.len() && cl[k] == l;
                        assert(lit_satisfied(a, cl[k]));
                    } else {
                        let l = self.assumptions_at_last_solve@[i - sc.clauses.len()];
                        assert(g[i] == seq![l]);
                        total_assignment_extension_lemma(s, a, l);
                        assert(lit_satisfied(a, g[i][0]));
                    }
                }
            }
            let e = self.external@;
            assert forall|k: int| 0 <= k < e.len() && !e[k].1 implies
                forall|a: Assignment| #[trigger] extends(a, sc.model) ==> clause_satisfied(a, #[trigger] e[k].0) by {
                let cl = e[k].0;
                assert(all[self.clauses@.len() + k] == cl);
                lemma_holds_in_solver(s, all, cl);
                let l = choose|l: int| cl.contains(l) && s.holds(l);
                assert forall|a: Assignment| #[trigger] extends(a, sc.model) implies clause_satisfied(a, cl) by {
                    total_assignment_extension_lemma(s, a, l);
                    let i = choose|i: int| 0 <= i < cl.len() && cl[i] == l;
                    assert(lit_satisfied(a, cl[i]));
                }
            }
            let m = self.accepted@->Some_0;
            assert forall|k: int| 0 <= k < m.len() implies model_val(sc.model, #[trigger] m[k] as int) == m[k] as int by {
                assert(m[k] != 0 && m[k] != i32::MIN && s.holds(m[k] as int));
                lemma_val_holds(s, m[k]);
            }
        }
        if self.state@ is Unsat {
            assert(c.all_clauses() =~= all);
            assert forall|l: int| #[trigger] sc.failed.contains(l) implies sc.assumptions_at_last_solve.contains(l) by {
                assert(s.is_failed(l as i32));
            }
            assert forall|a: Assignment| #[trigger] formula_satisfied(a, all) implies
                exists|l: int| #[trigger] sc.failed.contains(l) && !lit_satisfied(a, l) by {
                assert forall|i: int| 0 <= i < s.clauses().len() implies clause_satisfied(a, #[trigger] s.clauses()[i]) by {
                    let cl = s.clauses()[i];
                    assert(s.clauses().contains(cl));
                    assert(all.contains(cl));
                    let j = choose|j: int| 0 <= j < all.len() && all[j] == cl;
                    assert(clause_satisfied(a, all[j]));
                }
                assert(formula_satisfied(a, s.clauses()));
                let l = choose|l: i32| #[trigger] s.is_failed(l) && !lit_satisfied(a, l as int);
                assert(sc.failed.contains(l as int));
            }
        }
    }

    /// Adding the clause `c` to the solver and to `clauses` (`self`, from `old`) keeps
    /// `clauses_ok`.
    proof fn lemma_clause_added(&self, old: &Self, c: Clause)
        requires
            old.clauses_ok(),
            self.solver.clauses() == old.solver.clauses().push(c),
            self.clauses@ == old.clauses@.push(c),
            self.external == old.external,
        ensures
            self.clauses_ok(),
    {
        let s = &self.solver;
        let s0 = &old.solver;
        let all0 = old.all_clauses();
        let all = self.all_clauses();
        let u0 = old.clauses@;
        let r = returned_clauses(self.external@);
        assert(all =~= u0.push(c) + r);
        assert forall|d: Clause| #[trigger] all0.contains(d) implies all.contains(d) by {
            let j = choose|j: int| 0 <= j < all0.len() && all0[j] == d;
            if j < u0.len() { assert(all[j] == d); } else { assert(all[j + 1] == d); }
        }
        assert(all[u0.len() as int] == c);
        assert forall|d: Clause| #[trigger] s.clauses().contains(d) implies all.contains(d) by {
            let i = choose|i: int| 0 <= i < s.clauses().len() && s.clauses()[i] == d;
            if i < s0.clauses().len() {
                assert(s0.clauses()[i] == d);
                assert(s0.clauses().contains(d));
            }
        }
        assert forall|d: Clause| #[trigger] all.contains(d) implies s.clauses().contains(d) by {
            let j = choose|j: int| 0 <= j < all.len() && all[j] == d;
            if j == u0.len() {
                assert(s.clauses()[s0.clauses().len() as int] == d);
            } else {
                if j < u0.len() { assert(all0[j] == d); } else { assert(all0[j - 1] == d); }
                assert(all0.contains(d));
                if s0.clauses().contains(d) {
                    let i = choose|i: int| 0 <= i < s0.clauses().len() && s0.clauses()[i] == d;
                    assert(s.clauses()[i] == d);
                }
            }
        }
    }

    /// A solve (`self`, from `old`, with the propagator `q0` then `q`, and the assumptions `a0`)
    /// keeps the invariant.
    proof fn lemma_solved(&self, old: &Self, q0: P, q: P, a0: Seq<i32>)
        requires
            old.solver_invariant(),
            old.solver.propagator() == Some(q0),
            self.solver.propagator() == Some(q),
            self.solver.solver_invariant(),
            self.solver.synced(),
            self.clauses == old.clauses,
            q0.external_clauses_added().is_prefix_of(q.external_clauses_added()),
            self.external@ == old.external@ + q.external_clauses_added().skip(q0.external_clauses_added().len() as int),
            self.solver.clauses() == old.solver.clauses() + returned_since(old.solver.propagator(), self.solver.propagator()),
            a0 == old.solver.assumptions(),
            self.assumptions_at_last_solve@ == a0.map_values(|l: i32| l as int),
            self.state@ == self.solver.state(),
            self.model@ == model(&self.solver),
            self.failed@ == ISet::new(|l: int| i32::MIN <= l <= i32::MAX && self.solver.is_failed(l as i32)),
            self.accepted@ == q.accepted_model(),
            forall|l: i32| #[trigger] self.solver.is_failed(l) ==> a0.contains(l),
            self.solver.has_failed() ==> self.solver.state() is Unsat,
            self.solver.state() is Sat ==> forall|k: int| 0 <= k < a0.len() ==> self.solver.holds(#[trigger] a0[k] as int),
            self.solver.state() is Sat ==> self.solver.model_accepted(q),
        ensures
            self.solver_invariant(),
            self.configuration().result_is_sound(),
    {
        let s = &self.solver;
        lemma_clauses_grew(old, self, q0, q);
        if self.solver.state() is Sat {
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

    /// A call that kept the clauses keeps `clauses_ok`.
    proof fn lemma_clauses_kept(&self, old: &Self)
        requires
            old.clauses_ok(),
            self.solver.clauses() == old.solver.clauses(),
            self.clauses == old.clauses,
            self.external == old.external,
        ensures
            self.clauses_ok(),
    {
        assert(self.all_clauses() == old.all_clauses());
    }

    /// A wrapper that differs only in its propagator has the same configuration and invariant.
    proof fn lemma_frame(&self)
        ensures
            forall|w: Self| w.frame_of(self) ==> #[trigger] w.configuration() == self.configuration(),
            forall|w: Self| w.frame_of(self) && self.solver_invariant() ==> #[trigger] w.solver_invariant(),
    {
        assert forall|w: Self| w.frame_of(self) implies #[trigger] w.configuration() == self.configuration() by {
            assert(w.solver.assumptions().map_values(|l: i32| l as int)
                =~= self.solver.assumptions().map_values(|l: i32| l as int));
        }
        assert forall|w: Self| w.frame_of(self) && self.solver_invariant() implies #[trigger] w.solver_invariant() by {
            assert(w.all_clauses() == self.all_clauses());
        }
    }

    /// `self` differs from `old` only in its propagator.
    spec fn frame_of(&self, old: &Self) -> bool {
        let s = &self.solver;
        let s0 = &old.solver;
        &&& s.solver_invariant()
        &&& s.propagator() is Some
        &&& s.state() == s0.state()
        &&& s.clauses() == s0.clauses()
        &&& s.assumptions() == s0.assumptions()
        &&& s.observed() == s0.observed()
        &&& s.notifications_sent() == s0.notifications_sent()
        &&& forall|l: int| #[trigger] s.holds(l) == s0.holds(l)
        &&& forall|l: i32| #[trigger] s.is_failed(l) == s0.is_failed(l)
        &&& self.clauses == old.clauses
        &&& self.external == old.external
        &&& self.state == old.state
        &&& self.model == old.model
        &&& self.failed == old.failed
        &&& self.assumptions_at_last_solve == old.assumptions_at_last_solve
        &&& self.accepted == old.accepted
    }
}

/// A solve (`w`, from `w0`) keeps `clauses_ok`.
proof fn lemma_clauses_grew<P: ExternalPropagator>(
    w0: &SunstoneIpasirUp<P>,
    w: &SunstoneIpasirUp<P>,
    q0: P,
    q: P,
)
    requires
        w0.clauses_ok(),
        w0.solver.propagator() == Some(q0),
        w.solver.propagator() == Some(q),
        w.clauses == w0.clauses,
        q0.external_clauses_added().is_prefix_of(q.external_clauses_added()),
        w.external@ == w0.external@ + q.external_clauses_added().skip(q0.external_clauses_added().len() as int),
        w.solver.clauses() == w0.solver.clauses() + returned_since(w0.solver.propagator(), w.solver.propagator()),
    ensures
        w.clauses_ok(),
{
    let e0 = q0.external_clauses_added();
    let e = q.external_clauses_added();
    let d = e.skip(e0.len() as int);
    let rd = returned_clauses(d);
    assert(rd =~= returned_clauses(e).skip(returned_clauses(e0).len() as int));
    assert(returned_clauses(w.external@) =~= returned_clauses(w0.external@) + rd);
    let all0 = w0.all_clauses();
    let all = w.all_clauses();
    assert(all =~= all0 + rd);
    let f0 = w0.solver.clauses();
    let f = w.solver.clauses();
    assert(f =~= f0 + rd);
    assert forall|c: Clause| #[trigger] f.contains(c) implies all.contains(c) by {
        let i = choose|i: int| 0 <= i < f.len() && f[i] == c;
        if i < f0.len() {
            assert(f0[i] == c);
            assert(f0.contains(c));
            let j = choose|j: int| 0 <= j < all0.len() && all0[j] == c;
            assert(all[j] == c);
        } else {
            assert(all[all0.len() + (i - f0.len())] == c);
        }
    }
    assert forall|c: Clause| #[trigger] all.contains(c) implies f.contains(c) by {
        let j = choose|j: int| 0 <= j < all.len() && all[j] == c;
        if j < all0.len() {
            assert(all0[j] == c);
            assert(all0.contains(c));
            let i = choose|i: int| 0 <= i < f0.len() && f0[i] == c;
            assert(f[i] == c);
        } else {
            assert(f[f0.len() + (j - all0.len())] == c);
        }
    }
}

/// A clause of `all` holds in a `Sat` solver.
proof fn lemma_holds_in_solver<P: ExternalPropagator>(s: &Solver<'static, P>, all: Seq<Clause>, cl: Clause)
    requires
        s.solver_invariant(),
        s.state() is Sat,
        all.contains(cl),
        forall|c: Clause| #[trigger] all.contains(c) ==> s.clauses().contains(c),
    ensures
        s.some_holds(cl),
{
    let j = choose|j: int| 0 <= j < s.clauses().len() && s.clauses()[j] == cl;
    assert(s.some_holds(s.clauses()[j]));
}

/// A literal that holds in `s` has its own value in `model(s)`.
proof fn lemma_val_holds<P: ExternalPropagator>(s: &Solver<'static, P>, l: i32)
    requires
        s.solver_invariant(),
        l != 0,
        l != i32::MIN,
        s.holds(l as int),
    ensures
        model_val(model(s), l as int) == l as int,
{
    s.assignment_consistency_lemma(l as int);
    let v = var_of(l as int);
    if l > 0 {
        assert(model(s).contains_key(v));
    } else {
        assert(-(l as int) == v);
        assert(s.holds(-v));
        assert(model(s).contains_key(v));
        assert(!s.holds(v));
    }
}

} // verus!
