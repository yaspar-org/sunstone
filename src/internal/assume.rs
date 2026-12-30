// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Assumptions and the failed-assumption core.
//!
//! When an assumption is false under the assumptions already placed, the solve is unsatisfiable
//! under the assumptions, and `analyze_failed` finds a core: a subset of the assumptions that is
//! already inconsistent with the clauses. The core is justified by a clause derived as a proper
//! LRUP step, the negations of the core literals, so every model of the clauses falsifies a core
//! literal. A clash (an assumption and its negation both assumed) needs no derivation.

#[allow(unused_imports)]
use super::incremental::IncrementalState;
use super::{Internal, Reason};
use crate::proof_log::ProofStep;
#[allow(unused_imports)]
use vstd::prelude::*;

verus! {
impl Internal {
    /// Add a one-shot assumption for the next incremental solve.
    pub(crate) fn assume(&mut self, lit: i32)
        requires
            old(self).cdcl_invariant(),
            lit != 0,
            lit != i32::MIN,
        ensures
            final(self).assumed_from(old(self), lit),
            old(self).watches_complete() ==> final(self).watches_complete(),
            final(self).used_set() == old(self).used_set().insert(abs_lit(lit as int)),
            final(self).notif_kept(old(self)),
    {
        self.init_variables(lit.unsigned_abs() as usize);
        proof { old(self).lemma_init_kept(self, abs_lit(lit as int)); }
        let ghost pre_mark = *self;
        self.mark_used(lit.unsigned_abs() as usize);
        proof { lemma_preserved_trans(old(self), &pre_mark, self); }
        let ghost pre_push = *self;
        self.incremental.assumptions.push(lit);
        proof { pre_push.lemma_assumption_pushed(old(self), self); }
    }

    /// Clear pending assumptions without solving.
    pub(crate) fn reset_assumptions(&mut self)
        ensures
            *final(self) == (Internal { incremental: final(self).incremental, ..*old(self) }),
            final(self).incremental == (IncrementalState { assumptions: final(self).incremental.assumptions, ..old(self).incremental }),
            final(self).incremental.assumptions@.len() == 0,
    {
        self.incremental.assumptions.clear();
    }

    /// Whether `lit` is in the failed-assumption core after an `Unsat` result.
    pub(crate) fn failed(&self, lit: i32) -> (r: bool)
        ensures
            r == self.incremental.failed_core@.contains(lit),
    {
        contains_lit(&self.incremental.failed_core, lit)
    }
}

/// Whether `clause` contains `lit`.
pub(crate) fn contains_lit(clause: &[i32], lit: i32) -> (r: bool)
    ensures
        r <==> clause@.contains(lit),
{
    for &l in it: clause
        invariant
            forall|j: int| 0 <= j < it.index() ==> clause@[j] != lit,
    {
        proof { assert(l == clause@[it.index()]); }
        if l == lit {
            return true;
        }
    }
    false
}

impl Internal {
    /// Compute the failed-assumption core. Three cases:
    /// 1. an assumption false at decision level 0, that is, false by the clauses alone (core:
    ///    that one);
    /// 2. an assumption whose negation was decided, so its negation is also assumed (core: the
    ///    pair);
    /// 3. otherwise the false assumption at the lowest level (core: it, and every assumption
    ///    decision its falsification depends on, through the reasons).
    ///
    /// Cases 1 and 3 come with a derived clause, the negations of the core, as a proper LRUP step
    /// against the clauses of `steps`.
    pub(crate) fn analyze_failed(&self, assumptions: &[i32], Ghost(steps): Ghost<Seq<ProofStep>>) -> (r: FailedCore)
        requires
            self.analyze_failed_pre(assumptions@, steps),
        ensures
            failed_core_ok(r, assumptions@, steps),
    {
        proof {
            self.lemma_inv_trail_ok();
            lemma_asg_facts(&self.assignment);
        }
        let mut root: Option<i32> = None;
        let mut clashing: Option<i32> = None;
        let mut first: Option<i32> = None;
        let mut first_level = u32::MAX;
        let mut idx = 0usize;
        while idx < assumptions.len()
            invariant
                self.select_inv(assumptions@, root, clashing, first),
                self.cdcl_invariant(),
            decreases assumptions.len() - idx,
        {
            let a = assumptions[idx];
            idx += 1;
            proof {
                assert(assumptions@.contains(a));
                self.lemma_assumption_lit(assumptions@, a);
            }
            if self.assignment.value(a) < 0 {
                let v = a.unsigned_abs() as usize;
                let lvl = self.assignment.level_of(v);
                if lvl == 0 {
                    root = Some(a);
                    break;
                }
                if clashing.is_none() && is_decision(self.assignment.reason_of(v)) {
                    clashing = Some(a);
                } else if first.is_none() || lvl < first_level {
                    first = Some(a);
                    first_level = lvl;
                }
            }
        }
        let seed = match root {
            Some(a) => a,
            None => match clashing {
                Some(a) => {
                    proof { self.lemma_assumption_lit(assumptions@, a); }
                    if contains_lit(assumptions, -a) {
                        proof { let k = choose|k: int| 0 <= k < assumptions@.len() && assumptions@[k] == -a; }
                        return FailedCore::Clash(a);
                    }
                    return FailedCore::Unjustified;
                },
                None => match first {
                    Some(a) => a,
                    None => return FailedCore::Unjustified,
                },
            },
        };
        self.derive_core(seed, assumptions, Ghost(steps))
    }

    /// The core behind the false assumption `seed`: `seed` and every assumption decision the
    /// propagation of `-seed` depends on. Walks the trail down from `-seed`, marking the
    /// variables each reason needs, like conflict analysis does.
    fn derive_core(&self, seed: i32, assumptions: &[i32], Ghost(steps): Ghost<Seq<ProofStep>>) -> (r: FailedCore)
        requires
            self.analyze_failed_pre(assumptions@, steps),
            assumptions@.contains(seed),
            trail_view(&self.assignment).contains(-(seed as int)),
        ensures
            failed_core_ok(r, assumptions@, steps),
    {
        proof {
            self.lemma_inv_trail_ok();
            lemma_asg_facts(&self.assignment);
            self.lemma_assumption_lit(assumptions@, seed);
        }
        let trail = self.assignment.trail();
        let ghost (t, reasons) = (trail_view(&self.assignment), trail_reasons(&self.assignment));
        let ghost db = db_view(&self.clauses);
        // Where `-seed` is on the trail.
        let mut p0 = 0usize;
        while p0 < trail.len() && trail[p0] != -seed
            invariant
                seed != i32::MIN,
                p0 <= trail@.len(),
                view_clause(trail@) == t,
                forall|j: int| 0 <= j < p0 ==> #[trigger] t[j] != -(seed as int),
            decreases trail.len() - p0,
        {
            proof { assert(t[p0 as int] == trail@[p0 as int] as int); }
            p0 += 1;
        }
        if p0 == trail.len() {
            proof { let j = choose|j: int| 0 <= j < t.len() && t[j] == -(seed as int); }
            return FailedCore::Unjustified;
        }
        proof { assert(t[p0 as int] == trail@[p0 as int] as int); }
        let v0 = seed.unsigned_abs() as usize;
        let r0 = match self.assignment.reason_of(v0) {
            Reason::Clause(c) => c,
            Reason::Decision => return FailedCore::Unjustified,
        };
        proof { self.lemma_position_reason(p0 as int, r0); }
        let n = self.num_vars + 1;
        let mut marks: Vec<bool> = vec![false; n];
        let lit0 = trail[p0];
        // Mark the variables of the other literals of the reason of `-seed`.
        let len0 = self.clauses.clause_len(r0);
        let ghost no_marks = marks@;
        proof {
            assert forall|v: int| 0 <= v < n implies !#[trigger] no_marks[v] by {}
        }
        for k in 0..len0
            invariant
                self.mark_inv(r0 as int, lit0 as int, k as int, marks@, no_marks, n as int),
                len0 as int == db_view(&self.clauses)[r0 as int].lits.len(),
                forall|v: int| 0 <= v < n ==> !#[trigger] no_marks[v],
        {
            let m = self.clauses.lit(r0, k);
            proof { self.lemma_clause_lit(r0 as int, k as int); }
            if m != lit0 {
                marks.set(m.unsigned_abs() as usize, true);
            }
        }
        let mut core: Vec<i32> = vec![seed];
        let mut rev_reasons: Vec<usize> = Vec::new();
        let ghost mut x: Set<int> = Set::empty().insert(p0 as int);
        let ghost mut s: Set<int> = Set::empty().insert(p0 as int);
        let ghost mut rpos_rev: Seq<int> = Seq::empty();
        proof {
            assert(core@ =~= seq![seed]);
            assert(lit0 as int == -(seed as int));
            self.lemma_walk_start(p0 as int, r0 as int, seed, marks@, x, s, core@, assumptions@);
        }
        let mut i = p0;
        while i > 0
            invariant
                self.walk_inv(p0 as int, r0 as int, seed, i as int, marks@, x, s, rpos_rev, rev_reasons@, core@, assumptions@, steps),
                view_clause(trail@) == t,
                t == trail_view(&self.assignment),
                trail@.len() == t.len(),
                n == self.num_vars + 1,
            decreases i,
        {
            i -= 1;
            let lit = trail[i];
            proof {
                assert(t[i as int] == lit as int);
                lemma_asg_facts(&self.assignment);
            }
            let v = lit.unsigned_abs() as usize;
            if marks[v] {
                match self.assignment.reason_of(v) {
                    Reason::Decision => {
                        if !contains_lit(assumptions, lit) {
                            return FailedCore::Unjustified;
                        }
                        let ghost core0 = core@;
                        core.push(lit);
                        proof {
                            self.lemma_walk_decision(p0 as int, r0 as int, seed, i as int, marks@, x, s, rpos_rev, rev_reasons@, core0, core@, assumptions@, steps);
                            x = x.insert(i as int);
                            s = s.insert(i as int);
                        }
                    },
                    Reason::Clause(rc) => {
                        proof { self.lemma_position_reason(i as int, rc); }
                        let ghost marks0 = marks@;
                        let len = self.clauses.clause_len(rc);
                        for k in 0..len
                            invariant
                                self.mark_inv(rc as int, lit as int, k as int, marks@, marks0, n as int),
                                len as int == db_view(&self.clauses)[rc as int].lits.len(),
                        {
                            let m = self.clauses.lit(rc, k);
                            proof { self.lemma_clause_lit(rc as int, k as int); }
                            if m != lit {
                                marks.set(m.unsigned_abs() as usize, true);
                            }
                        }
                        let ghost rr0 = rev_reasons@;
                        rev_reasons.push(rc);
                        proof {
                            self.lemma_walk_propagation(p0 as int, r0 as int, seed, i as int, rc as int, marks0, marks@, x, s, rpos_rev, rr0, rev_reasons@, core@, assumptions@, steps);
                            x = x.insert(i as int);
                            rpos_rev = rpos_rev.push(i as int);
                        }
                    },
                }
            } else {
                proof { self.lemma_walk_skip(p0 as int, r0 as int, seed, i as int, marks@, x, s, rpos_rev, rev_reasons@, core@, assumptions@, steps); }
            }
        }
        // The ants: the reasons in trail order, then the reason of `-seed`.
        proof { self.lemma_walk_reasons(p0 as int, r0 as int, seed, marks@, x, s, rpos_rev, rev_reasons@, core@, assumptions@, steps); }
        let mut ants: Vec<i64> = Vec::new();
        let mut q = rev_reasons.len();
        while q > 0
            invariant
                q <= rev_reasons@.len(),
                db_wf(&self.clauses),
                forall|k: int| 0 <= k < rev_reasons@.len() ==> #[trigger] rev_reasons@[k] < db_view(&self.clauses).len()
                    && !db_view(&self.clauses)[rev_reasons@[k] as int].deleted,
                ants@.len() == rev_reasons@.len() - q,
                forall|k: int| 0 <= k < ants@.len() ==>
                    #[trigger] ants@[k] as int == db_view(&self.clauses)[rev_reasons@[rev_reasons@.len() - 1 - k] as int].id,
            decreases q,
        {
            q -= 1;
            ants.push(self.clauses.id(rev_reasons[q]));
        }
        ants.push(self.clauses.id(r0));
        let mut clause: Vec<i32> = Vec::new();
        for &l in it: &core
            invariant
                forall|j: int| 0 <= j < core@.len() ==> #[trigger] core@[j] != i32::MIN,
                clause@.len() == it.index(),
                forall|j: int| 0 <= j < it.index() ==> #[trigger] clause@[j] == -core@[j],
        {
            proof { assert(l == core@[it.index()]); }
            clause.push(-l);
        }
        proof { self.lemma_walk_done(p0 as int, r0 as int, seed, marks@, x, s, rpos_rev, rev_reasons@, core@, clause@, ants@, assumptions@, steps); }
        FailedCore::Derived { core, clause, ants }
    }
}

/// Whether `r` is a decision.
fn is_decision(r: Reason) -> (d: bool)
    ensures
        d == (r is Decision),
{
    match r {
        Reason::Decision => true,
        Reason::Clause(_) => false,
    }
}

/// What `analyze_failed` found.
pub(crate) enum FailedCore {
    /// The assumption is false because its negation, also assumed, was decided.
    Clash(i32),
    /// The core (assumptions) and `clause`, the negations of the core literals, a proper LRUP step
    /// with the ants `ants`.
    Derived { core: Vec<i32>, clause: Vec<i32>, ants: Vec<i64> },
    /// No core could be justified: a decision the falsification depends on is not an assumption.
    /// The search places assumptions before any other decision, so this does not happen.
    Unjustified,
}
} // verus!

verus! {
#[allow(unused_imports)]
use crate::proof::refutation::*;
#[allow(unused_imports)]
use crate::proof::closure::*;
#[allow(unused_imports)]
use crate::proof::consistency::*;
#[allow(unused_imports)]
use crate::proof::equisat::*;
#[allow(unused_imports)]
use crate::specs::proof_semantics::*;
#[allow(unused_imports)]
use crate::proof::rup::*;
#[allow(unused_imports)]
use crate::specs::satisfiability::*;
#[allow(unused_imports)]
use crate::tracer::*;
#[allow(unused_imports)]
use super::assignment::*;
#[allow(unused_imports)]
use super::clausedb::*;
#[allow(unused_imports)]
use super::search::*;
#[allow(unused_imports)]
use super::*;
} // verus!

verus! {
impl Internal {
    /// What `assume` guarantees, from `old`: the search is preserved (`preserved_from`), `lit` is
    /// appended to the assumptions, the failed core is that of `old`, and `|lit|` is a variable.
    pub(crate) open spec fn assumed_from(&self, old: &Internal, lit: i32) -> bool {
        &&& self.preserved_from(old)
        &&& self.incremental.assumptions@ == old.incremental.assumptions@.push(lit)
        &&& self.incremental.failed_core == old.incremental.failed_core
        &&& abs_lit(lit as int) <= self.num_vars
    }

    /// What `analyze_failed` needs: the invariant, a clause DB consistent with `steps` (whose IDs
    /// fit an `i64`), and assumptions that are literals of the variables.
    pub(crate) open spec fn analyze_failed_pre(&self, assumptions: Seq<i32>, steps: Seq<ProofStep>) -> bool {
        &&& self.cdcl_invariant()
        &&& consistent(db_view(&self.clauses), steps)
        &&& proof_clauses(steps).len() < i64::MAX
        &&& assumptions_ok(assumptions, self.num_vars as int)
    }

    /// While `analyze_failed` scans the assumptions: every candidate found is an assumption that
    /// is false.
    #[verifier::inline]
    pub(crate) open spec fn select_inv(&self, assumptions: Seq<i32>, root: Option<i32>, clashing: Option<i32>, first: Option<i32>) -> bool {
        &&& asg_wf(&self.assignment)
        &&& num_vars_view(&self.assignment) == self.num_vars + 1
        &&& assumptions_ok(assumptions, self.num_vars as int)
        &&& root matches Some(a) ==> assumptions.contains(a) && trail_view(&self.assignment).contains(-(a as int))
        &&& clashing matches Some(a) ==> assumptions.contains(a) && trail_view(&self.assignment).contains(-(a as int))
        &&& first matches Some(a) ==> assumptions.contains(a) && trail_view(&self.assignment).contains(-(a as int))
    }

    /// While the variables of clause `ci` other than `lit` are marked, from `marks0`, at `k`: marks
    /// only grow, and the variables of the first `k` literals other than `lit` are marked.
    #[verifier::inline]
    pub(crate) open spec fn mark_inv(&self, ci: int, lit: int, k: int, marks: Seq<bool>, marks0: Seq<bool>, n: int) -> bool {
        &&& self.parts_ok()
        &&& n == self.num_vars + 1
        &&& 0 <= ci < db_view(&self.clauses).len()
        &&& !db_view(&self.clauses)[ci].deleted
        &&& 0 <= k <= db_view(&self.clauses)[ci].lits.len()
        &&& marks.len() == n
        &&& marks0.len() == n
        &&& forall|v: int| 0 <= v < n && #[trigger] marks0[v] ==> marks[v]
        &&& forall|v: int| 0 <= v < n && #[trigger] marks[v] ==> marks0[v]
            || exists|q: int| 0 <= q < k && db_view(&self.clauses)[ci].lits[q] != lit && abs_lit(#[trigger] db_view(&self.clauses)[ci].lits[q]) == v
        &&& forall|q: int| 0 <= q < k && #[trigger] db_view(&self.clauses)[ci].lits[q] != lit ==>
            marks[abs_lit(db_view(&self.clauses)[ci].lits[q])]
    }

    /// The core walk, at `i` (positions from `i` on are done): positions in `x` are `p0` and done
    /// positions below it; `s` holds `p0` and the decisions of `x`; `rpos_rev` lists the
    /// propagations of `x` other than `p0`, decreasing, with their reasons in `rev_reasons`; the
    /// reasons of `p0` and of those propagations are accounted for (`met`); `core` is `seed`
    /// followed by the literals of the decisions of `x`, all assumptions.
    #[verifier::inline]
    pub(crate) open spec fn walk_inv(
        &self,
        p0: int,
        r0: int,
        seed: i32,
        i: int,
        marks: Seq<bool>,
        x: Set<int>,
        s: Set<int>,
        rpos_rev: Seq<int>,
        rev_reasons: Seq<usize>,
        core: Seq<i32>,
        assumptions: Seq<i32>,
        steps: Seq<ProofStep>,
    ) -> bool {
        let t = trail_view(&self.assignment);
        let reasons = trail_reasons(&self.assignment);
        let db = db_view(&self.clauses);
        &&& self.analyze_failed_pre(assumptions, steps)
        &&& self.trail_ok()
        &&& 0 <= i <= p0 < t.len()
        &&& t[p0] == -(seed as int)
        &&& seed != 0 && seed != i32::MIN
        &&& assumptions.contains(seed)
        &&& reasons[p0] == r0
        &&& reason_ok(t, reasons, db, p0)
        &&& marks.len() == self.num_vars + 1
        &&& x.contains(p0)
        &&& s.contains(p0)
        &&& s.subset_of(x)
        &&& forall|j: int| #[trigger] x.contains(j) ==> j == p0 || (i <= j < p0)
        &&& forall|j: int| #[trigger] s.contains(j) && j != p0 ==> reasons[j] == -1
        &&& forall|j: int| #[trigger] x.contains(j) && !s.contains(j) ==> reasons[j] != -1
        &&& forall|a: int, b: int| 0 <= a < b < rpos_rev.len() ==> #[trigger] rpos_rev[a] > #[trigger] rpos_rev[b]
        &&& forall|r: int| #[trigger] rpos_rev.contains(r) <==> (x.contains(r) && !s.contains(r))
        &&& rev_reasons.len() == rpos_rev.len()
        &&& forall|q: int| 0 <= q < rpos_rev.len() ==> #[trigger] rev_reasons[q] as int == reasons[rpos_rev[q]]
        &&& forall|q: int| 0 <= q < rev_reasons.len() ==> !db[#[trigger] rev_reasons[q] as int].deleted
        &&& met(t, reasons, db, x, marks, i, p0)
        &&& forall|j: int| #[trigger] x.contains(j) && !s.contains(j) ==> met(t, reasons, db, x, marks, i, j)
        &&& core.len() >= 1
        &&& core[0] == seed
        &&& forall|k: int| 0 <= k < core.len() ==> assumptions.contains(#[trigger] core[k])
        &&& core_tracks(t, s, p0, core)
    }
}

/// What a core found by `analyze_failed` guarantees: a clash is two complementary assumptions; a
/// derived core is a nonempty list of assumptions whose negations, `clause`, are a proper LRUP
/// step against the clauses of `steps` whose ants are all live.
pub(crate) open spec fn failed_core_ok(r: FailedCore, assumptions: Seq<i32>, steps: Seq<ProofStep>) -> bool {
    match r {
        FailedCore::Clash(a) => {
            &&& assumptions.contains(a)
            &&& a != 0
            &&& a != i32::MIN
            &&& exists|k: int| 0 <= k < assumptions.len() && #[trigger] assumptions[k] as int == -(a as int)
        },
        FailedCore::Derived { core, clause, ants } => {
            &&& core@.len() >= 1
            &&& forall|k: int| 0 <= k < core@.len() ==> assumptions.contains(#[trigger] core@[k])
            &&& clause@.len() == core@.len()
            &&& forall|k: int| 0 <= k < core@.len() ==> #[trigger] clause@[k] == -core@[k]
            &&& proper_lrup_step(proof_clauses(steps), view_clause(clause@), ants@)
            &&& all_live(steps, ants@)
        },
        FailedCore::Unjustified => true,
    }
}

/// The trail `t` with position `p0` replaced by `seed` and everything after it dropped: `seed` is
/// then an assumption at `p0`, as if decided there.
pub(crate) open spec fn seeded(t: Seq<int>, p0: int, seed: int) -> Seq<int> {
    t.take(p0).push(seed)
}

/// The reasons of `seeded`: those of the positions before `p0`, and a decision at `p0`.
pub(crate) open spec fn seeded_reasons(reasons: Seq<int>, p0: int) -> Seq<int> {
    reasons.take(p0).push(-1)
}

/// Position `j` has its reason's literals accounted for: each literal other than `t[j]` is false
/// by an earlier position that is in `x`, or below `i` with its variable marked.
pub(crate) open spec fn met(t: Seq<int>, reasons: Seq<int>, db: Seq<ClauseEntry>, x: Set<int>, marks: Seq<bool>, i: int, j: int) -> bool {
    forall|m: int| #[trigger] db[reasons[j]].lits.contains(m) && m != t[j] ==>
        exists|q: int| 0 <= q < j && #[trigger] t[q] == -m && (x.contains(q) || (q < i && marks[abs_lit(m)]))
}

/// Every literal of `core` from index 1 on is the trail literal of a position of `s` other than
/// `p0`, and every such position's literal is in `core`.
pub(crate) open spec fn core_tracks(t: Seq<int>, s: Set<int>, p0: int, core: Seq<i32>) -> bool {
    &&& forall|j: int| #[trigger] s.contains(j) && j != p0 ==> core.contains(t[j] as i32)
    &&& forall|k: int| 1 <= k < core.len() ==> decided_in(t, s, p0, #[trigger] core[k])
}

/// `c` is the trail literal of a position of `s` other than `p0`.
pub(crate) open spec fn decided_in(t: Seq<int>, s: Set<int>, p0: int, c: i32) -> bool {
    exists|j: int| #[trigger] s.contains(j) && j != p0 && c as int == t[j]
}
} // verus!

// The lemmas for this file are in `src/proof/internal/assume.rs`.
#[allow(unused_imports)]
pub(crate) use crate::proof::internal::assume::*;
