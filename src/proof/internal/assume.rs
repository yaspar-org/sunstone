// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Lemmas for `src/internal/assume.rs`.

use vstd::prelude::*;

verus! {

#[allow(unused_imports)]
use crate::internal::*;
#[allow(unused_imports)]
use crate::internal::assume::*;
#[allow(unused_imports)]
use crate::internal::incremental::IncrementalState;
#[allow(unused_imports)]
use crate::internal::{Internal, Reason};
#[allow(unused_imports)]
use crate::proof_log::ProofStep;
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
use crate::internal::assignment::*;
#[allow(unused_imports)]
use crate::internal::clausedb::*;
#[allow(unused_imports)]
use crate::internal::search::*;

/// Seeding a sound trail with the negation of the literal at `p0` keeps it sound.
pub(crate) proof fn lemma_seeded_sound(t: Seq<int>, reasons: Seq<int>, db: Seq<ClauseEntry>, p0: int, seed: int)
    requires
        trail_sound(t, reasons, db),
        0 <= p0 < t.len(),
        t[p0] == -seed,
    ensures
        trail_sound(seeded(t, p0, seed), seeded_reasons(reasons, p0), db),
{
    let t2 = seeded(t, p0, seed);
    let r2 = seeded_reasons(reasons, p0);
    assert forall|j: int| 0 <= j < p0 implies #[trigger] t2[j] == t[j] && r2[j] == reasons[j] by {}
    assert(t2[p0] == seed && r2[p0] == -1);
    assert forall|j: int| 0 <= j < t2.len() implies #[trigger] t2[j] != 0 by {
        if j < p0 {
            assert(t2[j] == t[j]);
        }
    }
    assert forall|a: int, b: int| 0 <= a < t2.len() && 0 <= b < t2.len() && a != b implies
        #[trigger] t2[a] != (#[trigger] t2[b]) && t2[a] != -t2[b] by {
        if a < p0 && b < p0 {
            assert(t2[a] == t[a] && t2[b] == t[b]);
        } else if a < p0 {
            assert(t2[a] == t[a]);
            assert(t[a] != t[p0] && t[a] != -t[p0]);
        } else {
            assert(t2[b] == t[b]);
            assert(t[b] != t[p0] && t[b] != -t[p0]);
        }
    }
    assert forall|j: int| 0 <= j < t2.len() implies #[trigger] r2[j] == -1 || reason_ok(t2, r2, db, j) by {
        if j < p0 && reasons[j] != -1 {
            assert(reason_ok(t, reasons, db, j));
            assert forall|l: int| db[r2[j]].lits.contains(l) && l != t2[j] implies
                exists|q: int| 0 <= q < j && #[trigger] t2[q] == -l by {
                let q = choose|q: int| 0 <= q < j && #[trigger] t[q] == -l;
                assert(t2[q] == t[q]);
            }
        }
    }
}

/// The reverse of a decreasing list of the positions of `x` outside `s` is increasing, with the
/// same positions.
pub(crate) proof fn lemma_reversed_positions(rpos_rev: Seq<int>, x: Set<int>, s: Set<int>)
    requires
        forall|a: int, b: int| 0 <= a < b < rpos_rev.len() ==> #[trigger] rpos_rev[a] > #[trigger] rpos_rev[b],
        forall|r: int| #[trigger] rpos_rev.contains(r) <==> (x.contains(r) && !s.contains(r)),
    ensures
        strictly_inc(rpos_rev.reverse()),
        forall|r: int| #[trigger] rpos_rev.reverse().contains(r) <==> (x.contains(r) && !s.contains(r)),
{
    let rpos = rpos_rev.reverse();
    let n = rpos_rev.len() as int;
    assert forall|a: int, b: int| 0 <= a < b < rpos.len() implies rpos[a] < rpos[b] by {
        assert(rpos[a] == rpos_rev[n - 1 - a]);
        assert(rpos[b] == rpos_rev[n - 1 - b]);
    }
    assert forall|r: int| #[trigger] rpos.contains(r) <==> (x.contains(r) && !s.contains(r)) by {
        if rpos.contains(r) {
            let k = choose|k: int| 0 <= k < rpos.len() && rpos[k] == r;
            assert(rpos_rev[n - 1 - k] == r);
            assert(rpos_rev.contains(r));
        }
        if x.contains(r) && !s.contains(r) {
            assert(rpos_rev.contains(r));
            let k = choose|k: int| 0 <= k < n && rpos_rev[k] == r;
            assert(rpos[n - 1 - k] == r);
        }
    }
}

/// The ants built from the reversed reasons are the closure's ants on the seeded trail.
pub(crate) proof fn lemma_seeded_ants(
    db: Seq<ClauseEntry>,
    reasons: Seq<int>,
    p0: int,
    r0: int,
    rpos_rev: Seq<int>,
    rev_reasons: Seq<usize>,
    ants: Seq<i64>,
)
    requires
        rev_reasons.len() == rpos_rev.len(),
        forall|q: int| 0 <= q < rpos_rev.len() ==> #[trigger] rev_reasons[q] as int == reasons[rpos_rev[q]],
        forall|q: int| 0 <= q < rpos_rev.len() ==> 0 <= #[trigger] rpos_rev[q] < p0,
        p0 < reasons.len(),
        ants.len() == rev_reasons.len() + 1,
        forall|k: int| 0 <= k < rev_reasons.len() ==>
            #[trigger] ants[k] as int == db[rev_reasons[rev_reasons.len() - 1 - k] as int].id,
        ants[rev_reasons.len() as int] as int == db[r0].id,
        forall|k: int| 0 <= k < rev_reasons.len() ==> 0 <= #[trigger] rev_reasons[k] < db.len(),
        0 <= r0 < db.len(),
        forall|ci: int| 0 <= ci < db.len() ==> i64::MIN <= #[trigger] db[ci].id <= i64::MAX,
    ensures
        ants == closure_ants(db, seeded_reasons(reasons, p0), r0, rpos_rev.reverse()),
{
    let rpos = rpos_rev.reverse();
    let r2 = seeded_reasons(reasons, p0);
    let n = rev_reasons.len() as int;
    let ca = closure_ants(db, r2, r0, rpos);
    assert forall|k: int| 0 <= k < ants.len() implies ants[k] == ca[k] by {
        if k < n {
            assert(rpos[k] == rpos_rev[n - 1 - k]);
            assert(0 <= rpos_rev[n - 1 - k] < p0);
            assert(r2[rpos[k]] == reasons[rpos[k]]);
            assert(rev_reasons[n - 1 - k] as int == reasons[rpos_rev[n - 1 - k]]);
        }
    }
    assert(ants =~= ca);
}

impl Internal {
    /// An assumption is a literal of the variables, and can be negated.
    pub(crate) proof fn lemma_assumption_lit(&self, assumptions: Seq<i32>, a: i32)
        requires
            assumptions_ok(assumptions, self.num_vars as int),
            assumptions.contains(a),
        ensures
            a != 0,
            a != i32::MIN,
            abs_lit(a as int) <= self.num_vars,
    {
        let k = choose|k: int| 0 <= k < assumptions.len() && assumptions[k] == a;
        assert(lit_ok(assumptions[k] as int, self.num_vars as int));
    }

    /// The reason of the variable at position `i`, as `reason_of` returns it, is the trail's, and
    /// a propagation's reason is accounted for by `reason_ok`.
    pub(crate) proof fn lemma_position_reason(&self, i: int, rc: usize)
        requires
            self.cdcl_invariant(),
            self.trail_ok(),
            0 <= i < trail_view(&self.assignment).len(),
            reason_view(&self.assignment, abs_lit(trail_view(&self.assignment)[i])) == Reason::Clause(rc),
        ensures
            trail_reasons(&self.assignment)[i] == rc as int,
            reason_ok(trail_view(&self.assignment), trail_reasons(&self.assignment), db_view(&self.clauses), i),
            rc < db_view(&self.clauses).len(),
    {
        assert(trail_reasons(&self.assignment)[i] == reason_index(Reason::Clause(rc)));
        assert(trail_reasons(&self.assignment)[i] != -1);
    }

    /// The walk starts with `p0` alone, its reason's variables marked.
    pub(crate) proof fn lemma_walk_start(&self, p0: int, r0: int, seed: i32, marks: Seq<bool>, x: Set<int>, s: Set<int>, core: Seq<i32>, assumptions: Seq<i32>)
        requires
            self.cdcl_invariant(),
            self.trail_ok(),
            0 <= p0 < trail_view(&self.assignment).len(),
            trail_view(&self.assignment)[p0] == -(seed as int),
            trail_reasons(&self.assignment)[p0] == r0,
            reason_ok(trail_view(&self.assignment), trail_reasons(&self.assignment), db_view(&self.clauses), p0),
            marks.len() == self.num_vars + 1,
            forall|q: int| 0 <= q < db_view(&self.clauses)[r0].lits.len() && #[trigger] db_view(&self.clauses)[r0].lits[q] != -(seed as int) ==>
                marks[abs_lit(db_view(&self.clauses)[r0].lits[q])],
            x == Set::<int>::empty().insert(p0),
            s == Set::<int>::empty().insert(p0),
            core == seq![seed],
        ensures
            met(trail_view(&self.assignment), trail_reasons(&self.assignment), db_view(&self.clauses), x, marks, p0, p0),
            core_tracks(trail_view(&self.assignment), s, p0, core),
    {
        let t = trail_view(&self.assignment);
        let reasons = trail_reasons(&self.assignment);
        let db = db_view(&self.clauses);
        assert forall|m: int| #[trigger] db[reasons[p0]].lits.contains(m) && m != t[p0] implies
            exists|q: int| 0 <= q < p0 && #[trigger] t[q] == -m && (x.contains(q) || (q < p0 && marks[abs_lit(m)])) by {
            let q = choose|q: int| 0 <= q < p0 && #[trigger] t[q] == -m;
            let k = choose|k: int| 0 <= k < db[r0].lits.len() && db[r0].lits[k] == m;
            assert(abs_lit(-m) == abs_lit(m));
        }
    }

    /// An unmarked position at `i` is in no requirement: skipping it keeps the walk.
    pub(crate) proof fn lemma_walk_skip(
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
    )
        requires
            self.walk_inv(p0, r0, seed, i + 1, marks, x, s, rpos_rev, rev_reasons, core, assumptions, steps),
            0 <= i,
            !marks[abs_lit(trail_view(&self.assignment)[i])],
        ensures
            self.walk_inv(p0, r0, seed, i, marks, x, s, rpos_rev, rev_reasons, core, assumptions, steps),
    {
        let t = trail_view(&self.assignment);
        let reasons = trail_reasons(&self.assignment);
        let db = db_view(&self.clauses);
        assert forall|j: int| j == p0 || (#[trigger] x.contains(j) && !s.contains(j)) implies met(t, reasons, db, x, marks, i, j) by {
            assert(met(t, reasons, db, x, marks, i + 1, j));
            assert forall|m: int| #[trigger] db[reasons[j]].lits.contains(m) && m != t[j] implies
                exists|q: int| 0 <= q < j && #[trigger] t[q] == -m && (x.contains(q) || (q < i && marks[abs_lit(m)])) by {
                let q = choose|q: int| 0 <= q < j && #[trigger] t[q] == -m && (x.contains(q) || (q < i + 1 && marks[abs_lit(m)]));
                if !x.contains(q) && q == i {
                    assert(abs_lit(t[i]) == abs_lit(m));
                }
            }
        }
    }

    /// A marked decision at `i` joins `x` and `s`, and its literal the core.
    pub(crate) proof fn lemma_walk_decision(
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
        core0: Seq<i32>,
        core: Seq<i32>,
        assumptions: Seq<i32>,
        steps: Seq<ProofStep>,
    )
        requires
            self.walk_inv(p0, r0, seed, i + 1, marks, x, s, rpos_rev, rev_reasons, core0, assumptions, steps),
            0 <= i,
            trail_reasons(&self.assignment)[i] == -1,
            assumptions.contains(trail_view(&self.assignment)[i] as i32),
            core == core0.push(trail_view(&self.assignment)[i] as i32),
        ensures
            self.walk_inv(p0, r0, seed, i, marks, x.insert(i), s.insert(i), rpos_rev, rev_reasons, core, assumptions, steps),
    {
        let t = trail_view(&self.assignment);
        let reasons = trail_reasons(&self.assignment);
        let db = db_view(&self.clauses);
        let x1 = x.insert(i);
        let s1 = s.insert(i);
        assert(!x.contains(i));
        assert forall|r: int| #[trigger] rpos_rev.contains(r) <==> (x1.contains(r) && !s1.contains(r)) by {
            if rpos_rev.contains(r) {
                assert(r != i);
            }
        }
        assert forall|j: int| j == p0 || (#[trigger] x1.contains(j) && !s1.contains(j)) implies met(t, reasons, db, x1, marks, i, j) by {
            assert(j == p0 || (x.contains(j) && !s.contains(j)));
            assert(met(t, reasons, db, x, marks, i + 1, j));
            assert forall|m: int| #[trigger] db[reasons[j]].lits.contains(m) && m != t[j] implies
                exists|q: int| 0 <= q < j && #[trigger] t[q] == -m && (x1.contains(q) || (q < i && marks[abs_lit(m)])) by {
                let q = choose|q: int| 0 <= q < j && #[trigger] t[q] == -m && (x.contains(q) || (q < i + 1 && marks[abs_lit(m)]));
            }
        }
        assert forall|k: int| 0 <= k < core.len() implies assumptions.contains(#[trigger] core[k]) by {
            if k < core0.len() {
                assert(core[k] == core0[k]);
            }
        }
        assert forall|j: int| #[trigger] s1.contains(j) && j != p0 implies core.contains(t[j] as i32) by {
            if j == i {
                assert(core[core0.len() as int] == t[i] as i32);
            } else {
                assert(core0.contains(t[j] as i32));
                let k = choose|k: int| 0 <= k < core0.len() && core0[k] == t[j] as i32;
                assert(core[k] == core0[k]);
            }
        }
        assert forall|k: int| 1 <= k < core.len() implies decided_in(t, s1, p0, #[trigger] core[k]) by {
            if k < core0.len() {
                assert(core[k] == core0[k]);
                assert(decided_in(t, s, p0, core0[k]));
                let j = choose|j: int| #[trigger] s.contains(j) && j != p0 && core0[k] as int == t[j];
                assert(s1.contains(j));
            } else {
                assert(core[k] == t[i] as i32);
                lemma_asg_facts(&self.assignment);
                assert(i32::MIN < t[i] <= i32::MAX);
                assert(s1.contains(i));
            }
        }
    }

    /// A marked propagation at `i`, its reason's variables now marked, joins `x` and the resolved
    /// positions.
    pub(crate) proof fn lemma_walk_propagation(
        &self,
        p0: int,
        r0: int,
        seed: i32,
        i: int,
        rc: int,
        marks0: Seq<bool>,
        marks: Seq<bool>,
        x: Set<int>,
        s: Set<int>,
        rpos_rev: Seq<int>,
        rr0: Seq<usize>,
        rev_reasons: Seq<usize>,
        core: Seq<i32>,
        assumptions: Seq<i32>,
        steps: Seq<ProofStep>,
    )
        requires
            self.walk_inv(p0, r0, seed, i + 1, marks0, x, s, rpos_rev, rr0, core, assumptions, steps),
            0 <= i,
            marks0[abs_lit(trail_view(&self.assignment)[i])],
            trail_reasons(&self.assignment)[i] == rc,
            reason_ok(trail_view(&self.assignment), trail_reasons(&self.assignment), db_view(&self.clauses), i),
            marks.len() == marks0.len(),
            forall|v: int| 0 <= v < marks0.len() && #[trigger] marks0[v] ==> marks[v],
            forall|q: int| 0 <= q < db_view(&self.clauses)[rc].lits.len()
                && #[trigger] db_view(&self.clauses)[rc].lits[q] != trail_view(&self.assignment)[i] ==>
                marks[abs_lit(db_view(&self.clauses)[rc].lits[q])],
            rev_reasons == rr0.push(rc as usize),
        ensures
            self.walk_inv(p0, r0, seed, i, marks, x.insert(i), s, rpos_rev.push(i), rev_reasons, core, assumptions, steps),
    {
        let t = trail_view(&self.assignment);
        let reasons = trail_reasons(&self.assignment);
        let db = db_view(&self.clauses);
        let x1 = x.insert(i);
        let rp1 = rpos_rev.push(i);
        assert(!x.contains(i));
        assert(!s.contains(i));
        assert forall|a: int, b: int| 0 <= a < b < rp1.len() implies #[trigger] rp1[a] > #[trigger] rp1[b] by {
            if b == rpos_rev.len() {
                assert(rpos_rev.contains(rpos_rev[a]));
                assert(x.contains(rpos_rev[a]));
            }
        }
        assert forall|r: int| #[trigger] rp1.contains(r) <==> (x1.contains(r) && !s.contains(r)) by {
            if rp1.contains(r) && r != i {
                let k = choose|k: int| 0 <= k < rp1.len() && rp1[k] == r;
                assert(k < rpos_rev.len());
                assert(rpos_rev.contains(r));
            }
            if x1.contains(r) && !s.contains(r) {
                if r == i {
                    assert(rp1[rpos_rev.len() as int] == i);
                } else {
                    assert(rpos_rev.contains(r));
                    let k = choose|k: int| 0 <= k < rpos_rev.len() && rpos_rev[k] == r;
                    assert(rp1[k] == r);
                }
            }
        }
        assert forall|q: int| 0 <= q < rp1.len() implies #[trigger] rev_reasons[q] as int == reasons[rp1[q]] by {
            if q < rpos_rev.len() {
                assert(rev_reasons[q] == rr0[q]);
            }
        }
        // Earlier requirements, and the new one for `i`.
        assert forall|j: int| j == p0 || (#[trigger] x1.contains(j) && !s.contains(j)) implies met(t, reasons, db, x1, marks, i, j) by {
            if j == i {
                assert forall|m: int| #[trigger] db[reasons[j]].lits.contains(m) && m != t[j] implies
                    exists|q: int| 0 <= q < j && #[trigger] t[q] == -m && (x1.contains(q) || (q < i && marks[abs_lit(m)])) by {
                    let q = choose|q: int| 0 <= q < i && #[trigger] t[q] == -m;
                    let k = choose|k: int| 0 <= k < db[rc].lits.len() && db[rc].lits[k] == m;
                }
            } else {
                assert(met(t, reasons, db, x, marks0, i + 1, j));
                assert forall|m: int| #[trigger] db[reasons[j]].lits.contains(m) && m != t[j] implies
                    exists|q: int| 0 <= q < j && #[trigger] t[q] == -m && (x1.contains(q) || (q < i && marks[abs_lit(m)])) by {
                    let q = choose|q: int| 0 <= q < j && #[trigger] t[q] == -m && (x.contains(q) || (q < i + 1 && marks0[abs_lit(m)]));
                    if !x.contains(q) && q < i {
                        assert(abs_lit(m) < marks0.len()) by {
                            assert(abs_lit(t[q]) < num_vars_view(&self.assignment));
                            lemma_asg_facts(&self.assignment);
                        }
                    }
                }
            }
        }
    }

    /// The resolved positions' reasons are clauses of the DB that justify them.
    pub(crate) proof fn lemma_walk_reasons(
        &self,
        p0: int,
        r0: int,
        seed: i32,
        marks: Seq<bool>,
        x: Set<int>,
        s: Set<int>,
        rpos_rev: Seq<int>,
        rev_reasons: Seq<usize>,
        core: Seq<i32>,
        assumptions: Seq<i32>,
        steps: Seq<ProofStep>,
    )
        requires
            self.walk_inv(p0, r0, seed, 0, marks, x, s, rpos_rev, rev_reasons, core, assumptions, steps),
        ensures
            forall|k: int| 0 <= k < rev_reasons.len() ==> #[trigger] rev_reasons[k] < db_view(&self.clauses).len(),
            forall|k: int| 0 <= k < rpos_rev.len() ==> reason_ok(trail_view(&self.assignment), trail_reasons(&self.assignment),
                db_view(&self.clauses), #[trigger] rpos_rev[k]),
            forall|k: int| 0 <= k < rpos_rev.len() ==> 0 <= #[trigger] rpos_rev[k] < p0,
            forall|ci: int| 0 <= ci < db_view(&self.clauses).len() ==> 1 <= #[trigger] db_view(&self.clauses)[ci].id < i64::MAX,
    {
        let t = trail_view(&self.assignment);
        let reasons = trail_reasons(&self.assignment);
        let db = db_view(&self.clauses);
        assert forall|k: int| 0 <= k < rpos_rev.len() implies reason_ok(t, reasons, db, #[trigger] rpos_rev[k]) by {
            let r = rpos_rev[k];
            assert(rpos_rev.contains(r));
            assert(x.contains(r) && !s.contains(r));
            assert(reasons[r] != -1);
            assert(r < p0);
            assert(trail_sound(t, reasons, db));
        }
        assert forall|k: int| 0 <= k < rev_reasons.len() implies #[trigger] rev_reasons[k] < db.len() by {
            assert(reason_ok(t, reasons, db, rpos_rev[k]));
        }
        assert forall|k: int| 0 <= k < rpos_rev.len() implies 0 <= #[trigger] rpos_rev[k] < p0 by {
            assert(rpos_rev.contains(rpos_rev[k]));
        }
        assert forall|ci: int| 0 <= ci < db.len() implies 1 <= #[trigger] db[ci].id < i64::MAX by {
            assert(consistent(db, steps));
        }
    }

    /// At the end of the walk, the derived clause is a proper LRUP step of the seeded trail's
    /// closure, whose ants are live clauses.
    pub(crate) proof fn lemma_walk_done(
        &self,
        p0: int,
        r0: int,
        seed: i32,
        marks: Seq<bool>,
        x: Set<int>,
        s: Set<int>,
        rpos_rev: Seq<int>,
        rev_reasons: Seq<usize>,
        core: Seq<i32>,
        clause: Seq<i32>,
        ants: Seq<i64>,
        assumptions: Seq<i32>,
        steps: Seq<ProofStep>,
    )
        requires
            self.walk_inv(p0, r0, seed, 0, marks, x, s, rpos_rev, rev_reasons, core, assumptions, steps),
            ants.len() == rev_reasons.len() + 1,
            forall|k: int| 0 <= k < rev_reasons.len() ==>
                #[trigger] ants[k] as int == db_view(&self.clauses)[rev_reasons[rev_reasons.len() - 1 - k] as int].id,
            ants[rev_reasons.len() as int] as int == db_view(&self.clauses)[r0].id,
            clause.len() == core.len(),
            forall|k: int| 0 <= k < core.len() ==> #[trigger] clause[k] == -core[k],
        ensures
            proper_lrup_step(proof_clauses(steps), view_clause(clause), ants),
            all_live(steps, ants),
    {
        self.lemma_walk_rup(p0, r0, seed, marks, x, s, rpos_rev, rev_reasons, core, clause, ants, assumptions, steps);
        self.lemma_walk_live(p0, r0, seed, marks, x, s, rpos_rev, rev_reasons, core, clause, ants, assumptions, steps);
    }

    /// The walk's clause and ants are a proper LRUP step.
    pub(crate) proof fn lemma_walk_rup(
        &self,
        p0: int,
        r0: int,
        seed: i32,
        marks: Seq<bool>,
        x: Set<int>,
        s: Set<int>,
        rpos_rev: Seq<int>,
        rev_reasons: Seq<usize>,
        core: Seq<i32>,
        clause: Seq<i32>,
        ants: Seq<i64>,
        assumptions: Seq<i32>,
        steps: Seq<ProofStep>,
    )
        requires
            self.walk_inv(p0, r0, seed, 0, marks, x, s, rpos_rev, rev_reasons, core, assumptions, steps),
            ants.len() == rev_reasons.len() + 1,
            forall|k: int| 0 <= k < rev_reasons.len() ==>
                #[trigger] ants[k] as int == db_view(&self.clauses)[rev_reasons[rev_reasons.len() - 1 - k] as int].id,
            ants[rev_reasons.len() as int] as int == db_view(&self.clauses)[r0].id,
            clause.len() == core.len(),
            forall|k: int| 0 <= k < core.len() ==> #[trigger] clause[k] == -core[k],
        ensures
            proper_lrup_step(proof_clauses(steps), view_clause(clause), ants),
    {
        let t = trail_view(&self.assignment);
        let reasons = trail_reasons(&self.assignment);
        let db = db_view(&self.clauses);
        let t2 = seeded(t, p0, seed as int);
        let r2 = seeded_reasons(reasons, p0);
        let rpos = rpos_rev.reverse();
        let c = view_clause(clause);
        lemma_asg_facts(&self.assignment);
        self.lemma_walk_reasons(p0, r0, seed, marks, x, s, rpos_rev, rev_reasons, core, assumptions, steps);
        lemma_seeded_sound(t, reasons, db, p0, seed as int);
        self.lemma_seeded_closed(p0, r0, seed, marks, x, s, rpos_rev, rev_reasons, core, assumptions, steps);
        lemma_reversed_positions(rpos_rev, x, s);
        self.lemma_seeded_learns(p0, r0, seed, marks, x, s, rpos_rev, rev_reasons, core, clause, assumptions, steps);
        lemma_seeded_ants(db, reasons, p0, r0, rpos_rev, rev_reasons, ants);
        lemma_closure_rup(steps, db, t2, r2, r0, s, x, rpos, c, ants);
    }

    /// The walk's ants are live clauses.
    pub(crate) proof fn lemma_walk_live(
        &self,
        p0: int,
        r0: int,
        seed: i32,
        marks: Seq<bool>,
        x: Set<int>,
        s: Set<int>,
        rpos_rev: Seq<int>,
        rev_reasons: Seq<usize>,
        core: Seq<i32>,
        clause: Seq<i32>,
        ants: Seq<i64>,
        assumptions: Seq<i32>,
        steps: Seq<ProofStep>,
    )
        requires
            self.walk_inv(p0, r0, seed, 0, marks, x, s, rpos_rev, rev_reasons, core, assumptions, steps),
            ants.len() == rev_reasons.len() + 1,
            forall|k: int| 0 <= k < rev_reasons.len() ==>
                #[trigger] ants[k] as int == db_view(&self.clauses)[rev_reasons[rev_reasons.len() - 1 - k] as int].id,
            ants[rev_reasons.len() as int] as int == db_view(&self.clauses)[r0].id,
            clause.len() == core.len(),
            forall|k: int| 0 <= k < core.len() ==> #[trigger] clause[k] == -core[k],
        ensures
            all_live(steps, ants),
    {
        let t = trail_view(&self.assignment);
        let reasons = trail_reasons(&self.assignment);
        let db = db_view(&self.clauses);
        self.lemma_walk_reasons(p0, r0, seed, marks, x, s, rpos_rev, rev_reasons, core, assumptions, steps);
        assert forall|m: int| 0 <= m < ants.len() implies exists|ci: int| 0 <= ci < db.len() && !(#[trigger] db[ci]).deleted
            && #[trigger] ants[m] == db[ci].id as i64 by {
            let n = rev_reasons.len() as int;
            if m < n {
                let r = rpos_rev[n - 1 - m];
                assert(reason_ok(t, reasons, db, r));
                assert(rev_reasons[n - 1 - m] as int == reasons[r]);
                assert(ants[m] == db[reasons[r]].id as i64);
            } else {
                assert(ants[m] == db[r0].id as i64);
            }
        }
        crate::internal::search::lemma_db_ants_live(db, steps, ants);
    }

    /// The closure of the walk, on the seeded trail: conflict the reason of `-seed`.
    pub(crate) proof fn lemma_seeded_closed(
        &self,
        p0: int,
        r0: int,
        seed: i32,
        marks: Seq<bool>,
        x: Set<int>,
        s: Set<int>,
        rpos_rev: Seq<int>,
        rev_reasons: Seq<usize>,
        core: Seq<i32>,
        assumptions: Seq<i32>,
        steps: Seq<ProofStep>,
    )
        requires
            self.walk_inv(p0, r0, seed, 0, marks, x, s, rpos_rev, rev_reasons, core, assumptions, steps),
        ensures
            closed(
                seeded(trail_view(&self.assignment), p0, seed as int),
                seeded_reasons(trail_reasons(&self.assignment), p0),
                db_view(&self.clauses),
                r0,
                s,
                x,
            ),
    {
        let t = trail_view(&self.assignment);
        let reasons = trail_reasons(&self.assignment);
        let db = db_view(&self.clauses);
        let t2 = seeded(t, p0, seed as int);
        let r2 = seeded_reasons(reasons, p0);
        assert forall|j: int| 0 <= j < p0 implies #[trigger] t2[j] == t[j] && r2[j] == reasons[j] by {}
        assert(t2[p0] == seed as int);
        assert forall|j: int| #[trigger] x.contains(j) implies 0 <= j < t2.len() by {}
        assert forall|m: int| #[trigger] db[r0].lits.contains(m) implies covered(t2, x, t2.len() as int, m) by {
            if m == t[p0] {
                assert(x.contains(p0) && m == -t2[p0]);
            } else {
                assert(met(t, reasons, db, x, marks, 0, p0));
                let q = choose|q: int| 0 <= q < p0 && #[trigger] t[q] == -m && (x.contains(q) || (q < 0 && marks[abs_lit(m)]));
                assert(t2[q] == t[q]);
            }
        }
        assert forall|j: int| #[trigger] x.contains(j) && !s.contains(j) implies just_ok(t2, r2, db, x, j) by {
            assert(j != p0);
            assert(r2[j] == reasons[j]);
            assert(reasons[j] != -1);
            assert(trail_sound(t, reasons, db));
            assert(reason_ok(t, reasons, db, j));
            assert(met(t, reasons, db, x, marks, 0, j));
            assert(t2[j] == t[j]);
            assert forall|m: int| #[trigger] db[r2[j]].lits.contains(m) && m != t2[j] implies covered(t2, x, j, m) by {
                let q = choose|q: int| 0 <= q < j && #[trigger] t[q] == -m && (x.contains(q) || (q < 0 && marks[abs_lit(m)]));
                assert(t2[q] == t[q]);
            }
        }
    }

    /// The derived clause is the negation of the seeded trail at `s`.
    pub(crate) proof fn lemma_seeded_learns(
        &self,
        p0: int,
        r0: int,
        seed: i32,
        marks: Seq<bool>,
        x: Set<int>,
        s: Set<int>,
        rpos_rev: Seq<int>,
        rev_reasons: Seq<usize>,
        core: Seq<i32>,
        clause: Seq<i32>,
        assumptions: Seq<i32>,
        steps: Seq<ProofStep>,
    )
        requires
            self.walk_inv(p0, r0, seed, 0, marks, x, s, rpos_rev, rev_reasons, core, assumptions, steps),
            clause.len() == core.len(),
            forall|k: int| 0 <= k < core.len() ==> #[trigger] clause[k] == -core[k],
        ensures
            learns_exactly(seeded(trail_view(&self.assignment), p0, seed as int), s, view_clause(clause)),
    {
        let t = trail_view(&self.assignment);
        let t2 = seeded(t, p0, seed as int);
        let c = view_clause(clause);
        lemma_asg_facts(&self.assignment);
        assert forall|j: int| 0 <= j < p0 implies #[trigger] t2[j] == t[j] by {}
        assert(t2[p0] == seed as int);
        assert forall|j: int| #[trigger] s.contains(j) implies c.contains(-t2[j]) by {
            if j == p0 {
                assert(c[0] == -(seed as int));
            } else {
                assert(core.contains(t[j] as i32));
                let k = choose|k: int| 0 <= k < core.len() && core[k] == t[j] as i32;
                assert(i32::MIN < t[j] <= i32::MAX);
                assert(c[k] == -t2[j]);
            }
        }
        assert forall|m: int| #[trigger] c.contains(m) implies exists|j: int| #[trigger] s.contains(j) && m == -t2[j] by {
            let k = choose|k: int| 0 <= k < c.len() && c[k] == m;
            if k == 0 {
                assert(m == -t2[p0]);
            } else {
                assert(decided_in(t, s, p0, core[k]));
                let j = choose|j: int| #[trigger] s.contains(j) && j != p0 && core[k] as int == t[j];
                assert(m == -t2[j]);
            }
        }
    }

    /// Adding an assumption (`s1`, from `self`, which came from `s0`) preserves the state and the
    /// notifications since `s0`.
    pub(crate) proof fn lemma_assumption_pushed(&self, s0: &Internal, s1: &Internal)
        requires
            self.preserved_from(s0),
            self.notif_kept(s0),
            self.cdcl_invariant(),
            *s1 == (Internal { incremental: s1.incremental, ..*self }),
            s1.incremental == (IncrementalState { assumptions: s1.incremental.assumptions, ..self.incremental }),
        ensures
            s1.preserved_from(s0),
            s1.notif_kept(s0),
    {
        self.lemma_observe_marked(s1);
        lemma_preserved_trans(s0, self, s1);
        self.lemma_frame_trans(s0, s1);
    }
}

} // verus!
