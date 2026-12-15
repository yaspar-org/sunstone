// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Why the clause conflict analysis learns is a proper LRUP step.
//!
//! The trail is a sequence of literals, each either a decision or a propagation. A propagation at
//! position `i` has a reason: a clause of the clause DB that contains the literal and whose other
//! literals are false by trail literals at earlier positions.
//!
//! A **closure** is a conflict clause `k` that is false under the trail literals at a set `x` of
//! positions, together with a subset `s` of `x`, such that every position of `x \ s` is a
//! propagation justified by positions of `x`. The clause made of the negations of the trail
//! literals at `s` is then implied by unit propagation: assume its literals false, which makes the
//! trail literals at `s` true, then cite the reasons of `x \ s` in trail order, then the conflict
//! clause. First-UIP conflict analysis builds exactly such a closure, with `s` the positions of the
//! learned clause and `x \ s` the positions it resolved on.

use vstd::prelude::*;

verus! {

#[allow(unused_imports)]
use crate::specs::satisfiability::*;
#[allow(unused_imports)]
use crate::proof_log::ProofStep;
#[allow(unused_imports)]
use super::equisat::*;
#[allow(unused_imports)]
use crate::specs::proof_semantics::*;
#[allow(unused_imports)]
use super::consistency::*;
#[allow(unused_imports)]
use super::rup::*;
#[allow(unused_imports)]
use super::refutation::*;

/// The trail holds nonzero literals on distinct variables, and every position is a decision
/// (reason `-1`) or a propagation (`reason_ok`).
pub open spec fn trail_sound(trail: Seq<int>, reasons: Seq<int>, db: Seq<ClauseEntry>) -> bool {
    &&& trail.len() == reasons.len()
    &&& forall|i: int| 0 <= i < trail.len() ==> #[trigger] trail[i] != 0
    &&& forall|i: int, j: int| 0 <= i < trail.len() && 0 <= j < trail.len() && i != j ==>
        #[trigger] trail[i] != (#[trigger] trail[j]) && trail[i] != -trail[j]
    &&& forall|i: int| 0 <= i < trail.len() ==>
        #[trigger] reasons[i] == -1 || reason_ok(trail, reasons, db, i)
}

/// `m` is the negation of a trail literal at a position of `x` below `below`.
pub open spec fn covered(trail: Seq<int>, x: Set<int>, below: int, m: int) -> bool {
    exists|j: int| 0 <= j < below && #[trigger] x.contains(j) && m == -trail[j]
}

/// Position `i` is a propagation justified by positions of `x`: its reason is a clause of the DB
/// containing the literal, and its other literals are negations of earlier trail literals in `x`.
pub open spec fn just_ok(
    trail: Seq<int>,
    reasons: Seq<int>,
    db: Seq<ClauseEntry>,
    x: Set<int>,
    i: int,
) -> bool {
    &&& 0 <= reasons[i] < db.len()
    &&& db[reasons[i]].lits.contains(trail[i])
    &&& forall|m: int| #[trigger] db[reasons[i]].lits.contains(m) && m != trail[i] ==>
        covered(trail, x, i, m)
}

/// **The closure**: conflict clause `k` is false under the positions `x`; `s` is a subset of `x`;
/// every position of `x \ s` is justified by `x`.
pub open spec fn closed(
    trail: Seq<int>,
    reasons: Seq<int>,
    db: Seq<ClauseEntry>,
    k: int,
    s: Set<int>,
    x: Set<int>,
) -> bool {
    &&& 0 <= k < db.len()
    &&& forall|j: int| #[trigger] x.contains(j) ==> 0 <= j < trail.len()
    &&& s.subset_of(x)
    &&& forall|m: int| #[trigger] db[k].lits.contains(m) ==> covered(trail, x, trail.len() as int, m)
    &&& forall|i: int| #[trigger] x.contains(i) && !s.contains(i) ==> just_ok(trail, reasons, db, x, i)
}

/// `c` is exactly the negation of the trail literals at the positions `s`.
pub open spec fn learns_exactly(trail: Seq<int>, s: Set<int>, c: Seq<int>) -> bool {
    &&& forall|j: int| #[trigger] s.contains(j) ==> c.contains(-trail[j])
    &&& forall|m: int| #[trigger] c.contains(m) ==> exists|j: int| #[trigger] s.contains(j) && m == -trail[j]
}

/// Positions in increasing order.
pub open spec fn strictly_inc(p: Seq<int>) -> bool {
    forall|a: int, b: int| 0 <= a < b < p.len() ==> p[a] < p[b]
}

/// The proof IDs to cite for the resolved positions `rpos` then the conflict clause.
pub open spec fn closure_ants(db: Seq<ClauseEntry>, reasons: Seq<int>, k: int, rpos: Seq<int>) -> Seq<i64> {
    Seq::new(rpos.len(), |m: int| db[reasons[rpos[m]]].id as i64).push(db[k].id as i64)
}

/// A literal is in the assumed set after `i` of the resolved positions have been propagated: its
/// position is in `s` or among the first `i` resolved positions.
pub open spec fn assumed_pos(s: Set<int>, rpos: Seq<int>, i: int, j: int) -> bool {
    s.contains(j) || exists|m: int| 0 <= m < i && #[trigger] rpos[m] == j
}

/// Unit propagation from the assumed literals `a`, over the citations from the `i`th on, reaches
/// the conflict.
proof fn lemma_closure_chain(
    steps: Seq<ProofStep>,
    db: Seq<ClauseEntry>,
    trail: Seq<int>,
    reasons: Seq<int>,
    k: int,
    s: Set<int>,
    x: Set<int>,
    rpos: Seq<int>,
    a: Seq<int>,
    i: int,
)
    requires
        consistent(db, steps),
        proof_clauses(steps).len() <= i64::MAX,
        trail_sound(trail, reasons, db),
        closed(trail, reasons, db, k, s, x),
        strictly_inc(rpos),
        forall|r: int| #[trigger] rpos.contains(r) <==> (x.contains(r) && !s.contains(r)),
        0 <= i <= rpos.len(),
        forall|j: int| #[trigger] x.contains(j) && assumed_pos(s, rpos, i, j) ==> a.contains(trail[j]),
        forall|v: int| #[trigger] a.contains(v) ==>
            exists|j: int| x.contains(j) && assumed_pos(s, rpos, i, j) && v == #[trigger] trail[j],
    ensures
        rup_from(proof_clauses(steps), a, closure_ants(db, reasons, k, rpos), i),
    decreases rpos.len() - i,
{
    let f = proof_clauses(steps);
    let ants = closure_ants(db, reasons, k, rpos);
    assert(ants.len() == rpos.len() + 1);
    if i == rpos.len() {
        assert(1 <= db[k].id <= f.len());
        assert(ants[i] as int == db[k].id);
        assert(1 <= db[k].id <= f.len());
        let d = f[db[k].id - 1];
        assert(same_lits(db[k].lits, d));
        assert forall|j: int| 0 <= j < d.len() implies falsified(a, #[trigger] d[j]) by {
            assert(d.contains(d[j]));
            assert(db[k].lits.contains(d[j]));
            let t = choose|t: int| 0 <= t < trail.len() && #[trigger] x.contains(t) && d[j] == -trail[t];
            assert(trail[t] != 0);
            if !s.contains(t) {
                assert(rpos.contains(t));
                let m = choose|m: int| 0 <= m < rpos.len() && rpos[m] == t;
            }
            assert(assumed_pos(s, rpos, i, t));
            assert(a.contains(trail[t]));
        }
    } else {
        let n = rpos[i];
        assert(rpos.contains(n));
        assert(x.contains(n) && !s.contains(n));
        assert(just_ok(trail, reasons, db, x, n));
        let ci = reasons[n];
        assert(0 <= ci < db.len());
        assert(1 <= db[ci].id <= f.len());
        assert(ants[i] as int == db[ci].id);
        assert(1 <= db[ci].id <= f.len());
        let d = f[db[ci].id - 1];
        assert(same_lits(db[ci].lits, d));
        assert(trail[n] != 0);
        assert(d.contains(trail[n]));
        assert(!a.contains(-trail[n])) by {
            if a.contains(-trail[n]) {
                let j = choose|j: int| x.contains(j) && assumed_pos(s, rpos, i, j) && -trail[n] == #[trigger] trail[j];
                assert(0 <= j < trail.len());
                if j == n {
                    assert(trail[n] == -trail[n]);
                }
            }
        }
        assert(unit_on(a, d, trail[n])) by {
            assert forall|t: int| 0 <= t < d.len() && d[t] != trail[n] implies falsified(a, #[trigger] d[t]) by {
                assert(d.contains(d[t]));
                assert(db[ci].lits.contains(d[t]));
                assert(covered(trail, x, n, d[t]));
                let j = choose|j: int| 0 <= j < n && #[trigger] x.contains(j) && d[t] == -trail[j];
                assert(trail[j] != 0);
                if !s.contains(j) {
                    assert(rpos.contains(j));
                    let m = choose|m: int| 0 <= m < rpos.len() && rpos[m] == j;
                    if m >= i {
                        if m == i {
                            assert(j == n);
                        } else {
                            assert(rpos[i] < rpos[m]);
                        }
                    }
                    assert(m < i);
                }
                assert(assumed_pos(s, rpos, i, j));
                assert(a.contains(trail[j]));
            }
        }
        if !all_falsified(a, d) {
            let u = choose|u: int| unit_on(a, d, u);
            assert(u == trail[n]) by {
                if u != trail[n] {
                    let t = choose|t: int| 0 <= t < d.len() && d[t] == trail[n];
                    assert(falsified(a, d[t]));
                }
            }
            let a2 = a.push(trail[n]);
            assert forall|j: int| #[trigger] x.contains(j) && assumed_pos(s, rpos, i + 1, j)
                implies a2.contains(trail[j]) by {
                if j == n {
                    assert(a2[a.len() as int] == trail[n]);
                } else {
                    assert(assumed_pos(s, rpos, i, j)) by {
                        if !s.contains(j) {
                            let m = choose|m: int| 0 <= m < i + 1 && rpos[m] == j;
                            if m == i {
                                assert(j == n);
                            }
                        }
                    }
                    assert(a.contains(trail[j]));
                    let t = choose|t: int| 0 <= t < a.len() && a[t] == trail[j];
                    assert(a2[t] == a[t]);
                }
            }
            assert forall|v: int| #[trigger] a2.contains(v) implies
                exists|j: int| x.contains(j) && assumed_pos(s, rpos, i + 1, j) && v == #[trigger] trail[j] by {
                let t = choose|t: int| 0 <= t < a2.len() && a2[t] == v;
                if t < a.len() {
                    assert(a.contains(v));
                    let j = choose|j: int| x.contains(j) && assumed_pos(s, rpos, i, j) && v == #[trigger] trail[j];
                    assert(assumed_pos(s, rpos, i + 1, j)) by {
                        if !s.contains(j) {
                            let m = choose|m: int| 0 <= m < i && rpos[m] == j;
                        }
                    }
                } else {
                    assert(v == trail[n]);
                    assert(assumed_pos(s, rpos, i + 1, n)) by {
                        assert(rpos[i] == n);
                    }
                }
            }
            lemma_closure_chain(steps, db, trail, reasons, k, s, x, rpos, a2, i + 1);
        }
    }
}

/// **A closure's learned clause is a proper LRUP step**, cited as `closure_ants`.
pub proof fn lemma_closure_rup(
    steps: Seq<ProofStep>,
    db: Seq<ClauseEntry>,
    trail: Seq<int>,
    reasons: Seq<int>,
    k: int,
    s: Set<int>,
    x: Set<int>,
    rpos: Seq<int>,
    c: Seq<int>,
    ants: Seq<i64>,
)
    requires
        consistent(db, steps),
        proof_clauses(steps).len() <= i64::MAX,
        trail_sound(trail, reasons, db),
        closed(trail, reasons, db, k, s, x),
        strictly_inc(rpos),
        forall|r: int| #[trigger] rpos.contains(r) <==> (x.contains(r) && !s.contains(r)),
        learns_exactly(trail, s, c),
        ants == closure_ants(db, reasons, k, rpos),
    ensures
        proper_lrup_step(proof_clauses(steps), c, ants),
{
    let a = negation(c);
    assert forall|j: int| #[trigger] x.contains(j) && assumed_pos(s, rpos, 0, j) implies a.contains(trail[j]) by {
        assert(s.contains(j));
        assert(c.contains(-trail[j]));
        let t = choose|t: int| 0 <= t < c.len() && c[t] == -trail[j];
        assert(a[t] == trail[j]);
    }
    assert forall|v: int| #[trigger] a.contains(v) implies
        exists|j: int| x.contains(j) && assumed_pos(s, rpos, 0, j) && v == #[trigger] trail[j] by {
        let t = choose|t: int| 0 <= t < a.len() && a[t] == v;
        assert(a[t] == -c[t]);
        assert(c.contains(c[t]));
        let j = choose|j: int| #[trigger] s.contains(j) && c[t] == -trail[j];
        assert(x.contains(j));
    }
    lemma_closure_chain(steps, db, trail, reasons, k, s, x, rpos, a, 0);
}

/// A sound trail with no decisions is a root trail: each propagation's reason is distinct
/// because a clause that propagated two literals would need the first to be false before it.
pub proof fn lemma_root_wf(trail: Seq<int>, reasons: Seq<int>, db: Seq<ClauseEntry>)
    requires
        trail_sound(trail, reasons, db),
        forall|i: int| 0 <= i < reasons.len() ==> #[trigger] reasons[i] >= 0,
    ensures
        root_trail_wf(trail, reasons, db),
{
    assert forall|i: int| 0 <= i < trail.len() implies #[trigger] reason_ok(trail, reasons, db, i) by {
        assert(reasons[i] != -1);
    }
    assert forall|i: int, j: int| 0 <= i < j < trail.len() implies #[trigger] reasons[i] != (#[trigger] reasons[j]) by {
        if reasons[i] == reasons[j] {
            assert(reason_ok(trail, reasons, db, i));
            assert(reason_ok(trail, reasons, db, j));
            // `trail[i]` is in the shared reason, so `reason_ok(j)` makes it false by an earlier
            // position: the complement of `trail[i]` is on the trail, a second use of its variable.
            assert(db[reasons[j]].lits.contains(trail[i]));
            assert(trail[i] != trail[j]);
            let t = choose|t: int| 0 <= t < j && trail[t] == -trail[i];
            assert(t != i);
        }
    }
}

}
