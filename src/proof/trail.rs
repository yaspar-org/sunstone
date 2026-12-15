// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! The trail invariant the search keeps, and why each way the trail changes keeps it.
//!
//! The trail is described by four sequences: `trail[i]` is the literal at position `i`,
//! `reasons[i]` the clause DB index of its reason (or -1 for a decision), `levels[i]` its
//! decision level, and `ls[d]` the position where decision level `d + 1` starts.

use vstd::prelude::*;

verus! {

#[allow(unused_imports)]
use crate::specs::satisfiability::*;
#[allow(unused_imports)]
use super::consistency::*;
#[allow(unused_imports)]
use super::refutation::*;
#[allow(unused_imports)]
use super::closure::*;

/// Position `i` is a propagation: its reason is a clause of the DB that contains the literal,
/// and every other literal of the reason is false because of an earlier position at a level no
/// higher than `i`'s.
pub open spec fn prop_ok(
    trail: Seq<int>,
    reasons: Seq<int>,
    levels: Seq<int>,
    db: Seq<ClauseEntry>,
    i: int,
) -> bool {
    &&& 0 <= reasons[i] < db.len()
    &&& !db[reasons[i]].deleted
    &&& db[reasons[i]].lits.contains(trail[i])
    &&& forall|m: int| #[trigger] db[reasons[i]].lits.contains(m) && m != trail[i] ==>
        exists|j: int| 0 <= j < i && #[trigger] trail[j] == -m && levels[j] <= levels[i]
}

/// The position `ls[d]` where level `d + 1` starts holds that level's decision, or a literal that
/// was moved to level 0 there.
pub open spec fn starts_level(reasons: Seq<int>, levels: Seq<int>, ls: Seq<int>, d: int) -> bool {
    ||| reasons[ls[d]] == -1 && levels[ls[d]] == d + 1
    ||| levels[ls[d]] == 0
}

/// The trail invariant:
/// - the four sequences fit together, literals are nonzero and on distinct variables;
/// - every position is a propagation (`prop_ok`) or a decision;
/// - a decision at level `L` is the first position of level `L` (`ls[L - 1]`), and every open
///   level starts with its decision or with a literal moved to level 0;
/// - levels start at increasing positions;
/// - every level is at most the current one, and positions before the start of level `d + 1`
///   are at levels up to `d`.
pub open spec fn trail_inv(
    trail: Seq<int>,
    reasons: Seq<int>,
    levels: Seq<int>,
    ls: Seq<int>,
    db: Seq<ClauseEntry>,
) -> bool {
    &&& reasons.len() == trail.len()
    &&& levels.len() == trail.len()
    &&& forall|i: int| 0 <= i < trail.len() ==> #[trigger] trail[i] != 0
    &&& forall|i: int, j: int| 0 <= i < trail.len() && 0 <= j < trail.len() && i != j ==>
        abs_lit(#[trigger] trail[i]) != abs_lit(#[trigger] trail[j])
    &&& forall|i: int| 0 <= i < trail.len() ==>
        (#[trigger] reasons[i] == -1 || prop_ok(trail, reasons, levels, db, i))
    &&& forall|i: int| 0 <= i < trail.len() && #[trigger] reasons[i] == -1 ==>
        1 <= levels[i] <= ls.len() && ls[levels[i] - 1] == i
    &&& forall|d: int| 0 <= d < ls.len() ==>
        0 <= #[trigger] ls[d] < trail.len() && starts_level(reasons, levels, ls, d)
    &&& forall|d: int, e: int| 0 <= d < e < ls.len() ==> #[trigger] ls[d] < #[trigger] ls[e]
    &&& forall|i: int| 0 <= i < trail.len() ==> 0 <= #[trigger] levels[i] <= ls.len()
    &&& forall|d: int, j: int| #![trigger ls[d], levels[j]] 0 <= d < ls.len() && 0 <= j < ls[d] ==> levels[j] <= d
}

/// The trail invariant gives `trail_sound` (what conflict analysis uses) and the decision facts.
pub proof fn lemma_trail_inv_sound(
    trail: Seq<int>,
    reasons: Seq<int>,
    levels: Seq<int>,
    ls: Seq<int>,
    db: Seq<ClauseEntry>,
)
    requires
        trail_inv(trail, reasons, levels, ls, db),
    ensures
        trail_sound(trail, reasons, db),
        // a decision comes first among the positions of its level
        forall|i: int, j: int| 0 <= i < trail.len() && 0 <= j < trail.len()
            && #[trigger] reasons[i] == -1 && #[trigger] levels[j] == levels[i] ==> i <= j,
        // at the root there are no decisions
        ls.len() == 0 ==> forall|i: int| 0 <= i < trail.len() ==> #[trigger] reasons[i] >= 0,
        ls.len() <= trail.len(),
{
    assert forall|i: int| 0 <= i < trail.len() implies
        #[trigger] reasons[i] == -1 || reason_ok(trail, reasons, db, i) by {
        if reasons[i] != -1 {
            assert(prop_ok(trail, reasons, levels, db, i));
            assert forall|l: int| db[reasons[i]].lits.contains(l) && l != trail[i] implies
                exists|j: int| 0 <= j < i && #[trigger] trail[j] == -l by {
                let j = choose|j: int| 0 <= j < i && #[trigger] trail[j] == -l && levels[j] <= levels[i];
            }
        }
    }
    assert forall|i: int, j: int| 0 <= i < trail.len() && 0 <= j < trail.len()
        && #[trigger] reasons[i] == -1 && #[trigger] levels[j] == levels[i] implies i <= j by {
        let d = levels[i] - 1;
        assert(ls[d] == i);
        if j < i {
            assert(levels[j] <= d);
        }
    }
    if ls.len() == 0 {
        assert forall|i: int| 0 <= i < trail.len() implies #[trigger] reasons[i] >= 0 by {
            if reasons[i] == -1 {
                assert(1 <= levels[i] <= 0);
            }
            if reasons[i] != -1 {
                assert(prop_ok(trail, reasons, levels, db, i));
            }
        }
    }
    // each level starts at a distinct position: `d -> ls[d]` is one-to-one into the trail
    lemma_levels_fit(trail, reasons, levels, ls, db);
}

/// There are no more levels than trail positions: each level starts at its own decision.
proof fn lemma_levels_fit(
    trail: Seq<int>,
    reasons: Seq<int>,
    levels: Seq<int>,
    ls: Seq<int>,
    db: Seq<ClauseEntry>,
)
    requires
        trail_inv(trail, reasons, levels, ls, db),
    ensures
        ls.len() <= trail.len(),
{
    let lvl = Set::<int>::range(0, ls.len() as int);
    vstd::set_lib::range_set_properties::<int>(0, ls.len() as int);
    let f = |d: int| ls[d];
    let s = lvl.map(f);
    let r = Set::<int>::range(0, trail.len() as int);
    vstd::set_lib::range_set_properties::<int>(0, trail.len() as int);
    assert(s.subset_of(r)) by {
        assert forall|j: int| s.contains(j) implies r.contains(j) by {
            let d = choose|d: int| lvl.contains(d) && f(d) == j;
        }
    }
    vstd::set_lib::lemma_len_subset(s, r);
    assert(lvl.injective_on(f)) by {
        assert forall|d: int, e: int| lvl.contains(d) && lvl.contains(e) && #[trigger] f(d) == #[trigger] f(e) implies d == e by {
            if d < e {
                assert(ls[d] < ls[e]);
            } else if e < d {
                assert(ls[e] < ls[d]);
            }
        }
    }
    vstd::set_lib::lemma_map_size(lvl, s, f);
}

/// Assigning a new literal by propagation keeps the invariant.
pub proof fn lemma_trail_inv_propagate(
    trail: Seq<int>,
    reasons: Seq<int>,
    levels: Seq<int>,
    ls: Seq<int>,
    db: Seq<ClauseEntry>,
    lit: int,
    ci: int,
    level: int,
)
    requires
        trail_inv(trail, reasons, levels, ls, db),
        lit != 0,
        forall|j: int| 0 <= j < trail.len() ==> abs_lit(#[trigger] trail[j]) != abs_lit(lit),
        0 <= ci < db.len(),
        !db[ci].deleted,
        db[ci].lits.contains(lit),
        forall|m: int| #[trigger] db[ci].lits.contains(m) && m != lit ==>
            exists|j: int| 0 <= j < trail.len() && #[trigger] trail[j] == -m && levels[j] <= level,
        0 <= level <= ls.len(),
    ensures
        trail_inv(trail.push(lit), reasons.push(ci), levels.push(level), ls, db),
{
    let t2 = trail.push(lit);
    let r2 = reasons.push(ci);
    let l2 = levels.push(level);
    let n = trail.len() as int;
    assert forall|i: int| 0 <= i < t2.len() implies (#[trigger] r2[i] == -1 || prop_ok(t2, r2, l2, db, i)) by {
        if i < n {
            if r2[i] != -1 {
                assert(prop_ok(trail, reasons, levels, db, i));
                assert forall|m: int| #[trigger] db[r2[i]].lits.contains(m) && m != t2[i] implies
                    exists|j: int| 0 <= j < i && #[trigger] t2[j] == -m && l2[j] <= l2[i] by {
                    let j = choose|j: int| 0 <= j < i && #[trigger] trail[j] == -m && levels[j] <= levels[i];
                    assert(t2[j] == trail[j] && l2[j] == levels[j]);
                }
            }
        } else {
            assert forall|m: int| #[trigger] db[r2[i]].lits.contains(m) && m != t2[i] implies
                exists|j: int| 0 <= j < i && #[trigger] t2[j] == -m && l2[j] <= l2[i] by {
                let j = choose|j: int| 0 <= j < trail.len() && #[trigger] trail[j] == -m && levels[j] <= level;
                assert(t2[j] == trail[j] && l2[j] == levels[j]);
            }
        }
    }
    assert forall|i: int, j: int| 0 <= i < t2.len() && 0 <= j < t2.len() && i != j implies
        abs_lit(#[trigger] t2[i]) != abs_lit(#[trigger] t2[j]) by {
        if i < n && j < n {
        } else if i < n {
            assert(abs_lit(trail[i]) != abs_lit(lit));
        } else {
            assert(abs_lit(trail[j]) != abs_lit(lit));
        }
    }
    assert forall|d: int, j: int| #![trigger ls[d], l2[j]] 0 <= d < ls.len() && 0 <= j < ls[d] implies l2[j] <= d by {
        assert(ls[d] < n);
        assert(l2[j] == levels[j]);
    }
}

/// Opening a level and assigning its decision keeps the invariant.
pub proof fn lemma_trail_inv_decide(
    trail: Seq<int>,
    reasons: Seq<int>,
    levels: Seq<int>,
    ls: Seq<int>,
    db: Seq<ClauseEntry>,
    lit: int,
)
    requires
        trail_inv(trail, reasons, levels, ls, db),
        lit != 0,
        forall|j: int| 0 <= j < trail.len() ==> abs_lit(#[trigger] trail[j]) != abs_lit(lit),
    ensures
        trail_inv(
            trail.push(lit),
            reasons.push(-1),
            levels.push(ls.len() as int + 1),
            ls.push(trail.len() as int),
            db,
        ),
{
    let t2 = trail.push(lit);
    let r2 = reasons.push(-1);
    let l2 = levels.push(ls.len() as int + 1);
    let s2 = ls.push(trail.len() as int);
    let n = trail.len() as int;
    assert forall|i: int| 0 <= i < t2.len() implies (#[trigger] r2[i] == -1 || prop_ok(t2, r2, l2, db, i)) by {
        if i < n && r2[i] != -1 {
            assert(prop_ok(trail, reasons, levels, db, i));
            assert forall|m: int| #[trigger] db[r2[i]].lits.contains(m) && m != t2[i] implies
                exists|j: int| 0 <= j < i && #[trigger] t2[j] == -m && l2[j] <= l2[i] by {
                let j = choose|j: int| 0 <= j < i && #[trigger] trail[j] == -m && levels[j] <= levels[i];
                assert(t2[j] == trail[j] && l2[j] == levels[j]);
            }
        }
    }
    assert forall|i: int| 0 <= i < t2.len() && #[trigger] r2[i] == -1 implies
        1 <= l2[i] <= s2.len() && s2[l2[i] - 1] == i by {
        if i < n {
            assert(s2[levels[i] - 1] == ls[levels[i] - 1]);
        }
    }
    assert forall|d: int| 0 <= d < s2.len() implies
        0 <= #[trigger] s2[d] < t2.len() && starts_level(r2, l2, s2, d) by {
        if d < ls.len() {
            assert(s2[d] == ls[d]);
            assert(r2[ls[d]] == reasons[ls[d]] && l2[ls[d]] == levels[ls[d]]);
        }
    }
    assert forall|d: int, e: int| 0 <= d < e < s2.len() implies #[trigger] s2[d] < #[trigger] s2[e] by {
        assert(s2[d] == ls[d]);
        if e < ls.len() {
            assert(s2[e] == ls[e]);
        }
    }
    assert forall|i: int, j: int| 0 <= i < t2.len() && 0 <= j < t2.len() && i != j implies
        abs_lit(#[trigger] t2[i]) != abs_lit(#[trigger] t2[j]) by {
        if i < n && j < n {
        } else if i < n {
            assert(abs_lit(trail[i]) != abs_lit(lit));
        } else {
            assert(abs_lit(trail[j]) != abs_lit(lit));
        }
    }
    assert forall|d: int, j: int| #![trigger s2[d], l2[j]] 0 <= d < s2.len() && 0 <= j < s2[d] implies l2[j] <= d by {
        if d < ls.len() {
            assert(ls[d] < n);
            assert(l2[j] == levels[j]);
        } else {
            assert(l2[j] == levels[j]);
            assert(levels[j] <= ls.len());
        }
    }
}

/// What backtracking to `nl` keeps: `t2` is the trail positions `src` of `trail` (increasing, the
/// first `start` in place), and they are exactly the positions at levels up to `nl`.
pub open spec fn backtrack_keeps(
    trail: Seq<int>,
    levels: Seq<int>,
    ls: Seq<int>,
    nl: int,
    t2: Seq<int>,
    src: Seq<int>,
    start: int,
) -> bool {
    &&& 0 <= nl < ls.len()
    &&& start == ls[nl]
    &&& src.len() == t2.len()
    &&& 0 <= start <= t2.len()
    &&& forall|i: int| 0 <= i < t2.len() ==> 0 <= #[trigger] src[i] < trail.len() && t2[i] == trail[src[i]]
    &&& forall|i: int, k: int| 0 <= i < k < src.len() ==> #[trigger] src[i] < #[trigger] src[k]
    &&& forall|i: int| 0 <= i < start ==> #[trigger] src[i] == i
    &&& forall|j: int| 0 <= j < trail.len() ==>
        (#[trigger] levels[j] <= nl <==> exists|i: int| 0 <= i < src.len() && #[trigger] src[i] == j)
}

/// The kept positions are at levels up to `nl`, the levels up to `nl` start before `start`, and a
/// kept position before `start` sits at its own index.
proof fn lemma_backtrack_basics(
    trail: Seq<int>,
    reasons: Seq<int>,
    levels: Seq<int>,
    ls: Seq<int>,
    db: Seq<ClauseEntry>,
    nl: int,
    t2: Seq<int>,
    src: Seq<int>,
    start: int,
)
    requires
        trail_inv(trail, reasons, levels, ls, db),
        backtrack_keeps(trail, levels, ls, nl, t2, src, start),
    ensures
        forall|i: int| 0 <= i < t2.len() ==> levels[#[trigger] src[i]] <= nl,
        forall|d: int| 0 <= d < nl ==> #[trigger] ls[d] < start,
        forall|i: int| 0 <= i < t2.len() && #[trigger] src[i] < start ==> src[i] == i,
{
    assert forall|i: int| 0 <= i < t2.len() implies levels[#[trigger] src[i]] <= nl by {
        let j = src[i];
        assert(0 <= i < src.len() && src[i] == j);
        assert(exists|k: int| 0 <= k < src.len() && #[trigger] src[k] == j);
    }
    assert forall|d: int| 0 <= d < nl implies #[trigger] ls[d] < start by {
        assert(ls[d] < ls[nl]);
    }
    assert forall|i: int| 0 <= i < t2.len() && #[trigger] src[i] < start implies src[i] == i by {
        let p = src[i];
        assert(src[p] == p);
        if i < p {
            assert(src[i] < src[p]);
        } else if p < i {
            assert(src[p] < src[i]);
        }
    }
}

/// Every kept propagation still has its reason's other literals false at kept positions.
proof fn lemma_backtrack_props(
    trail: Seq<int>,
    reasons: Seq<int>,
    levels: Seq<int>,
    ls: Seq<int>,
    db: Seq<ClauseEntry>,
    nl: int,
    t2: Seq<int>,
    src: Seq<int>,
    start: int,
)
    requires
        trail_inv(trail, reasons, levels, ls, db),
        backtrack_keeps(trail, levels, ls, nl, t2, src, start),
        forall|i: int| 0 <= i < t2.len() ==> levels[#[trigger] src[i]] <= nl,
    ensures
        ({
            let r2 = Seq::new(t2.len(), |i: int| reasons[src[i]]);
            let l2 = Seq::new(t2.len(), |i: int| levels[src[i]]);
            forall|i: int| 0 <= i < t2.len() ==> (#[trigger] r2[i] == -1 || prop_ok(t2, r2, l2, db, i))
        }),
{
    let r2 = Seq::new(t2.len(), |i: int| reasons[src[i]]);
    let l2 = Seq::new(t2.len(), |i: int| levels[src[i]]);
    assert forall|i: int| 0 <= i < t2.len() implies (#[trigger] r2[i] == -1 || prop_ok(t2, r2, l2, db, i)) by {
        let p = src[i];
        if r2[i] != -1 {
            assert(prop_ok(trail, reasons, levels, db, p));
            assert forall|m: int| #[trigger] db[r2[i]].lits.contains(m) && m != t2[i] implies
                exists|j: int| 0 <= j < i && #[trigger] t2[j] == -m && l2[j] <= l2[i] by {
                let q = choose|q: int| 0 <= q < p && #[trigger] trail[q] == -m && levels[q] <= levels[p];
                assert(levels[p] <= nl);
                assert(levels[q] <= nl);
                let j = choose|j: int| 0 <= j < src.len() && #[trigger] src[j] == q;
                if j > i {
                    assert(src[i] < src[j]);
                }
                if j == i {
                    assert(src[j] == p);
                }
                assert(t2[j] == trail[q]);
                assert(l2[j] == levels[q]);
            }
        }
    }
}

/// Backtracking to `nl` keeps the invariant: it keeps exactly the positions at levels up to
/// `nl`, in order, and a kept propagation's reason only points at kept positions.
pub proof fn lemma_trail_inv_backtrack(
    trail: Seq<int>,
    reasons: Seq<int>,
    levels: Seq<int>,
    ls: Seq<int>,
    db: Seq<ClauseEntry>,
    nl: int,
    t2: Seq<int>,
    src: Seq<int>,
    start: int,
)
    requires
        trail_inv(trail, reasons, levels, ls, db),
        backtrack_keeps(trail, levels, ls, nl, t2, src, start),
    ensures
        trail_inv(
            t2,
            Seq::new(t2.len(), |i: int| reasons[src[i]]),
            Seq::new(t2.len(), |i: int| levels[src[i]]),
            ls.subrange(0, nl),
            db,
        ),
{
    let r2 = Seq::new(t2.len(), |i: int| reasons[src[i]]);
    let l2 = Seq::new(t2.len(), |i: int| levels[src[i]]);
    let s2 = ls.subrange(0, nl);
    lemma_backtrack_basics(trail, reasons, levels, ls, db, nl, t2, src, start);
    lemma_backtrack_props(trail, reasons, levels, ls, db, nl, t2, src, start);
    assert forall|i: int| 0 <= i < t2.len() && #[trigger] r2[i] == -1 implies
        1 <= l2[i] <= s2.len() && s2[l2[i] - 1] == i by {
        let p = src[i];
        let d = levels[p] - 1;
        assert(ls[d] == p);
        assert(levels[p] <= nl);
        assert(ls[d] < start);
        assert(src[i] == i);
    }
    assert forall|d: int| 0 <= d < s2.len() implies
        0 <= #[trigger] s2[d] < t2.len() && starts_level(r2, l2, s2, d) by {
        assert(s2[d] == ls[d]);
        assert(ls[d] < start);
        assert(src[ls[d]] == ls[d]);
        assert(starts_level(reasons, levels, ls, d));
    }
    assert forall|d: int, e: int| 0 <= d < e < s2.len() implies #[trigger] s2[d] < #[trigger] s2[e] by {
        assert(s2[d] == ls[d] && s2[e] == ls[e]);
    }
    assert forall|i: int, j: int| 0 <= i < t2.len() && 0 <= j < t2.len() && i != j implies
        abs_lit(#[trigger] t2[i]) != abs_lit(#[trigger] t2[j]) by {
        if i < j {
            assert(src[i] < src[j]);
        } else {
            assert(src[j] < src[i]);
        }
    }
    assert forall|i: int| 0 <= i < t2.len() implies 0 <= #[trigger] l2[i] <= s2.len() by {
        assert(levels[src[i]] <= nl);
    }
    assert forall|d: int, j: int| #![trigger s2[d], l2[j]] 0 <= d < s2.len() && 0 <= j < s2[d] implies l2[j] <= d by {
        assert(ls[d] < start);
        assert(j < start);
        assert(src[j] == j);
    }
    assert(r2.len() == t2.len() && l2.len() == t2.len());
    assert forall|i: int| 0 <= i < t2.len() implies #[trigger] t2[i] != 0 by {
        assert(trail[src[i]] != 0);
    }
}

/// Level starts increase, and a position at level `d >= 1` is at or after the start of level `d`.
pub proof fn lemma_level_starts(
    trail: Seq<int>,
    reasons: Seq<int>,
    levels: Seq<int>,
    ls: Seq<int>,
    db: Seq<ClauseEntry>,
)
    requires
        trail_inv(trail, reasons, levels, ls, db),
    ensures
        forall|d: int, e: int| 0 <= d < e < ls.len() ==> #[trigger] ls[d] < #[trigger] ls[e],
        forall|k: int| 0 <= k < trail.len() && #[trigger] levels[k] >= 1 ==> ls[levels[k] - 1] <= k,
{
    assert forall|k: int| 0 <= k < trail.len() && #[trigger] levels[k] >= 1 implies ls[levels[k] - 1] <= k by {
        let d = levels[k] - 1;
        assert(0 <= levels[k] <= ls.len());
        if k < ls[d] {
            assert(levels[k] <= d);
        }
    }
}

/// Changes to the clause DB that keep every clause's literals as a set, only append new clauses,
/// and delete no reason, keep the invariant.
pub proof fn lemma_trail_inv_db(
    trail: Seq<int>,
    reasons: Seq<int>,
    levels: Seq<int>,
    ls: Seq<int>,
    db: Seq<ClauseEntry>,
    db2: Seq<ClauseEntry>,
)
    requires
        trail_inv(trail, reasons, levels, ls, db),
        db.len() <= db2.len(),
        forall|ci: int| 0 <= ci < db.len() ==> #[trigger] same_lits(db2[ci].lits, db[ci].lits),
        forall|i: int| 0 <= i < trail.len() && 0 <= #[trigger] reasons[i] < db.len() ==>
            (db2[reasons[i]].deleted ==> db[reasons[i]].deleted),
    ensures
        trail_inv(trail, reasons, levels, ls, db2),
{
    assert forall|i: int| 0 <= i < trail.len() implies
        (#[trigger] reasons[i] == -1 || prop_ok(trail, reasons, levels, db2, i)) by {
        if reasons[i] != -1 {
            assert(prop_ok(trail, reasons, levels, db, i));
            assert(same_lits(db2[reasons[i]].lits, db[reasons[i]].lits));
        }
    }
}


/// Moving position `i` to level 0, with the unit clause `ci` of its literal as its reason, keeps
/// the trail invariant. When it was a decision, its level now starts with a level-0 literal.
pub proof fn lemma_trail_inv_relevel(
    trail: Seq<int>,
    reasons: Seq<int>,
    levels: Seq<int>,
    ls: Seq<int>,
    db: Seq<ClauseEntry>,
    i: int,
    ci: int,
)
    requires
        trail_inv(trail, reasons, levels, ls, db),
        0 <= i < trail.len(),
        0 <= ci < db.len(),
        !db[ci].deleted,
        db[ci].lits.contains(trail[i]),
        forall|m: int| #[trigger] db[ci].lits.contains(m) ==> m == trail[i],
    ensures
        trail_inv(trail, reasons.update(i, ci), levels.update(i, 0), ls, db),
{
    let r2 = reasons.update(i, ci);
    let l2 = levels.update(i, 0);
    assert forall|k: int| 0 <= k < trail.len() implies (#[trigger] r2[k] == -1 || prop_ok(trail, r2, l2, db, k)) by {
        if k != i && r2[k] != -1 {
            assert(prop_ok(trail, reasons, levels, db, k));
            assert forall|m: int| #[trigger] db[r2[k]].lits.contains(m) && m != trail[k] implies
                exists|j: int| 0 <= j < k && trail[j] == -m && l2[j] <= l2[k] by {
                let j = choose|j: int| 0 <= j < k && trail[j] == -m && levels[j] <= levels[k];
                assert(l2[j] <= levels[j]);
            }
        }
    }
    assert forall|k: int| 0 <= k < trail.len() && #[trigger] r2[k] == -1 implies
        1 <= l2[k] <= ls.len() && ls[l2[k] - 1] == k by {
        assert(k != i);
        assert(reasons[k] == -1);
    }
    assert forall|d: int| 0 <= d < ls.len() implies
        0 <= #[trigger] ls[d] < trail.len() && starts_level(r2, l2, ls, d) by {
        assert(starts_level(reasons, levels, ls, d));
    }
    assert forall|d: int, j: int| #![trigger ls[d], l2[j]] 0 <= d < ls.len() && 0 <= j < ls[d] implies l2[j] <= d by {
        assert(levels[j] <= d);
    }
}

}
