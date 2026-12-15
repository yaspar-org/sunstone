// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Lemmas for `src/internal/analyze.rs`.

use vstd::prelude::*;

verus! {

#[allow(unused_imports)]
use crate::internal::*;
#[allow(unused_imports)]
use crate::internal::incremental::IncrementalState;
#[allow(unused_imports)]
use crate::internal::analyze::*;
#[allow(unused_imports)]
use crate::internal::{Internal, Reason};
#[allow(unused_imports)]
use crate::internal::assignment::*;
#[allow(unused_imports)]
use crate::internal::clausedb::*;
#[allow(unused_imports)]
use crate::proof::analysis::*;
#[allow(unused_imports)]
use crate::proof::closure::*;
#[allow(unused_imports)]
use crate::proof::consistency::*;
#[allow(unused_imports)]
use crate::proof::refutation::*;
#[allow(unused_imports)]
use crate::specs::satisfiability::*;
#[allow(unused_imports)]
use crate::internal::heap::*;

/// A literal false up to level `a` is false up to any level `b >= a`.
pub(crate) proof fn lemma_false_upto_mono(trail: Seq<int>, levels: Seq<int>, m: int, a: int, b: int)
    requires
        false_upto(trail, levels, m, a),
        a <= b,
    ensures
        false_upto(trail, levels, m, b),
{
    let j = choose|j: int| 0 <= j < trail.len() && #[trigger] trail[j] == -m && levels[j] <= a;
    assert(levels[j] <= b);
}

/// The clause folded next is the reason of the last resolved position, if there is one, so it is
/// a sound reason for it.
pub(crate) proof fn lemma_round_reason(start: AnalysisView, xs: Set<int>, rp: Seq<int>)
    requires
        trail_sound(start.trail, start.reasons, start.db),
        forall|r: int| #[trigger] rp.contains(r) ==> xs.contains(r),
        forall|j: int| #[trigger] xs.contains(j) ==> 0 <= j < start.trail.len(),
        rp.len() > 0 ==> start.reasons[rp.last()] >= 0,
    ensures
        rp.len() > 0 ==> reason_ok(start.trail, start.reasons, start.db, rp.last()),
{
    if rp.len() > 0 {
        let pe = rp.last();
        assert(rp.contains(pe));
        assert(xs.contains(pe));
        assert(start.reasons[pe] != -1);
    }
}

/// A literal `l` of the clause `ci` being folded is the pivot or false below `bound`, so its
/// variable is a trail variable and below `n`, the number of stamps.
pub(crate) proof fn lemma_fold_lit_var(
    start: AnalysisView,
    xs: Set<int>,
    rp: Seq<int>,
    ci: int,
    bound: int,
    has_piv: bool,
    pivot_lit: int,
    l: int,
    n: int,
)
    requires
        0 <= ci < start.db.len(),
        start.db[ci].lits.contains(l),
        forall|m: int| #[trigger] start.db[ci].lits.contains(m) ==>
            (has_piv && m == pivot_lit) || exists|j: int| 0 <= j < bound && start.trail[j] == -m,
        bound <= start.trail.len(),
        has_piv ==> rp.len() > 0 && pivot_lit == start.trail[rp.last()],
        forall|r: int| #[trigger] rp.contains(r) ==> xs.contains(r),
        forall|j: int| #[trigger] xs.contains(j) ==> 0 <= j < start.trail.len(),
        forall|j: int| 0 <= j < start.trail.len() ==> abs_lit(#[trigger] start.trail[j]) < n,
    ensures
        abs_lit(l) < n,
{
    if has_piv && l == pivot_lit {
        assert(rp.contains(rp.last()));
        assert(xs.contains(rp.last()));
    } else {
        let j = choose|j: int| 0 <= j < bound && start.trail[j] == -l;
        assert(abs_lit(start.trail[j]) < n);
    }
}

/// The position `jp` of an unstamped variable `v` below the trail cursor `bound` is neither
/// marked nor seen.
pub(crate) proof fn lemma_fresh_position(
    start: AnalysisView,
    sm: Set<int>,
    xs: Set<int>,
    rp: Seq<int>,
    stamps: Seq<u32>,
    g: u32,
    bound: int,
    jp: int,
    v: int,
)
    requires
        0 <= jp < bound,
        bound <= start.trail.len(),
        abs_lit(start.trail[jp]) == v,
        0 <= v < stamps.len(),
        stamps[v] != g,
        forall|u: int| 0 <= u < stamps.len() ==> ((#[trigger] stamps[u] == g) <==> marked(start.trail, sm, u)),
        forall|r: int| #[trigger] rp.contains(r) <==> (xs.contains(r) && !sm.contains(r)),
        forall|r: int| #[trigger] rp.contains(r) ==> r >= bound,
    ensures
        !sm.contains(jp),
        !xs.contains(jp),
{
    if sm.contains(jp) {
        assert(marked(start.trail, sm, v));
    }
    if xs.contains(jp) {
        assert(rp.contains(jp));
    }
}

/// Marking the fresh position `jp` (stamping its variable `v` with `g`) keeps the stamps matching
/// the marks, the justification of the resolved positions, the coverage of the conflict clause,
/// and the resolved positions being the seen but unmarked ones.
pub(crate) proof fn lemma_mark_position(
    start: AnalysisView,
    conflict: int,
    sm: Set<int>,
    xs: Set<int>,
    rp: Seq<int>,
    jp: int,
    stamps0: Seq<u32>,
    stamps1: Seq<u32>,
    v: int,
    g: u32,
)
    requires
        0 <= jp < start.trail.len(),
        abs_lit(start.trail[jp]) == v,
        0 <= v < stamps0.len(),
        stamps1 == stamps0.update(v, g),
        forall|u: int| 0 <= u < stamps0.len() ==> ((#[trigger] stamps0[u] == g) <==> marked(start.trail, sm, u)),
        !sm.contains(jp),
        !xs.contains(jp),
        forall|i: int| #[trigger] xs.contains(i) && !sm.contains(i)
            && (rp.len() == 0 || i != rp.last()) ==> just_ok(start.trail, start.reasons, start.db, xs, i),
        rp.len() > 0 ==> forall|m: int| #[trigger] start.db[conflict].lits.contains(m) ==>
            covered(start.trail, xs, start.trail.len() as int, m),
        forall|r: int| #[trigger] rp.contains(r) <==> (xs.contains(r) && !sm.contains(r)),
    ensures
        forall|u: int| 0 <= u < stamps1.len() ==>
            ((#[trigger] stamps1[u] == g) <==> marked(start.trail, sm.insert(jp), u)),
        forall|i: int| #[trigger] xs.insert(jp).contains(i) && !sm.insert(jp).contains(i)
            && (rp.len() == 0 || i != rp.last()) ==> just_ok(start.trail, start.reasons, start.db, xs.insert(jp), i),
        rp.len() > 0 ==> forall|m: int| #[trigger] start.db[conflict].lits.contains(m) ==>
            covered(start.trail, xs.insert(jp), start.trail.len() as int, m),
        forall|r: int| #[trigger] rp.contains(r) <==> (xs.insert(jp).contains(r) && !sm.insert(jp).contains(r)),
{
    let sm1 = sm.insert(jp);
    let xs1 = xs.insert(jp);
    lemma_mark_stamps(start.trail, sm, jp, stamps0, stamps1, v, g);
    assert forall|i: int| #[trigger] xs1.contains(i) && !sm1.contains(i)
        && (rp.len() == 0 || i != rp.last()) implies just_ok(start.trail, start.reasons, start.db, xs1, i) by {
        assert(xs.contains(i) && !sm.contains(i));
        lemma_just_mono(start.trail, start.reasons, start.db, xs, xs1, i);
    }
    if rp.len() > 0 {
        assert forall|m: int| #[trigger] start.db[conflict].lits.contains(m) implies
            covered(start.trail, xs1, start.trail.len() as int, m) by {
            lemma_covered_mono(start.trail, xs, xs1, start.trail.len() as int, m);
        }
    }
    assert forall|r: int| #[trigger] rp.contains(r) <==> (xs1.contains(r) && !sm1.contains(r)) by {
        if rp.contains(r) {
            assert(xs.contains(r) && !sm.contains(r));
        }
    }
}

/// Marking the fresh position `jp` as pending adds one to the pending count, which stays at most
/// the trail length, and keeps the learned literals the negations of the marked positions that
/// are not pending.
pub(crate) proof fn lemma_pending_insert(start: AnalysisView, sm: Set<int>, xs: Set<int>, ps: Set<int>, jp: int, learned: Seq<i32>)
    requires
        ps.subset_of(sm),
        sm.subset_of(xs),
        forall|j: int| #[trigger] xs.contains(j) ==> 0 <= j < start.trail.len(),
        !sm.contains(jp),
        0 <= jp < start.trail.len(),
        forall|m: int| #[trigger] view_clause(learned).contains(m) <==>
            exists|j: int| #![trigger sm.contains(j)] #![trigger ps.contains(j)] sm.contains(j) && !ps.contains(j) && m == -start.trail[j],
    ensures
        ps.insert(jp).len() == ps.len() + 1,
        ps.insert(jp).len() <= start.trail.len(),
        forall|m: int| #[trigger] view_clause(learned).contains(m) <==>
            exists|j: int| #![trigger sm.insert(jp).contains(j)] #![trigger ps.insert(jp).contains(j)] sm.insert(jp).contains(j) && !ps.insert(jp).contains(j) && m == -start.trail[j],
{
    let ps1 = ps.insert(jp);
    let sm1 = sm.insert(jp);
    assert(!ps.contains(jp));
    assert forall|m: int| #[trigger] view_clause(learned).contains(m) <==>
        exists|j: int| #![trigger sm1.contains(j)] #![trigger ps1.contains(j)] sm1.contains(j) && !ps1.contains(j) && m == -start.trail[j] by {
        if view_clause(learned).contains(m) {
            let j = choose|j: int| #![trigger sm.contains(j)] #![trigger ps.contains(j)] sm.contains(j) && !ps.contains(j) && m == -start.trail[j];
            assert(j != jp);
            assert(sm1.contains(j) && !ps1.contains(j));
        }
        if exists|j: int| #![trigger sm1.contains(j)] #![trigger ps1.contains(j)] sm1.contains(j) && !ps1.contains(j) && m == -start.trail[j] {
            let j = choose|j: int| #![trigger sm1.contains(j)] #![trigger ps1.contains(j)] sm1.contains(j) && !ps1.contains(j) && m == -start.trail[j];
            assert(sm.contains(j) && !ps.contains(j));
        }
    }
    assert forall|j: int| #[trigger] ps1.contains(j) implies 0 <= j < start.trail.len() by {
        if j != jp {
            assert(sm.contains(j));
            assert(xs.contains(j));
        }
    }
    lemma_positions_len(ps1, start.trail.len() as int);
    vstd::set::lemma_set_insert_len(ps, jp);
}

/// Pushing literal `l`, false by the fresh position `jp` below the current level, onto the
/// learned literals keeps them false below the current level and keeps them the negations of
/// the marked positions that are not pending, now with `jp` marked.
pub(crate) proof fn lemma_learned_push(start: AnalysisView, sm: Set<int>, ps: Set<int>, jp: int, learned: Seq<i32>, l: i32)
    requires
        forall|t: int| 0 <= t < learned.len() ==>
            false_below(start.trail, start.levels, start.cur, #[trigger] learned[t] as int),
        0 <= jp < start.trail.len(),
        start.trail[jp] == -(l as int),
        start.levels[jp] != start.cur,
        !ps.contains(jp),
        forall|m: int| #[trigger] view_clause(learned).contains(m) <==>
            exists|j: int| #![trigger sm.contains(j)] #![trigger ps.contains(j)] sm.contains(j) && !ps.contains(j) && m == -start.trail[j],
    ensures
        forall|t: int| 0 <= t < learned.push(l).len() ==>
            false_below(start.trail, start.levels, start.cur, #[trigger] learned.push(l)[t] as int),
        forall|m: int| #[trigger] view_clause(learned.push(l)).contains(m) <==>
            exists|j: int| sm.insert(jp).contains(j) && !#[trigger] ps.contains(j) && m == -start.trail[j],
{
    let learned1 = learned.push(l);
    let sm1 = sm.insert(jp);
    let lit_i = l as int;
    assert forall|t: int| 0 <= t < learned1.len() implies
        false_below(start.trail, start.levels, start.cur, #[trigger] learned1[t] as int) by {
        if t < learned.len() {
            assert(learned1[t] == learned[t]);
        } else {
            assert(learned1[t] == l);
        }
    }
    lemma_view_clause_push(learned, l);
    let nl = view_clause(learned).len() as int;
    assert(view_clause(learned1)[nl] == lit_i);
    assert(sm1.contains(jp) && !ps.contains(jp));
    assert forall|m: int| #[trigger] view_clause(learned1).contains(m) <==>
        exists|j: int| #![trigger sm1.contains(j)] #![trigger ps.contains(j)] sm1.contains(j) && !ps.contains(j) && m == -start.trail[j] by {
        if view_clause(learned1).contains(m) {
            let t = choose|t: int| 0 <= t < view_clause(learned1).len() && view_clause(learned1)[t] == m;
            if t == nl {
                assert(m == lit_i);
                assert(sm1.contains(jp) && !ps.contains(jp) && m == -start.trail[jp]);
            } else {
                assert(view_clause(learned)[t] == m);
                assert(view_clause(learned).contains(m));
                let j = choose|j: int| #![trigger sm.contains(j)] #![trigger ps.contains(j)] sm.contains(j) && !ps.contains(j) && m == -start.trail[j];
                assert(sm1.contains(j) && !ps.contains(j));
            }
        }
        if exists|j: int| #![trigger sm1.contains(j)] #![trigger ps.contains(j)] sm1.contains(j) && !ps.contains(j) && m == -start.trail[j] {
            let j = choose|j: int| #![trigger sm1.contains(j)] #![trigger ps.contains(j)] sm1.contains(j) && !ps.contains(j) && m == -start.trail[j];
            if j == jp {
                assert(m == lit_i);
                assert(view_clause(learned1).contains(m));
            } else {
                assert(sm.contains(j) && !ps.contains(j));
                assert(view_clause(learned).contains(m));
                let t = choose|t: int| 0 <= t < view_clause(learned).len() && view_clause(learned)[t] == m;
                assert(view_clause(learned1)[t] == m);
            }
        }
    }
}

/// The first `k` literals of `lits` stay folded as the marks grow from `s` to `s2`, so with
/// literal `k` folded the first `k + 1` are.
pub(crate) proof fn lemma_folded_next(
    trail: Seq<int>,
    s: Set<int>,
    s2: Set<int>,
    bound: int,
    has_piv: bool,
    pivot_lit: int,
    lits: Seq<int>,
    k: int,
)
    requires
        s.subset_of(s2),
        0 <= k < lits.len(),
        forall|t: int| 0 <= t < k ==> #[trigger] folded(trail, s, bound, has_piv, pivot_lit, lits[t]),
        folded(trail, s2, bound, has_piv, pivot_lit, lits[k]),
    ensures
        forall|t: int| 0 <= t < k + 1 ==> #[trigger] folded(trail, s2, bound, has_piv, pivot_lit, lits[t]),
{
    assert forall|t: int| 0 <= t < k + 1 implies #[trigger] folded(trail, s2, bound, has_piv, pivot_lit, lits[t]) by {
        if t < k {
            lemma_folded_mono(trail, s, s2, bound, has_piv, pivot_lit, lits[t]);
        }
    }
}

/// The pivot `ti` is not a decision: some other position of the current level is still pending,
/// and it is below `ti`, but a decision is the first position of its level.
pub(crate) proof fn lemma_pivot_not_decision(
    start: AnalysisView,
    sm: Set<int>,
    xs: Set<int>,
    ps: Set<int>,
    ti: int,
    ti_start: int,
)
    requires
        forall|i: int, j: int| 0 <= i < start.trail.len() && 0 <= j < start.trail.len()
            && #[trigger] start.reasons[i] == -1 && #[trigger] start.levels[j] == start.levels[i] ==> i <= j,
        walk_back_done(ps, ti, ti_start),
        forall|j: int| #[trigger] ps.contains(j) ==> j < ti_start,
        ps.subset_of(sm),
        sm.subset_of(xs),
        forall|j: int| #[trigger] xs.contains(j) ==> 0 <= j < start.trail.len(),
        forall|j: int| #[trigger] sm.contains(j) ==> (ps.contains(j) <==> start.levels[j] == start.cur),
        ps.remove(ti).len() > 0,
        start.reasons[ti] == -1,
    ensures
        false,
{
    vstd::set::lemma_set_choose_len(ps.remove(ti));
    let j = ps.remove(ti).choose();
    assert(ps.contains(j) && j != ti);
    assert(j < ti);
    assert(sm.contains(ti) && sm.contains(j));
    assert(start.levels[j] == start.cur && start.levels[ti] == start.cur);
    assert(xs.contains(j) && xs.contains(ti));
}

/// Every learned literal is the negation of a trail literal, so it names a variable below `n`.
pub(crate) proof fn lemma_learned_vars(start: AnalysisView, learned: Seq<i32>, n: int)
    requires
        forall|j: int| 0 <= j < start.trail.len() ==> abs_lit(#[trigger] start.trail[j]) < n,
        forall|m: int| #[trigger] view_clause(learned).contains(m) ==>
            exists|j: int| 0 <= j < start.trail.len() && m == -start.trail[j],
    ensures
        forall|k: int| 0 <= k < learned.len() ==> abs_lit(#[trigger] learned[k] as int) < n,
{
    assert forall|k: int| 0 <= k < learned.len() implies abs_lit(#[trigger] learned[k] as int) < n by {
        assert(view_clause(learned)[k] == learned[k] as int);
        assert(view_clause(learned).contains(learned[k] as int));
        let j = choose|j: int| 0 <= j < start.trail.len() && learned[k] as int == -start.trail[j];
        assert(abs_lit(start.trail[j]) < n);
    }
}

/// Raising the backjump level from `bj0` to `bj` keeps the first `i` literals of `prefix` false up
/// to it, so with literal `i` false up to `bj` the first `i + 1` are.
pub(crate) proof fn lemma_raise_backjump(start: AnalysisView, prefix: Seq<i32>, i: int, bj0: int, bj: int)
    requires
        0 <= i < prefix.len(),
        bj0 <= bj,
        forall|t: int| 0 <= t < i ==> false_upto(start.trail, start.levels, #[trigger] prefix[t] as int, bj0),
        false_upto(start.trail, start.levels, prefix[i] as int, bj),
    ensures
        forall|t: int| 0 <= t < i + 1 ==> false_upto(start.trail, start.levels, #[trigger] prefix[t] as int, bj),
{
    assert forall|t: int| 0 <= t < i + 1 implies
        false_upto(start.trail, start.levels, #[trigger] prefix[t] as int, bj) by {
        if t < i {
            lemma_false_upto_mono(start.trail, start.levels, prefix[t] as int, bj0, bj);
        }
    }
}

/// The literal `l` just folded (`lits[k]`, with marks `sm`, from `sm0`) is the pivot or false by a
/// marked position below `bound`: it is the pivot, or it was already seen (`seen_before`) and its
/// variable is marked, or it was just marked at the position that makes it false.
pub(crate) proof fn lemma_lit_folded(
    a: &crate::internal::assignment::Assignment,
    start: AnalysisView,
    rp: Seq<int>,
    sm0: Set<int>,
    sm: Set<int>,
    bound: int,
    has_piv: bool,
    pivot_lit: int,
    pivot: Option<i32>,
    l: i32,
    lits: Seq<int>,
    k: int,
    seen_before: bool,
)
    requires
        start.trail == trail_view(a),
        forall|j: int| 0 <= j < start.trail.len() ==> i32::MIN < #[trigger] start.trail[j],
        forall|i: int, j: int| 0 <= i < start.trail.len() && 0 <= j < start.trail.len() && i != j ==>
            #[trigger] start.trail[i] != (#[trigger] start.trail[j]) && start.trail[i] != -start.trail[j],
        0 <= bound <= start.trail.len(),
        0 <= k < lits.len(),
        lits[k] == l as int,
        has_piv == (rp.len() > 0),
        forall|r: int| #[trigger] rp.contains(r) ==> 0 <= r < start.trail.len(),
        rp.len() > 0 ==> pivot_lit == start.trail[rp.last()],
        rp.len() > 0 ==> pivot == Some(start.trail[rp.last()] as i32),
        rp.len() == 0 ==> pivot is None,
        forall|m: int| #[trigger] lits.contains(m) ==>
            (has_piv && m == pivot_lit) || exists|j: int| 0 <= j < bound && start.trail[j] == -m,
        sm0.subset_of(sm),
        forall|t: int| 0 <= t < k ==> #[trigger] folded(start.trail, sm0, bound, has_piv, pivot_lit, lits[t]),
        seen_before ==> marked(start.trail, sm0, abs_lit(l as int)),
        pivot != Some(l) && !seen_before ==>
            sm.contains(choose|j: int| 0 <= j < bound && start.trail[j] == -(l as int)),
    ensures
        forall|t: int| 0 <= t < k + 1 ==> #[trigger] folded(start.trail, sm, bound, has_piv, pivot_lit, lits[t]),
{
    let lit_i = l as int;
    let v = abs_lit(lit_i);
    assert(lits.contains(lit_i));
    if pivot == Some(l) {
        assert(has_piv);
        assert(rp.contains(rp.last()));
        lemma_trail_i32(a);
        assert(start.trail[rp.last()] <= i32::MAX && start.trail[rp.last()] > i32::MIN);
        assert(lit_i == pivot_lit);
    } else if seen_before {
        let j = choose|j: int| #[trigger] sm0.contains(j) && 0 <= j < start.trail.len() && abs_lit(start.trail[j]) == v;
        if !(has_piv && lit_i == pivot_lit) {
            let jf = choose|jf: int| 0 <= jf < bound && start.trail[jf] == -lit_i;
            lemma_pos_unique(start.trail, j, jf);
            assert(sm.contains(jf));
        }
    } else {
        let jp = choose|j: int| 0 <= j < bound && start.trail[j] == -lit_i;
        assert(sm.contains(jp));
    }
    lemma_folded_next(start.trail, sm0, sm, bound, has_piv, pivot_lit, lits, k);
}

} // verus!
