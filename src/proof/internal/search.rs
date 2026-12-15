// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Lemmas for `src/internal/search.rs`.

use vstd::prelude::*;

verus! {

#[allow(unused_imports)]
use crate::internal::*;
#[allow(unused_imports)]
use crate::internal::search::*;
#[allow(unused_imports)]
use crate::internal::assume::FailedCore;
#[allow(unused_imports)]
use crate::internal::external_propagate::ExternalPropOutcome;
#[allow(unused_imports)]
use crate::internal::incremental::IncrementalState;
#[allow(unused_imports)]
use crate::internal::{CdclOutcome, Internal, Reason};
#[allow(unused_imports)]
use crate::Terminator;
#[allow(unused_imports)]
use crate::Tracer;
#[allow(unused_imports)]
use crate::incremental::ExternalPropagator;
#[allow(unused_imports)]
use crate::incremental::SolveResult;
#[allow(unused_imports)]
use crate::incremental::*;
#[allow(unused_imports)]
use ipasir_spec::notifications::*;
#[allow(unused_imports)]
use crate::proof::notifications::*;
#[allow(unused_imports)]
use crate::proof_log::ProofStep;
#[allow(unused_imports)]
use crate::specs::protocol::*;
#[allow(unused_imports)]
use crate::proof::protocol::*;
#[allow(unused_imports)]
use crate::tracer::ProofRecorder;
#[allow(unused_imports)]
use crate::proof::consistency::*;
#[allow(unused_imports)]
use crate::proof::equisat::*;
#[allow(unused_imports)]
use crate::specs::proof_semantics::*;
#[allow(unused_imports)]
use crate::specs::satisfiability::*;
#[allow(unused_imports)]
use crate::internal::clausedb::*;
#[allow(unused_imports)]
use crate::internal::assignment::*;
#[allow(unused_imports)]
use crate::internal::analyze::*;
#[allow(unused_imports)]
use crate::proof::analysis::*;
#[allow(unused_imports)]
use crate::proof::closure::*;
#[allow(unused_imports)]
use crate::proof::refutation::*;
#[allow(unused_imports)]
use crate::proof::rup::*;
#[allow(unused_imports)]
use crate::proof::trail::*;
#[allow(unused_imports)]
use crate::internal::external_propagate::*;
#[allow(unused_imports)]
use crate::internal::assume::*;
#[allow(unused_imports)]
use crate::internal::heap::*;
#[allow(unused_imports)]
use crate::internal::watch::*;
#[allow(unused_imports)]
use crate::tracer::*;

/// Ants that are IDs of live clauses of the DB are live clauses of the proof.
pub(crate) proof fn lemma_db_ants_live(db: Seq<ClauseEntry>, steps: Seq<ProofStep>, ants: Seq<i64>)
    requires
        consistent(db, steps),
        proof_clauses(steps).len() <= i64::MAX,
        forall|m: int| 0 <= m < ants.len() ==> exists|ci: int| 0 <= ci < db.len() && !(#[trigger] db[ci]).deleted
            && #[trigger] ants[m] == db[ci].id as i64,
    ensures
        all_live(steps, ants),
{
    assert forall|m: int| 0 <= m < ants.len() implies live(steps, #[trigger] ants[m] as int) by {
        let ci = choose|ci: int| 0 <= ci < db.len() && !(#[trigger] db[ci]).deleted && ants[m] == db[ci].id as i64;
        assert(1 <= db[ci].id <= proof_clauses(steps).len());
        assert(ants[m] as int == db[ci].id);
    }
}

/// The clause made of the negations of `core` views as `negated_core(core)`.
pub(crate) proof fn lemma_negated_core(core: Seq<i32>, clause: Seq<i32>)
    requires
        clause.len() == core.len(),
        forall|k: int| 0 <= k < core.len() ==> #[trigger] clause[k] == -core[k],
    ensures
        view_clause(clause) == negated_core(core),
{
    assert(view_clause(clause) =~= negated_core(core));
}

/// A justified core of a proof whose inputs' models extend to its live clauses, with no variable
/// touched, is refuted by the inputs: every model of them falsifies a literal of the core.
pub(crate) proof fn lemma_core_refuted(steps: Seq<ProofStep>, assumptions: Seq<i32>, core: Seq<i32>)
    requires
        core_justified(assumptions, core, steps),
        models_extend(originals(steps), proof_clauses(steps), proof_dead(steps), proof_touched(steps)),
        forall|v: int| !proof_touched(steps).contains(v),
    ensures
        core_refuted(originals(steps), core),
{
    let f = originals(steps);
    let g = proof_clauses(steps);
    if !has_clash(core) {
        let id = choose|id: int| #[trigger] live(steps, id) && proof_clauses(steps)[id - 1] == negated_core(core);
        assert(!proof_dead(steps).contains(id));
        assert(untouched_clause(proof_touched(steps), g[id - 1]));
        lemma_models_extend_clause(f, g, proof_dead(steps), proof_touched(steps), id);
    }
    assert forall|a: crate::specs::satisfiability::Assignment| formula_satisfied(a, f) implies
        exists|k: int| 0 <= k < core.len() && !lit_satisfied(a, #[trigger] core[k] as int) by {
        if has_clash(core) {
            let (j, k) = choose|j: int, k: int| 0 <= j < core.len() && 0 <= k < core.len() && #[trigger] core[j] as int == -(#[trigger] core[k] as int);
            if lit_satisfied(a, core[j] as int) {
                assert(!lit_satisfied(a, core[k] as int));
            }
        } else {
            let id = choose|id: int| #[trigger] live(steps, id) && proof_clauses(steps)[id - 1] == negated_core(core);
            let c = negated_core(core);
            assert(clause_satisfied(a, g[id - 1]));
            let i = choose|i: int| 0 <= i < c.len() && lit_satisfied(a, #[trigger] c[i]);
            assert(c[i] == -(core[i] as int));
            assert(core[i] != 0);
            assert(!lit_satisfied(a, core[i] as int));
        }
    }
}

/// Preserving composes.
pub(crate) proof fn lemma_preserved_trans(s0: &Internal, s1: &Internal, s2: &Internal)
    requires
        s1.preserved_from(s0),
        s2.preserved_from(s1),
    ensures
        s2.preserved_from(s0),
{
    lemma_placed_trans(s0, s1, s2);
    let a0 = &s0.assignment;
    let a1 = &s1.assignment;
    let a2 = &s2.assignment;
    let t0 = trail_view(a0);
    assert forall|j: int| 0 <= j < t0.len() && #[trigger] trail_levels(a0)[j] <= cur_level_view(a2) implies
        exists|m: int| 0 <= m < trail_view(a2).len() && trail_view(a2)[m] == t0[j]
            && trail_levels(a2)[m] == trail_levels(a0)[j] by {
        let k = choose|k: int| 0 <= k < trail_view(a1).len() && trail_view(a1)[k] == t0[j]
            && trail_levels(a1)[k] == trail_levels(a0)[j];
        assert(trail_levels(a1)[k] <= cur_level_view(a2));
    }
}

/// Literals of the first `m` variables are literals of the first `n >= m`.
pub(crate) proof fn lemma_assumptions_ok_mono(a: Seq<i32>, m: int, n: int)
    requires
        assumptions_ok(a, m),
        m <= n,
    ensures
        assumptions_ok(a, n),
{
    assert forall|k: int| 0 <= k < a.len() implies lit_ok(#[trigger] a[k] as int, n) by {
        assert(lit_ok(a[k] as int, m));
    }
}

/// Swapping the first and last literals keeps the set of literals and keeps them in range.
pub(crate) proof fn lemma_swap_in_range(original: Seq<i32>, swapped: Seq<i32>, last: int, n: int)
    requires
        original.len() >= 1,
        last == original.len() - 1,
        swapped == original.update(0, original[last]).update(last, original[0]),
        forall|k: int| 0 <= k < original.len() ==> abs_lit(#[trigger] original[k] as int) < n,
    ensures
        same_lits(view_clause(original), view_clause(swapped)),
        forall|k: int| 0 <= k < swapped.len() ==> abs_lit(#[trigger] swapped[k] as int) < n,
{
    lemma_swap_same_lits(original, 0, last);
    assert forall|k: int| 0 <= k < swapped.len() implies abs_lit(#[trigger] swapped[k] as int) < n by {
        if k == 0 {
            assert(swapped[0] == original[last]);
        } else if k == last {
            assert(swapped[k] == original[0]);
        } else {
            assert(swapped[k] == original[k]);
        }
    }
}

/// A second swap (slots 1 and `h`) keeps the set of literals the first one kept.
pub(crate) proof fn lemma_two_swaps_same_lits(original: Seq<i32>, swapped: Seq<i32>, now: Seq<i32>, h: int)
    requires
        same_lits(view_clause(original), view_clause(swapped)),
        1 < swapped.len(),
        0 <= h < swapped.len(),
        now == swapped.update(1, swapped[h]).update(h, swapped[1]),
    ensures
        same_lits(view_clause(original), view_clause(now)),
{
    lemma_swap_same_lits(swapped, 1, h);
    lemma_same_lits_trans(view_clause(original), view_clause(swapped), view_clause(now));
}

/// An empty slice views as the empty clause.
pub(crate) proof fn lemma_empty_view(s: Seq<i32>)
    requires
        s.len() == 0,
    ensures
        s == Seq::<i32>::empty(),
        view_clause(s) == Seq::<int>::empty(),
{
    assert(s =~= Seq::<i32>::empty());
    assert(view_clause(s) =~= Seq::<int>::empty());
}

/// The literals of an asserting learned clause are literals of the solver's variables: each is
/// the negation of a trail literal.
pub(crate) proof fn lemma_learned_lits(a: &crate::internal::assignment::Assignment, t: Seq<int>, lv: Seq<int>, cur: int, c: Seq<i32>, bj: int, num_vars: int)
    requires
        asg_wf(a),
        t == trail_view(a),
        num_vars_view(a) == num_vars + 1,
        asserts_after_backjump(t, lv, cur, c, bj),
    ensures
        forall|k: int| 0 <= k < c.len() ==> lit_ok(#[trigger] view_clause(c)[k], num_vars),
{
    lemma_asg_facts(a);
    assert forall|k: int| 0 <= k < c.len() implies lit_ok(#[trigger] view_clause(c)[k], num_vars) by {
        if k == c.len() - 1 {
            let j = choose|j: int| 0 <= j < t.len() && t[j] == -(c.last() as int) && lv[j] == cur;
            assert(abs_lit(t[j]) == abs_lit(c[k] as int));
        } else {
            let j = choose|j: int| 0 <= j < t.len() && #[trigger] t[j] == -(c[k] as int) && lv[j] <= bj;
            assert(abs_lit(t[j]) == abs_lit(c[k] as int));
        }
    }
}

/// Skipping assumption `a[i]` (`i` is `next_assumption` of `s0`), which is already true, keeps the
/// placed assumptions: it is at a level up to the current one, which is at most `i`.
pub(crate) proof fn lemma_placed_skip(s0: &Internal, s1: &Internal, a: Seq<i32>)
    requires
        asg_wf(&s0.assignment),
        s1.assignment == s0.assignment,
        (s0.incremental.next_assumption as int) < a.len(),
        s1.incremental.next_assumption == s0.incremental.next_assumption + 1,
        trail_view(&s0.assignment).contains(a[s0.incremental.next_assumption as int] as int),
    ensures
        s0.assumptions_placed(a) ==> s1.assumptions_placed(a),
{
    if !s0.assumptions_placed(a) {
        return;
    }
    let as0 = &s0.assignment;
    let t = trail_view(as0);
    let lv = trail_levels(as0);
    let i0 = s0.incremental.next_assumption as int;
    lemma_asg_facts(as0);
    let k = choose|k: int| 0 <= k < t.len() && t[k] == a[i0] as int;
    assert(lv[k] == level_view(as0, abs_lit(t[k])));
    assert(assumption_placed_at(t, lv, a[i0] as int, i0));
    assert forall|i: int| 0 <= i < i0 + 1 implies #[trigger] assumption_placed_at(t, lv, a[i] as int, i) by {}
}

/// Placing assumption `a[i]` (`i` is `next_assumption` of `s0`) as the decision of a new level
/// (`s1`) keeps the placed assumptions: the new level is at most `i + 1`.
pub(crate) proof fn lemma_placed_decided(s0: &Internal, s1: &Internal, a: Seq<i32>)
    requires
        s0.assumptions_placed(a),
        asg_wf(&s0.assignment),
        asg_wf(&s1.assignment),
        (s0.incremental.next_assumption as int) < a.len(),
        s1.incremental.next_assumption == s0.incremental.next_assumption + 1,
        trail_view(&s1.assignment) == trail_view(&s0.assignment).push(a[s0.incremental.next_assumption as int] as int),
        trail_levels(&s1.assignment) == trail_levels(&s0.assignment).push(cur_level_view(&s0.assignment) + 1),
        cur_level_view(&s1.assignment) == cur_level_view(&s0.assignment) + 1,
    ensures
        s1.assumptions_placed(a),
{
    let t0 = trail_view(&s0.assignment);
    let t1 = trail_view(&s1.assignment);
    let lv0 = trail_levels(&s0.assignment);
    let lv1 = trail_levels(&s1.assignment);
    let i0 = s0.incremental.next_assumption as int;
    assert(t1[t0.len() as int] == a[i0] as int);
    assert(assumption_placed_at(t1, lv1, a[i0] as int, i0));
    assert forall|i: int| 0 <= i < i0 + 1 implies #[trigger] assumption_placed_at(t1, lv1, a[i] as int, i) by {
        if i < i0 {
            assert(assumption_placed_at(t0, lv0, a[i] as int, i));
            let k = choose|k: int| 0 <= k < t0.len() && #[trigger] t0[k] == a[i] as int && lv0[k] <= i + 1;
            assert(t1[k] == t0[k] && lv1[k] == lv0[k]);
        }
    }
}

/// A free decision (`s1`, the trail of `s0` with one literal appended, `next_assumption` the same)
/// keeps the assumptions placed once all of them are.
pub(crate) proof fn lemma_placed_all(s0: &Internal, s1: &Internal)
    requires
        trail_view(&s1.assignment) == trail_view(&s0.assignment).push(trail_view(&s1.assignment).last()),
        trail_levels(&s1.assignment) == trail_levels(&s0.assignment).push(trail_levels(&s1.assignment).last()),
        s1.incremental.next_assumption == s0.incremental.next_assumption,
    ensures
        forall|a: Seq<i32>| #[trigger] s0.assumptions_placed(a) && s0.incremental.next_assumption == a.len()
            ==> s1.assumptions_placed(a),
{
    let t0 = trail_view(&s0.assignment);
    let t1 = trail_view(&s1.assignment);
    let lv0 = trail_levels(&s0.assignment);
    let lv1 = trail_levels(&s1.assignment);
    assert forall|a: Seq<i32>| #[trigger] s0.assumptions_placed(a) && s0.incremental.next_assumption == a.len()
        implies s1.assumptions_placed(a) by {
        assert forall|i: int| 0 <= i < s1.incremental.next_assumption as int implies
            #[trigger] assumption_placed_at(t1, lv1, a[i] as int, i) by {
            assert(assumption_placed_at(t0, lv0, a[i] as int, i));
            let k = choose|k: int| 0 <= k < t0.len() && #[trigger] t0[k] == a[i] as int && lv0[k] <= i + 1;
            assert(t1[k] == t0[k] && lv1[k] == lv0[k]);
        }
    }
}

/// Backjumping (`s1`: whole levels lost, `next_assumption` lowered to at most the new level) keeps
/// the placed assumptions: assumption `i` below the new `next_assumption` is at a level up to
/// `i + 1`, at most the new level, so it is kept.
pub(crate) proof fn lemma_placed_backjump(s0: &Internal, s1: &Internal)
    requires
        asg_wf(&s0.assignment),
        asg_wf(&s1.assignment),
        s1.trail_kept_from(s0),
        s1.incremental.next_assumption as int == if (s0.incremental.next_assumption as int) <= cur_level_view(&s1.assignment) {
            s0.incremental.next_assumption as int
        } else {
            cur_level_view(&s1.assignment)
        },
    ensures
        s1.assumptions_placed_kept(s0),
{
    let a0 = &s0.assignment;
    let a1 = &s1.assignment;
    let t0 = trail_view(a0);
    let t1 = trail_view(a1);
    let lv0 = trail_levels(a0);
    let lv1 = trail_levels(a1);
    let n1 = s1.incremental.next_assumption as int;
    assert forall|a: Seq<i32>| #[trigger] s0.assumptions_placed(a) implies s1.assumptions_placed(a) by {
        assert forall|i: int| 0 <= i < n1 implies #[trigger] assumption_placed_at(t1, lv1, a[i] as int, i) by {
            assert(assumption_placed_at(t0, lv0, a[i] as int, i));
            let k = choose|k: int| 0 <= k < t0.len() && #[trigger] t0[k] == a[i] as int && lv0[k] <= i + 1;
            assert(lv0[k] <= cur_level_view(a1));
            let m = choose|m: int| 0 <= m < t1.len() && t1[m] == t0[k] && lv1[m] == lv0[k];
        }
    }
}

/// Backjumping to `nl` (`s1`) keeps every unassigned variable in the heap: a variable unassigned
/// by it was at a level above `nl`, and the backjump inserts those.
pub(crate) proof fn lemma_backjump_decision_heap(s0: &Internal, s1: &Internal, nl: int)
    requires
        s0.cdcl_invariant(),
        asg_wf(&s1.assignment),
        backjumped(&s0.assignment, &s1.assignment, nl),
        s1.num_vars == s0.num_vars,
        s1.used == s0.used,
        forall|u: int| #[trigger] in_decision_heap(&s0.order, u) ==> in_decision_heap(&s1.order, u),
        forall|j: int| 0 <= j < trail_view(&s0.assignment).len() && #[trigger] trail_levels(&s0.assignment)[j] > nl ==>
            in_decision_heap(&s1.order, abs_lit(trail_view(&s0.assignment)[j])),
    ensures
        s1.unassigned_in_decision_heap(),
{
    let a0 = &s0.assignment;
    let a1 = &s1.assignment;
    let t0 = trail_view(a0);
    let t1 = trail_view(a1);
    lemma_asg_facts(a0);
    lemma_asg_facts(a1);
    assert forall|v: int| 1 <= v <= s1.num_vars && v != 0 && s1.is_used(v) && !on_trail(a1, v) implies
        #[trigger] in_decision_heap(&s1.order, v) by {
        if on_trail(a0, v) {
            let j = choose|j: int| 0 <= j < t0.len() && abs_lit(#[trigger] t0[j]) == v;
            if trail_levels(a0)[j] <= nl {
                assert(t1.contains(t0[j]));
                let k = choose|k: int| 0 <= k < t1.len() && t1[k] == t0[j];
                assert(abs_lit(t1[k]) == v);
            }
        } else {
            assert(in_decision_heap(&s0.order, v));
        }
    }
}

/// Backjumping to `nl` (`s1`, with the cursor moved back to `start` when past it) keeps the watches
/// complete.
pub(crate) proof fn lemma_backjump_complete(s0: &Internal, s1: &Internal, nl: int, start: int)
    requires
        s0.trail_inv_with(level_start_view(&s0.assignment)),
        asg_wf(&s0.assignment),
        s0.watches_complete(),
        0 <= nl,
        asg_wf(&s1.assignment),
        backtracked(&s0.assignment, &s1.assignment, nl, start),
        s1.watches == s0.watches,
        s1.clauses == s0.clauses,
        s1.propagated == if s0.propagated <= start { s0.propagated } else { start as usize },
    ensures
        s1.watches_complete(),
{
    let a0 = &s0.assignment;
    let a1 = &s1.assignment;
    let t0 = trail_view(a0);
    let lv0 = trail_levels(a0);
    let ls0 = level_start_view(a0);
    lemma_asg_facts(a0);
    if cur_level_view(a0) <= nl {
        reveal(watch_complete);
        assert(trail_levels(a1) =~= lv0);
    } else {
        let src = choose|src: Seq<int>| #[trigger] kept_positions(t0, trail_view(a1), src, lv0, nl, start);
        lemma_backtracked_seqs(a0, a1, nl, start, src);
        lemma_level_starts(t0, trail_reasons(a0), lv0, ls0, db_view(&s0.clauses));
        lemma_watch_complete_backtrack(
            watch_lists(s0.watches@), db_view(&s0.clauses), t0, lv0, ls0, s0.propagated as int,
            trail_view(a1), trail_levels(a1), level_start_view(a1), s1.propagated as int, nl, start, src,
        );
    }
}

/// Backtracking the trail to level `nl` (keeping the positions `src`, the first `start` in place)
/// and moving the cursor back to `start` when past it keeps the watches complete: a position kept
/// below the cursor is kept in place, and the literal that made a clause true by it is at a level
/// that started before it, so it is kept too.
pub(crate) proof fn lemma_watch_complete_backtrack(
    ws: Seq<Seq<Watch>>,
    db: Seq<ClauseEntry>,
    t0: Seq<int>,
    lv0: Seq<int>,
    ls0: Seq<int>,
    p0: int,
    t1: Seq<int>,
    lv1: Seq<int>,
    ls1: Seq<int>,
    p1: int,
    nl: int,
    start: int,
    src: Seq<int>,
)
    requires
        watch_complete(ws, db, t0, lv0, ls0, p0),
        lv0.len() == t0.len(),
        0 <= nl < ls0.len(),
        ls1 == ls0.subrange(0, nl),
        start == ls0[nl],
        kept_positions(t0, t1, src, lv0, nl, start),
        lv1 == Seq::new(t1.len(), |i: int| lv0[src[i]]),
        forall|d: int, e: int| 0 <= d < e < ls0.len() ==> #[trigger] ls0[d] < #[trigger] ls0[e],
        forall|k: int| 0 <= k < t0.len() ==> 0 <= #[trigger] lv0[k] <= ls0.len(),
        p1 == if p0 <= start { p0 } else { start },
    ensures
        watch_complete(ws, db, t1, lv1, ls1, p1),
{
    reveal(watch_complete);
    if ls1.len() > 0 {
        assert(ls1.last() == ls0[nl - 1]);
        assert(ls0[nl - 1] < ls0[nl]);
    }
    if ls0.len() - 1 > nl {
        assert(ls0[nl] < ls0[ls0.len() - 1]);
    }
    assert forall|c: int| 0 <= c < db.len() && !(#[trigger] db[c]).deleted implies
        clause_watch_complete(t1, lv1, ls1, p1, db[c].lits) by {
        let lits = db[c].lits;
        assert(clause_watch_complete(t0, lv0, ls0, p0, lits));
        if lits.len() < 2 {
            let k = choose|k: int| 0 <= k < t0.len() && #[trigger] lits.contains(t0[k]) && lv0[k] == 0;
            let i2 = choose|i2: int| 0 <= i2 < src.len() && #[trigger] src[i2] == k;
            assert(t1[i2] == t0[k] && lv1[i2] == lv0[k]);
        } else {
            assert forall|j0: int, j1: int| #![trigger t1[j0], t1[j1]]
                0 <= j0 < p1 && 0 <= j1 < p1 && t1[j0] == -lits[0] && t1[j1] == -lits[1]
                implies clause_true_by_position(t1, lv1, ls1, lits, later_position(j0, j1)) by {
                let j = later_position(j0, j1);
                assert(src[j0] == j0 && src[j1] == j1);
                assert(t0[j0] == t1[j0] && t0[j1] == t1[j1]);
                assert(clause_true_by_position(t0, lv0, ls0, lits, j));
                let k = choose|k: int| 0 <= k < t0.len() && #[trigger] lits.contains(t0[k]) && (lv0[k] == 0 || ls0[lv0[k] - 1] <= j);
                if lv0[k] != 0 && lv0[k] - 1 > nl {
                    assert(ls0[nl] < ls0[lv0[k] - 1]);
                }
                let i2 = choose|i2: int| 0 <= i2 < src.len() && #[trigger] src[i2] == k;
                assert(t1[i2] == t0[k] && lv1[i2] == lv0[k]);
            }
        }
    }
}

/// Pushing a step that adds a clause to the proof only (`steps`, from `steps0`) keeps `db`
/// consistent with it, and the added clause is live and last.
pub(crate) proof fn lemma_proof_step_added(db: Seq<ClauseEntry>, steps0: Seq<ProofStep>, steps: Seq<ProofStep>)
    requires
        consistent(db, steps0),
        steps == steps0.push(steps.last()),
        adds_clause(steps.last()),
        !(steps.last() is Original),
    ensures
        consistent(db, steps),
        proof_clauses(steps) == match steps.last() {
            ProofStep::Add { clause, .. } => proof_clauses(steps0).push(clause),
            ProofStep::AddEquisat { clause, .. } => proof_clauses(steps0).push(clause),
            _ => proof_clauses(steps0),
        },
        originals(steps) == originals(steps0),
        live(steps, proof_clauses(steps).len() as int),
        proof_clauses(steps).len() == proof_clauses(steps0).len() + 1,
{
    lemma_proof_only_step(db, steps0, steps.last());
    lemma_push_step(steps0, steps.last());
    lemma_fresh_live(steps0, steps);
}

/// The core `pair` of an assumption `a` whose negation is also assumed is justified by the clash.
pub(crate) proof fn lemma_clash_core(assumptions: Seq<i32>, pair: Seq<i32>, a: i32, steps: Seq<ProofStep>)
    requires
        failed_core_ok(FailedCore::Clash(a), assumptions, steps),
        pair.len() == 2,
        pair[0] == a,
        pair[1] == -a,
    ensures
        core_justified(assumptions, pair, steps),
{
    let k = choose|k: int| 0 <= k < assumptions.len() && #[trigger] assumptions[k] as int == -(a as int);
    assert(assumptions[k] == pair[1]);
    assert(pair[0] as int == -(pair[1] as int));
    assert(has_clash(pair));
}

/// A derived core whose negations `clause` were recorded as clause `id` (live in `steps0`) is
/// justified once the conclusion is pushed (`steps`).
pub(crate) proof fn lemma_derived_core(
    assumptions: Seq<i32>,
    n: int,
    core: Seq<i32>,
    clause: Seq<i32>,
    id: int,
    steps0: Seq<ProofStep>,
    steps: Seq<ProofStep>,
)
    requires
        assumptions_ok(assumptions, n),
        core.len() >= 1,
        forall|k: int| 0 <= k < core.len() ==> assumptions.contains(#[trigger] core[k]),
        clause.len() == core.len(),
        forall|k: int| 0 <= k < core.len() ==> #[trigger] clause[k] == -core[k],
        live(steps0, id),
        id == proof_clauses(steps0).len(),
        proof_clauses(steps0).last() == view_clause(clause),
        pushed_conclusion(steps, steps0),
        proof_clauses(steps) == proof_clauses(steps0),
    ensures
        core_justified(assumptions, core, steps),
{
    lemma_negated_core(core, clause);
    assert(live(steps, id));
    assert(proof_clauses(steps)[id - 1] == negated_core(core));
    assert forall|k: int| 0 <= k < core.len() implies #[trigger] core[k] != 0 by {
        assert(assumptions.contains(core[k]));
        let j = choose|j: int| 0 <= j < assumptions.len() && assumptions[j] == core[k];
        assert(lit_ok(assumptions[j] as int, n));
    }
}

impl Internal {
    /// Recording a conclusion (`rec`, from `rec0`) keeps the clause DB consistent with the proof.
    pub(crate) proof fn lemma_concluded(&self, rec: &ProofRecorder<'_>, rec0: &ProofRecorder<'_>)
        requires
            self.proof_consistent(rec0),
            pushed_conclusion(rec.steps(), rec0.steps()),
            rec.no_touched(),
            rec.trace_ok(),
        ensures
            self.proof_consistent(rec),
    {
        lemma_conclusion_consistent(db_view(&self.clauses), rec0.steps(), rec.steps().last());
        lemma_push_step(rec0.steps(), rec.steps().last());
    }

    /// Backjumping to the root (`s1`) leaves the search at the root, with a root conflict still
    /// false.
    pub(crate) proof fn lemma_backjumped_to_root(&self, s1: &Internal)
        requires
            self.cdcl_invariant(),
            self.root_conflict matches Some(c) ==> self.root_refuted(c as int),
            s1.backjumped_from(self, 0),
            s1.num_vars == self.num_vars,
            self.watches_complete() ==> s1.watches_complete(),
            s1.assumptions_placed_kept(self),
        ensures
            s1.at_root(),
            s1.preserved_from(self),
    {
        self.lemma_backjump_kept(s1, 0);
        self.lemma_root_conflict_kept(s1);
        lemma_asg_facts(&self.assignment);
        lemma_asg_facts(&s1.assignment);
    }

    /// What a solve's result means for the inputs of `rec`: `Unsat` with no failed assumption
    /// refutes them, and `Sat` comes with an assignment that satisfies them.
    pub(crate) proof fn lemma_solved_theorems(&self, old: &Internal, rec: &ProofRecorder<'_>, rec0: &ProofRecorder<'_>, r: SolveResult)
        requires
            self.solved_from(old, rec, rec0, r),
            models_extend(originals(rec.steps()), proof_clauses(rec.steps()), proof_dead(rec.steps()), proof_touched(rec.steps())),
            forall|v: int| !proof_touched(rec.steps()).contains(v),
        ensures
            r is Unsat && self.incremental.failed_core@.len() == 0 ==> !is_satisfiable(originals(rec.steps())),
            self.incremental.failed_core@.len() > 0 ==> core_refuted(originals(rec.steps()), self.incremental.failed_core@),
            r is Sat ==> formula_satisfied(|v: int| self.holds(v), originals(rec.steps())),
            r is Sat ==> forall|k: int| 0 <= k < originals(rec.steps()).len() ==>
                self.holds_some(#[trigger] originals(rec.steps())[k]),
    {
        if r is Unsat && self.incremental.failed_core@.len() == 0 {
            lemma_live_empty_unsat(rec.steps());
        }
        if self.incremental.failed_core@.len() > 0 {
            lemma_core_refuted(rec.steps(), old.incremental.assumptions@, self.incremental.failed_core@);
        }
        if r is Sat {
            self.lemma_model_satisfies(rec);
        }
    }

    /// When every live clause has a true literal, the model of the trail satisfies every input of
    /// `rec`.
    pub(crate) proof fn lemma_model_of_trail(&self, rec: &ProofRecorder<'_>, m: Seq<bool>)
        requires
            self.cdcl_invariant(),
            self.proof_consistent(rec),
            self.model_ok(),
            self.model_of_trail(m),
        ensures
            formula_satisfied(assignment_of(m), originals(rec.steps())),
    {
        let f = originals(rec.steps());
        let t = trail_view(&self.assignment);
        let a = assignment_of(m);
        self.lemma_model_satisfies(rec);
        lemma_asg_facts(&self.assignment);
        assert forall|k: int| 0 <= k < f.len() implies clause_satisfied(a, #[trigger] f[k]) by {
            assert(self.holds_some(f[k]));
            let l = choose|l: int| f[k].contains(l) && #[trigger] self.holds(l);
            let i = choose|i: int| 0 <= i < f[k].len() && f[k][i] == l;
            let j = choose|j: int| 0 <= j < t.len() && t[j] == l;
            assert(abs_lit(t[j]) < self.num_vars + 1);
            if l < 0 {
                if self.holds(-l) {
                    let j2 = choose|j2: int| 0 <= j2 < t.len() && t[j2] == -l;
                    assert(abs_lit(t[j]) == abs_lit(t[j2]));
                }
                assert(!m[-l]);
            } else {
                assert(m[l]);
            }
            assert(lit_satisfied(a, f[k][i]));
        }
    }

    /// When every live clause of the DB has a true literal, the assignment satisfies every input
    /// of `rec`, which the DB holds.
    pub(crate) proof fn lemma_model_satisfies(&self, rec: &ProofRecorder<'_>)
        requires
            self.cdcl_invariant(),
            self.proof_consistent(rec),
            self.model_ok(),
        ensures
            formula_satisfied(|v: int| self.holds(v), originals(rec.steps())),
            forall|k: int| 0 <= k < originals(rec.steps()).len() ==>
                self.holds_some(#[trigger] originals(rec.steps())[k]),
    {
        let f = originals(rec.steps());
        let db = db_view(&self.clauses);
        let t = trail_view(&self.assignment);
        let a = |v: int| self.holds(v);
        lemma_asg_facts(&self.assignment);
        assert forall|k: int| 0 <= k < f.len() implies clause_satisfied(a, #[trigger] f[k]) by {
            assert(held(db, f[k]));
            let ci = choose|ci: int| 0 <= ci < db.len() && holds_original(#[trigger] db[ci], f[k]);
            assert(self.clause_true(ci));
            let l = choose|l: int| #[trigger] db[ci].lits.contains(l) && t.contains(l);
            assert(f[k].contains(l));
            let i = choose|i: int| 0 <= i < f[k].len() && f[k][i] == l;
            let j = choose|j: int| 0 <= j < t.len() && t[j] == l;
            if l < 0 {
                if t.contains(-l) {
                    let j2 = choose|j2: int| 0 <= j2 < t.len() && t[j2] == -l;
                    assert(abs_lit(t[j]) == abs_lit(t[j2]));
                }
            }
            assert(lit_satisfied(a, f[k][i]));
        }
        assert forall|k: int| 0 <= k < f.len() implies self.holds_some(#[trigger] f[k]) by {
            assert(held(db, f[k]));
            let ci = choose|ci: int| 0 <= ci < db.len() && holds_original(#[trigger] db[ci], f[k]);
            assert(self.clause_true(ci));
            let l = choose|l: int| #[trigger] db[ci].lits.contains(l) && t.contains(l);
            assert(f[k].contains(l));
        }
    }

    /// Preserving the state (`preserved_from`) keeps a root conflict false at the root.
    pub(crate) proof fn lemma_root_conflict_kept(&self, s1: &Internal)
        requires
            self.cdcl_invariant(),
            self.root_conflict matches Some(c) ==> self.root_refuted(c as int),
            s1.preserved_from(self),
        ensures
            s1.root_conflict matches Some(c) ==> s1.root_refuted(c as int),
    {
        if let Some(c) = self.root_conflict {
            let a0 = &self.assignment;
            let t0 = trail_view(a0);
            let t1 = trail_view(&s1.assignment);
            lemma_asg_facts(a0);
            lemma_asg_facts(&s1.assignment);
            let lits = db_view(&self.clauses)[c as int].lits;
            assert forall|l: int| lits.contains(l) implies exists|k: int| 0 <= k < t1.len() && #[trigger] t1[k] == -l by {
                let j = choose|j: int| 0 <= j < t0.len() && t0[j] == -l;
                assert(trail_levels(a0)[j] == level_view(a0, abs_lit(t0[j])));
                lemma_level_u32(a0, abs_lit(t0[j]));
                let k = choose|k: int| 0 <= k < t1.len() && #[trigger] t1[k] == t0[j] && trail_levels(&s1.assignment)[k] == trail_levels(a0)[j];
            }
        }
    }

    /// Once every assumption is placed, every assumption is on the trail.
    pub(crate) proof fn lemma_placed_all_hold(&self, a: Seq<i32>)
        requires
            self.assumptions_placed(a),
            self.incremental.next_assumption == a.len(),
        ensures
            self.all_hold(a),
    {
        let t = trail_view(&self.assignment);
        let lv = trail_levels(&self.assignment);
        assert forall|k: int| 0 <= k < a.len() implies t.contains(#[trigger] a[k] as int) by {
            assert(assumption_placed_at(t, lv, a[k] as int, k));
        }
    }

    /// At a propagation fixpoint with every variable assigned, complete watches give every live
    /// clause a true literal.
    pub(crate) proof fn lemma_fixpoint_model(&self)
        requires
            self.cdcl_invariant(),
            self.watches_complete(),
            self.propagated_to_trail_end(),
            self.all_assigned(),
        ensures
            self.model_ok(),
    {
        reveal(watch_complete);
        let a = &self.assignment;
        let db = db_view(&self.clauses);
        let t = trail_view(a);
        assert forall|c: int| 0 <= c < db.len() && !db[c].deleted implies #[trigger] self.clause_true(c) by {
            assert forall|m: int| #[trigger] db[c].lits.contains(m) implies t.contains(m) || t.contains(-m) by {
                assert(lit_ok(m, self.num_vars as int));
                assert(self.is_used(abs_lit(m)));
                let v = abs_lit(m);
                assert(self.holds(v) || self.holds(-v));
            }
            lemma_fixpoint_true(db, t, trail_levels(a), level_start_view(a), c);
        }
    }

    /// Opening a level at a propagation fixpoint (`s1`) and assigning its decision (`s2`) keeps the
    /// watches complete: the new level starts at the cursor.
    pub(crate) proof fn lemma_decided_complete(&self, s1: &Internal, s2: &Internal, lit: int)
        requires
            self.parts_ok(),
            self.trail_inv_with(level_start_view(&self.assignment)),
            self.watches_complete(),
            self.propagated_to_trail_end(),
            s1.new_trail_level_post(self),
            s2.assigned_from(s1, lit),
        ensures
            s2.watches_complete(),
    {
        reveal(watch_complete);
        let a = &self.assignment;
        let t = trail_view(a);
        lemma_asg_facts(a);
        lemma_clauses_watch_complete_grow(
            db_view(&self.clauses), t, trail_levels(a), level_start_view(a),
            trail_view(&s2.assignment), trail_levels(&s2.assignment), level_start_view(&s2.assignment),
            self.propagated as int,
        );
    }

    /// The learned clause `ci` (`clause`, ordered for watching against the assignment `a` before
    /// the backjump to `self`) starts with its asserting literal, unassigned, its other literals
    /// are false, and none is at a higher level than the second.
    pub(crate) proof fn lemma_learned_decision_heap(&self, a: &crate::internal::assignment::Assignment, s1: &Internal, c0: Seq<i32>, clause: Seq<i32>, ci: int)
        requires
            asg_wf(a),
            asg_wf(&self.assignment),
            forall|v: int| 0 <= v < num_vars_view(a) ==> #[trigger] level_view(&self.assignment, v) == level_view(a, v),
            clause.len() >= 1,
            clause[0] == c0.last(),
            forall|k: int| 0 <= k < clause.len() ==> abs_lit(#[trigger] clause[k] as int) < num_vars_view(a),
            forall|k: int| 1 <= k < clause.len() ==>
                level_view(a, abs_lit(#[trigger] clause[k] as int)) <= level_view(a, abs_lit(clause[1] as int)),
            s1.assignment == self.assignment,
            0 <= ci < db_view(&s1.clauses).len(),
            db_view(&s1.clauses)[ci].lits == view_clause(clause),
            !on_trail(&self.assignment, abs_lit(c0.last() as int)),
            s1.implied_by(c0.last() as int, ci),
        ensures
            ({
                let lits = db_view(&s1.clauses)[ci].lits;
                let lit = c0.last() as int;
                let a1 = &self.assignment;
                &&& lits.len() >= 1
                &&& lits[0] == lit
                &&& !trail_view(a1).contains(lit)
                &&& !trail_view(a1).contains(-lit)
                &&& lits.len() >= 2 && lits[1] != lit ==> trail_view(a1).contains(-lits[1])
                &&& forall|k: int| 1 <= k < lits.len() ==>
                    level_view(a1, abs_lit(#[trigger] lits[k])) <= level_view(a1, abs_lit(lits[1]))
            }),
    {
        let lits = db_view(&s1.clauses)[ci].lits;
        let lit = c0.last() as int;
        let a1 = &self.assignment;
        let t = trail_view(a1);
        lemma_asg_facts(a1);
        assert(lits[0] == lit);
        if t.contains(lit) {
            let j = choose|j: int| 0 <= j < t.len() && t[j] == lit;
            assert(abs_lit(t[j]) == abs_lit(lit));
        }
        if t.contains(-lit) {
            let j = choose|j: int| 0 <= j < t.len() && t[j] == -lit;
            assert(abs_lit(t[j]) == abs_lit(lit));
        }
        if lits.len() >= 2 {
            assert(lits.contains(lits[1]));
        }
        assert forall|k: int| 1 <= k < lits.len() implies
            level_view(a1, abs_lit(#[trigger] lits[k])) <= level_view(a1, abs_lit(lits[1])) by {
            assert(lits[k] == clause[k] as int);
            assert(lits[1] == clause[1] as int);
            assert(level_view(a, abs_lit(clause[k] as int)) <= level_view(a, abs_lit(clause[1] as int)));
        }
    }

    /// Recording the learned clause `ci` (`s1`), watching it on its first two literals (`s2`) and
    /// assigning its first literal `lit` (`s3`) keeps the watches complete. Every other literal is
    /// false at a level up to that of the second, so `lit` is assigned at a level that started
    /// before the second became false.
    pub(crate) proof fn lemma_learned_complete(&self, s1: &Internal, s2: &Internal, s3: &Internal, ci: int, lit: int)
        requires
            self.cdcl_invariant(),
            self.watches_complete(),
            ci == db_view(&self.clauses).len(),
            db_view(&s1.clauses) == db_view(&self.clauses).push(db_view(&s1.clauses).last()),
            s1.assignment == self.assignment,
            s1.propagated == self.propagated,
            s1.watches == self.watches,
            s2.clauses == s1.clauses,
            s2.assignment == s1.assignment,
            s2.propagated == s1.propagated,
            s2.watches@.len() == s1.watches@.len(),
            forall|x: int, c: int| 2 <= x < s2.watches@.len() ==>
                #[trigger] watch_count(watch_lists(s2.watches@)[x], c)
                    == watch_count(watch_lists(s1.watches@)[x], c)
                    + if c == ci && db_view(&s1.clauses)[ci].lits.len() >= 2 {
                        occ2(db_view(&s1.clauses)[ci].lits, lit_of_index(x))
                    } else { 0 },
            s3.assigned_from(s2, lit),
            ({
                let lits = db_view(&s1.clauses)[ci].lits;
                let a = &self.assignment;
                &&& lits.len() >= 1
                &&& lits[0] == lit
                &&& !trail_view(a).contains(lit)
                &&& !trail_view(a).contains(-lit)
                &&& lits.len() >= 2 && lits[1] != lit ==> trail_view(a).contains(-lits[1])
                &&& forall|k: int| 1 <= k < lits.len() ==>
                    level_view(a, abs_lit(#[trigger] lits[k])) <= level_view(a, abs_lit(lits[1]))
                &&& trail_levels(&s3.assignment).last() == 0 || exists|m: int|
                    #[trigger] lits.contains(m) && m != lit && level_view(a, abs_lit(m)) == trail_levels(&s3.assignment).last()
            }),
        ensures
            s3.watches_complete(),
    {
        reveal(watch_complete);
        let a = &self.assignment;
        let t = trail_view(a);
        let lv = trail_levels(a);
        let ls = level_start_view(a);
        let p = self.propagated as int;
        let db = db_view(&self.clauses);
        let db1 = db_view(&s1.clauses);
        let lits = db1[ci].lits;
        let t3 = trail_view(&s3.assignment);
        let lv3 = trail_levels(&s3.assignment);
        let ell = lv3.last();
        lemma_asg_facts(a);
        lemma_level_starts(t, trail_reasons(a), lv, ls, db);
        lemma_clauses_watch_complete_grow(db, t, lv, ls, t3, lv3, ls, p);
        let ws = watch_lists(self.watches@);
        let ws3 = watch_lists(s3.watches@);
        assert forall|x: int, c: int| 2 <= x < ws3.len() && 0 <= c < db1.len() && !(#[trigger] db1[c]).deleted
            && db1[c].lits.len() >= 2 implies occ2(db1[c].lits, lit_of_index(x)) <= #[trigger] watch_count(ws3[x], c) by {
            assert(watch_count(ws3[x], c) == watch_count(watch_lists(s2.watches@)[x], c));
            if c < ci {
                assert(db1[c] == db[c]);
                assert(occ2(db[c].lits, lit_of_index(x)) <= watch_count(ws[x], c));
            }
        }
        assert forall|c: int| 0 <= c < db1.len() && !(#[trigger] db1[c]).deleted implies
            clause_watch_complete(t3, lv3, ls, p, db1[c].lits) by {
            if c < ci {
                assert(db1[c] == db[c]);
            } else if lits.len() < 2 {
                if ell != 0 {
                    let m = choose|m: int| #[trigger] lits.contains(m) && m != lit && level_view(a, abs_lit(m)) == ell;
                    let k = choose|k: int| 0 <= k < lits.len() && lits[k] == m;
                }
                assert(t3[t.len() as int] == lit);
                assert(lits.contains(lit));
            } else {
                assert forall|j0: int, j1: int| #![trigger t3[j0], t3[j1]]
                    0 <= j0 < p && 0 <= j1 < p && t3[j0] == -lits[0] && t3[j1] == -lits[1]
                    implies clause_true_by_position(t3, lv3, ls, lits, later_position(j0, j1)) by {
                    assert(t3[j0] == t[j0]);
                    assert(t.contains(-lit));
                }
            }
        }
    }

    /// Observing variables (`s1`) without changing the current level keeps every trail literal.
    pub(crate) proof fn lemma_holds_kept(&self, s1: &Internal)
        requires
            self.cdcl_invariant(),
            s1.preserved_from(self),
            cur_level_view(&s1.assignment) == cur_level_view(&self.assignment),
        ensures
            forall|l: int| #[trigger] trail_view(&self.assignment).contains(l) ==> trail_view(&s1.assignment).contains(l),
    {
        let a0 = &self.assignment;
        let t0 = trail_view(a0);
        lemma_asg_facts(a0);
        assert forall|l: int| #[trigger] t0.contains(l) implies trail_view(&s1.assignment).contains(l) by {
            let j = choose|j: int| 0 <= j < t0.len() && t0[j] == l;
            assert(trail_levels(a0)[j] == level_view(a0, abs_lit(t0[j])));
            let k = choose|k: int| 0 <= k < trail_view(&s1.assignment).len() && trail_view(&s1.assignment)[k] == t0[j]
                && trail_levels(&s1.assignment)[k] == trail_levels(a0)[j];
        }
    }

    /// The search loop starts with nothing changed but the restart schedule and the next
    /// assumption.
    pub(crate) proof fn lemma_search_start(&self, s0: &Internal, rec: &ProofRecorder<'_>, assumptions: Seq<i32>, no_propagator: bool)
        requires
            s0.cdcl_invariant(),
            s0.watches_complete_unless_refuted(),
            s0.proof_consistent(rec),
            s0.root_conflict is None,
            *self == (Internal { schedule: self.schedule, incremental: self.incremental, ..*s0 }),
            self.incremental.observed == s0.incremental.observed,
            assumptions_ok(assumptions, s0.num_vars as int),
        ensures
            self.search_loop_kept(s0, rec, rec, assumptions, no_propagator),
    {
        assert(originals(rec.steps()).subrange(0, originals(rec.steps()).len() as int) =~= originals(rec.steps()));
    }

    /// A step that keeps the clause DB and the proof (`s1`) keeps the search loop going.
    pub(crate) proof fn lemma_search_kept(&self, s1: &Internal, s0: &Internal, rec: &ProofRecorder<'_>, rec0: &ProofRecorder<'_>, assumptions: Seq<i32>, no_propagator: bool)
        requires
            self.search_loop_kept(s0, rec, rec0, assumptions, no_propagator),
            s1.kept_from(self),
            s1.watches_complete(),
        ensures
            s1.search_loop_kept(s0, rec, rec0, assumptions, no_propagator),
    {
    }

    /// Propagating to fixpoint (`s1`, recording into `rec` since `rec1`) keeps the search loop
    /// going.
    pub(crate) proof fn lemma_search_searched(
        &self,
        s1: &Internal,
        rec1: &ProofRecorder<'_>,
        rec: &ProofRecorder<'_>,
        s0: &Internal,
        rec0: &ProofRecorder<'_>,
        assumptions: Seq<i32>,
        no_propagator: bool,
    )
        requires
            self.search_loop_kept(s0, rec1, rec0, assumptions, no_propagator),
            s1.searched_from(rec, rec1),
            s1.root_conflict == self.root_conflict,
            s1.num_vars == self.num_vars,
        ensures
            s1.search_loop_kept(s0, rec, rec0, assumptions, no_propagator),
    {
    }

    /// A round of external propagation (`s1`, recording into `rec` since `rec1`) keeps the search
    /// loop going.
    pub(crate) proof fn lemma_search_external(
        &self,
        s1: &Internal,
        rec1: &ProofRecorder<'_>,
        rec: &ProofRecorder<'_>,
        s0: &Internal,
        rec0: &ProofRecorder<'_>,
        assumptions: Seq<i32>,
        outcome: ExternalPropOutcome,
    )
        requires
            self.search_loop_kept(s0, rec1, rec0, assumptions, false),
            s1.external_round_post(self, rec, rec1, outcome),
        ensures
            s1.search_loop_progress(s0, rec, rec0, assumptions, false),
            !(outcome is FalsifiedClause && cur_level_view(&s1.assignment) == 0) ==>
                s1.search_loop_kept(s0, rec, rec0, assumptions, false),
    {
        let f0 = originals(rec0.steps());
        let f1 = originals(rec1.steps());
        let f = originals(rec.steps());
        assert(f.subrange(0, f0.len() as int) =~= f.subrange(0, f1.len() as int).subrange(0, f0.len() as int));
    }

    /// Observing variables (`s1`) keeps the search loop going.
    pub(crate) proof fn lemma_search_observed(&self, s1: &Internal, s0: &Internal, rec: &ProofRecorder<'_>, rec0: &ProofRecorder<'_>, assumptions: Seq<i32>)
        requires
            self.search_loop_kept(s0, rec, rec0, assumptions, false),
            s1.preserved_from(self),
        ensures
            s1.search_loop_kept(s0, rec, rec0, assumptions, false),
    {
    }

    /// Changing neither the clause DB nor the assignment (`s1`) keeps a model.
    pub(crate) proof fn lemma_model_frame(&self, s1: &Internal)
        requires
            s1.clauses == self.clauses,
            s1.assignment == self.assignment,
        ensures
            self.model_ok() ==> s1.model_ok(),
    {
        if self.model_ok() {
            assert forall|c: int| 0 <= c < db_view(&s1.clauses).len() && !db_view(&s1.clauses)[c].deleted implies
                #[trigger] s1.clause_true(c) by {
                assert(self.clause_true(c));
            }
        }
    }

    /// Observing variables (`s1`) without changing the current level keeps every trail literal,
    /// so a model stays a model.
    pub(crate) proof fn lemma_model_kept(&self, s1: &Internal)
        requires
            self.cdcl_invariant(),
            self.model_ok(),
            s1.preserved_from(self),
            cur_level_view(&s1.assignment) == cur_level_view(&self.assignment),
        ensures
            s1.model_ok(),
    {
        let a0 = &self.assignment;
        let t0 = trail_view(a0);
        lemma_asg_facts(a0);
        assert forall|c: int| 0 <= c < db_view(&s1.clauses).len() && !db_view(&s1.clauses)[c].deleted implies
            #[trigger] s1.clause_true(c) by {
            assert(self.clause_true(c));
            let l = choose|l: int| #[trigger] db_view(&self.clauses)[c].lits.contains(l) && t0.contains(l);
            let j = choose|j: int| 0 <= j < t0.len() && t0[j] == l;
            assert(trail_levels(a0)[j] == level_view(a0, abs_lit(t0[j])));
            let k = choose|k: int| 0 <= k < trail_view(&s1.assignment).len() && trail_view(&s1.assignment)[k] == t0[j]
                && trail_levels(&s1.assignment)[k] == trail_levels(a0)[j];
            assert(trail_view(&s1.assignment).contains(l));
        }
    }

    /// Having looked at every literal, `max` is the clause's highest level.
    pub(crate) proof fn lemma_max_level_done(&self, ci: int, max: int)
        requires
            self.max_level_inv(ci, db_view(&self.clauses)[ci].lits.len() as int, max),
        ensures
            self.max_level_at(ci, max),
    {
        let lits = db_view(&self.clauses)[ci].lits;
        assert forall|m: int| #[trigger] lits.contains(m) implies level_view(&self.assignment, abs_lit(m)) <= max by {
            let t = choose|t: int| 0 <= t < lits.len() && lits[t] == m;
        }
        if max != 0 {
            let t = choose|t: int| 0 <= t < lits.len() && level_view(&self.assignment, abs_lit(#[trigger] lits[t])) == max;
            assert(lits.contains(lits[t]));
        }
    }

    /// With the invariant, the state is preserved from itself.
    pub(crate) proof fn lemma_preserved_refl(&self)
        requires
            self.cdcl_invariant(),
        ensures
            self.preserved_from(self),
    {
        let t = trail_view(&self.assignment);
        assert forall|j: int| 0 <= j < t.len() && #[trigger] trail_levels(&self.assignment)[j] <= cur_level_view(&self.assignment) implies
            exists|k: int| 0 <= k < t.len() && #[trigger] t[k] == t[j] && trail_levels(&self.assignment)[k] == trail_levels(&self.assignment)[j] by {
            assert(t[j] == t[j]);
        }
    }

    /// Backjumping to `nl` (`s1`) preserves the state.
    pub(crate) proof fn lemma_backjump_kept(&self, s1: &Internal, nl: int)
        requires
            self.cdcl_invariant(),
            s1.backjumped_from(self, nl),
            s1.num_vars == self.num_vars,
            self.watches_complete() ==> s1.watches_complete(),
            s1.assumptions_placed_kept(self),
        ensures
            s1.preserved_from(self),
    {
        self.lemma_backjump_trail_kept(s1, nl);
    }

    /// Backjumping to `nl` (`s1`) keeps every trail literal at a level up to the new one.
    pub(crate) proof fn lemma_backjump_trail_kept(&self, s1: &Internal, nl: int)
        requires
            self.cdcl_invariant(),
            s1.backjumped_from(self, nl),
        ensures
            s1.trail_kept_from(self),
    {
        let a0 = &self.assignment;
        let a1 = &s1.assignment;
        let t0 = trail_view(a0);
        let t1 = trail_view(a1);
        lemma_asg_facts(a0);
        lemma_asg_facts(a1);
        assert forall|j: int| 0 <= j < t0.len() && #[trigger] trail_levels(a0)[j] <= cur_level_view(a1) implies
            exists|k: int| 0 <= k < t1.len() && #[trigger] t1[k] == t0[j] && trail_levels(a1)[k] == trail_levels(a0)[j] by {
            assert(t1.contains(t0[j]));
            let k = choose|k: int| 0 <= k < t1.len() && t1[k] == t0[j];
            assert(trail_levels(a1)[k] == level_view(a1, abs_lit(t1[k])));
        }
    }

    /// Growing the variables (`s1`) preserves the state.
    pub(crate) proof fn lemma_init_kept(&self, s1: &Internal, m: int)
        requires
            self.cdcl_invariant(),
            s1.init_variables_post(self, m),
        ensures
            s1.preserved_from(self),
    {
        lemma_asg_facts(&self.assignment);
        lemma_asg_facts(&s1.assignment);
        lemma_cur_level_of_starts(&self.assignment, &s1.assignment);
        lemma_placed_frame(self, s1);
        let t = trail_view(&self.assignment);
        assert forall|j: int| 0 <= j < t.len() && #[trigger] trail_levels(&self.assignment)[j] <= cur_level_view(&s1.assignment) implies
            exists|k: int| 0 <= k < trail_view(&s1.assignment).len() && trail_view(&s1.assignment)[k] == t[j]
                && trail_levels(&s1.assignment)[k] == trail_levels(&self.assignment)[j] by {
            assert(trail_view(&s1.assignment)[j] == t[j]);
        }
    }

    /// Propagating at the root (`s1`) keeps the clause DB consistent with the proof (it only
    /// reorders clause literals) and stays at the root (it keeps the level starts).
    pub(crate) proof fn lemma_root_propagated(&self, s1: &Internal, rec: &ProofRecorder<'_>)
        requires
            self.cdcl_invariant(),
            self.proof_consistent(rec),
            cur_level_view(&self.assignment) == 0,
            s1.cdcl_invariant(),
            s1.propagated_from(self),
        ensures
            s1.proof_consistent(rec),
            cur_level_view(&s1.assignment) == 0,
    {
        lemma_asg_facts(&self.assignment);
        lemma_asg_facts(&s1.assignment);
        lemma_reordered_consistent(db_view(&self.clauses), db_view(&s1.clauses), rec.steps());
    }

    /// After `pick_branch` (`s1`, only the decision heap changed since `self`) picked the
    /// unassigned variable of `lit`: the invariant still holds, a new level fits, and `lit` is in
    /// range.
    pub(crate) proof fn lemma_decision_ready<P: ExternalPropagator>(&self, s1: &Internal, lit: int, p: Option<Connected<P>>)
        requires
            self.cdcl_invariant(),
            *s1 == (Internal { order: s1.order, ..*self }),
            decision_heap_wf(&s1.order, self.num_vars + 1),
            1 <= abs_lit(lit) <= s1.num_vars,
            !on_trail(&s1.assignment, abs_lit(lit)),
            self.is_used(abs_lit(lit)),
            forall|u: int| u != abs_lit(lit) && #[trigger] in_decision_heap(&self.order, u)
                && self.is_used(u) && !on_trail(&self.assignment, u) ==> in_decision_heap(&s1.order, u),
        ensures
            s1.parts_ok(),
            s1.trail_inv_with(level_start_view(&s1.assignment)),
            watches_ok(watch_lists(s1.watches@), db_view(&s1.clauses)),
            s1.unassigned_in_decision_heap_except(abs_lit(lit)),
            cur_level_view(&s1.assignment) < u32::MAX,
            lit_ok(lit, s1.num_vars as int),
            s1.assumptions_placed_kept(self),
            s1.notif_kept(self),
            self.prop_ok(p) ==> s1.prop_ok(p),
    {
        lemma_placed_frame(self, s1);
        self.lemma_notif_frame(s1);
        if self.prop_ok(p) {
            crate::internal::external_propagate::lemma_prop_kept(self, s1, p);
        }
        assert forall|v: int| 1 <= v <= s1.num_vars && v != abs_lit(lit) && s1.is_used(v) && !on_trail(&s1.assignment, v) implies
            #[trigger] in_decision_heap(&s1.order, v) by {
            assert(in_decision_heap(&self.order, v));
        }
        self.lemma_decision_heap_change_inv(s1);
        s1.lemma_decision_room(lit);
    }

    /// The clause `analyze` learned (`c0`, before reordering, `clause` after) with its
    /// citations is a proper LRUP step against the proof's clauses.
    pub(crate) proof fn lemma_learned_proper(&self, steps: Seq<ProofStep>, conflict: int, c0: Seq<i32>, clause: Seq<i32>, ants: Seq<i64>)
        requires
            self.cdcl_invariant(),
            consistent(db_view(&self.clauses), steps),
            self.next_clause_id as int == proof_clauses(steps).len() + 1,
            learn_justified(
                trail_view(&self.assignment),
                trail_reasons(&self.assignment),
                db_view(&self.clauses),
                conflict,
                view_clause(c0),
                ants,
            ),
            same_lits(view_clause(clause), view_clause(c0)),
            0 <= conflict < db_view(&self.clauses).len(),
            !db_view(&self.clauses)[conflict].deleted,
        ensures
            proper_lrup_step(proof_clauses(steps), view_clause(clause), ants),
            all_live(steps, ants),
    {
        self.lemma_inv_trail_ok();
        lemma_learn_justified_rup(
            steps, db_view(&self.clauses), trail_view(&self.assignment), trail_reasons(&self.assignment),
            conflict, view_clause(c0), ants,
        );
        lemma_justified_ants_live(
            trail_view(&self.assignment), trail_reasons(&self.assignment), db_view(&self.clauses),
            conflict, view_clause(c0), ants,
        );
        lemma_db_ants_live(db_view(&self.clauses), steps, ants);
        assert(same_lits(view_clause(c0), view_clause(clause)));
        lemma_proper_step_same_lits(proof_clauses(steps), view_clause(c0), view_clause(clause), ants);
    }

    /// Recording the asserting learned clause (`c0` reordered as `clause`, built against the
    /// assignment `a`) keeps the invariant, and no watch names the new clause yet.
    pub(crate) proof fn lemma_record_learned_inv(&self, s1: &Internal, a: &crate::internal::assignment::Assignment, c0: Seq<i32>, clause: Seq<i32>, bj: int)
        requires
            self.cdcl_invariant(),
            asg_wf(a),
            num_vars_view(a) == self.num_vars + 1,
            asserts_after_backjump(trail_view(a), trail_levels(a), cur_level_view(a), c0, bj),
            forall|j: int| 0 <= j < trail_view(a).len() ==> self.is_used(abs_lit(#[trigger] trail_view(a)[j])),
            same_lits(view_clause(clause), view_clause(c0)),
            *s1 == (Internal { clauses: s1.clauses, next_clause_id: s1.next_clause_id, ..*self }),
            db_wf(&s1.clauses),
            db_view(&s1.clauses) == db_view(&self.clauses).push(db_view(&s1.clauses).last()),
            db_view(&s1.clauses).last().lits == view_clause(clause),
        ensures
            s1.cdcl_invariant(),
            forall|x: int, p: int| 0 <= x < s1.watches@.len() && 0 <= p < s1.watches@[x]@.len()
                ==> (#[trigger] s1.watches@[x]@[p]).spec_clause() < db_view(&self.clauses).len(),
    {
        lemma_learned_lits(a, trail_view(a), trail_levels(a), cur_level_view(a), c0, bj, self.num_vars as int);
        let t = trail_view(a);
        let lv = trail_levels(a);
        assert forall|k: int| 0 <= k < view_clause(c0).len() implies self.is_used(abs_lit(#[trigger] view_clause(c0)[k])) by {
            if k == c0.len() - 1 {
                let j = choose|j: int| 0 <= j < t.len() && t[j] == -(c0.last() as int) && lv[j] == cur_level_view(a);
                assert(abs_lit(t[j]) == abs_lit(c0[k] as int));
            } else {
                let j = choose|j: int| 0 <= j < t.len() && #[trigger] t[j] == -(c0[k] as int) && lv[j] <= bj;
                assert(abs_lit(t[j]) == abs_lit(c0[k] as int));
            }
        }
        self.lemma_record_inv(s1, view_clause(clause), view_clause(c0));
    }

    /// At the root, the trail is a root trail (every position is a propagation, no clause is the
    /// reason twice), and its literals are in range.
    pub(crate) proof fn lemma_root_trail(&self)
        requires
            self.cdcl_invariant(),
            cur_level_view(&self.assignment) == 0,
        ensures
            root_trail_wf(trail_view(&self.assignment), trail_reasons(&self.assignment), db_view(&self.clauses)),
            forall|j: int| 0 <= j < trail_view(&self.assignment).len() ==>
                abs_lit(#[trigger] trail_view(&self.assignment)[j]) < num_vars_view(&self.assignment),
    {
        self.lemma_inv_trail_ok();
        lemma_root_wf(trail_view(&self.assignment), trail_reasons(&self.assignment), db_view(&self.clauses));
    }

    /// Trail position `i` holds `lit` (in range) and is a propagation.
    pub(crate) proof fn lemma_replay_lit(&self, t: Seq<i32>, i: int, lit: i32)
        requires
            trail_view(&self.assignment) == view_clause(t),
            root_trail_wf(trail_view(&self.assignment), trail_reasons(&self.assignment), db_view(&self.clauses)),
            forall|j: int| 0 <= j < trail_view(&self.assignment).len() ==>
                abs_lit(#[trigger] trail_view(&self.assignment)[j]) < num_vars_view(&self.assignment),
            0 <= i < t.len(),
            lit == t[i],
        ensures
            trail_view(&self.assignment)[i] == lit as int,
            abs_lit(lit as int) < num_vars_view(&self.assignment),
            reason_ok(trail_view(&self.assignment), trail_reasons(&self.assignment), db_view(&self.clauses), i),
    {
        assert(trail_view(&self.assignment)[i] == lit as int);
    }

    /// The reason clause of position `i`, as `reason_of` returns it, is the one the trail
    /// reasons name, and a clause of the DB.
    pub(crate) proof fn lemma_replay_reason(&self, i: int, reason: usize, inc: Seq<bool>)
        requires
            root_trail_wf(trail_view(&self.assignment), trail_reasons(&self.assignment), db_view(&self.clauses)),
            0 <= i < trail_view(&self.assignment).len(),
            Reason::Clause(reason) == reason_view(&self.assignment, abs_lit(trail_view(&self.assignment)[i])),
            inc.len() == db_view(&self.clauses).len(),
        ensures
            reason as int == trail_reasons(&self.assignment)[i],
            reason < inc.len(),
    {
        assert(reason_ok(trail_view(&self.assignment), trail_reasons(&self.assignment), db_view(&self.clauses), i));
    }

    /// The ants of the root refutation (the reasons of the trail positions, then the conflict
    /// clause) are live clauses of the proof.
    pub(crate) proof fn lemma_refutation_ants_live(&self, rec: &ProofRecorder<'_>, ants: Seq<i64>, conflict: int)
        requires
            self.proof_consistent(rec),
            root_trail_wf(trail_view(&self.assignment), trail_reasons(&self.assignment), db_view(&self.clauses)),
            conflict_wf(trail_view(&self.assignment), db_view(&self.clauses), conflict),
            ants.len() == trail_view(&self.assignment).len() + 1,
            forall|k: int| 0 <= k < ants.len() - 1 ==>
                #[trigger] ants[k] as int == db_view(&self.clauses)[trail_reasons(&self.assignment)[k]].id,
            ants.last() as int == db_view(&self.clauses)[conflict].id,
        ensures
            all_live(rec.steps(), ants),
    {
        let db = db_view(&self.clauses);
        let reasons = trail_reasons(&self.assignment);
        assert forall|m: int| 0 <= m < ants.len() implies exists|ci: int| 0 <= ci < db.len() && !(#[trigger] db[ci]).deleted
            && #[trigger] ants[m] == db[ci].id as i64 by {
            if m < ants.len() - 1 {
                assert(reason_ok(trail_view(&self.assignment), reasons, db, m));
                assert(ants[m] == db[reasons[m]].id as i64);
            } else {
                assert(ants[m] == db[conflict].id as i64);
            }
        }
        lemma_db_ants_live(db, rec.steps(), ants);
    }

    /// The invariant and a conflict at the current level give what conflict analysis needs.
    pub(crate) proof fn lemma_analyze_pre(&self, c: int)
        requires
            self.cdcl_invariant(),
            self.conflict_at_level(c),
        ensures
            analyze_pre(self, c),
    {
        self.lemma_inv_trail_ok();
    }

    /// After backjumping to the highest level `cl` of conflict clause `c` (or not, when that is
    /// the current level), the clause is still false, and above the root it has a literal at the
    /// current level.
    pub(crate) proof fn lemma_conflict_after_backjump(&self, a0: &crate::internal::assignment::Assignment, c: int, cl: int)
        requires
            self.cdcl_invariant(),
            asg_wf(a0),
            num_vars_view(a0) == num_vars_view(&self.assignment),
            conflict_wf(trail_view(a0), db_view(&self.clauses), c),
            forall|m: int| #[trigger] db_view(&self.clauses)[c].lits.contains(m) ==>
                level_view(a0, abs_lit(m)) <= cl,
            cl == 0 || exists|m: int| #[trigger] db_view(&self.clauses)[c].lits.contains(m)
                && level_view(a0, abs_lit(m)) == cl,
            cur_level_view(a0) <= cl ==> self.assignment == *a0,
            cl < cur_level_view(a0) ==> backjumped(a0, &self.assignment, cl),
        ensures
            conflict_wf(trail_view(&self.assignment), db_view(&self.clauses), c),
            cur_level_view(&self.assignment) != 0 ==> self.conflict_at_level(c),
    {
        let lits = db_view(&self.clauses)[c].lits;
        let t0 = trail_view(a0);
        let a1 = &self.assignment;
        let t1 = trail_view(a1);
        lemma_asg_facts(a0);
        lemma_asg_facts(a1);
        // every literal is false by a position of `a0` at its own level, at most `cl`
        assert forall|m: int| lits.contains(m) implies exists|j: int| 0 <= j < t1.len() && #[trigger] t1[j] == -m by {
            let j = choose|j: int| 0 <= j < t0.len() && t0[j] == -m;
            assert(abs_lit(t0[j]) == abs_lit(m));
            assert(trail_levels(a0)[j] == level_view(a0, abs_lit(m)));
            if cl < cur_level_view(a0) {
                assert(t1.contains(t0[j]));
            } else {
                assert(t1[j] == t0[j]);
            }
        }
        if cur_level_view(a1) != 0 {
            if cl < cur_level_view(a0) {
                assert(cl != 0);
            } else {
                // no backjump: `cl` is the current level, as every literal is at most there
                let m0 = choose|m: int| lits.contains(m);
                if cl == 0 {
                    let j = choose|j: int| 0 <= j < t0.len() && t0[j] == -m0;
                    assert(abs_lit(t0[j]) == abs_lit(m0));
                }
            }
            let m = choose|m: int| #[trigger] lits.contains(m) && level_view(a0, abs_lit(m)) == cl;
            let i = choose|i: int| 0 <= i < t1.len() && t1[i] == -m;
            assert(abs_lit(t1[i]) == abs_lit(m));
            assert(level_view(a1, abs_lit(m)) == level_view(a0, abs_lit(m)));
            assert(trail_levels(a1)[i] == level_view(a1, abs_lit(t1[i])));
            assert(lits.contains(-t1[i]));
            if cl >= cur_level_view(a0) {
                let j = choose|j: int| 0 <= j < t0.len() && t0[j] == -m;
                assert(abs_lit(t0[j]) == abs_lit(m));
                assert(trail_levels(a0)[j] == level_view(a0, abs_lit(m)));
            }
        }
    }

    /// Changing only the decision heap (keeping it well formed) keeps the invariant.
    pub(crate) proof fn lemma_decision_heap_change_inv(&self, s1: &Internal)
        requires
            self.cdcl_invariant(),
            *s1 == (Internal { order: s1.order, ..*self }),
            decision_heap_wf(&s1.order, self.num_vars + 1),
        ensures
            s1.parts_ok(),
            s1.trail_inv_with(level_start_view(&s1.assignment)),
            watches_ok(watch_lists(s1.watches@), db_view(&s1.clauses)),
    {
    }

    /// When `pick_branch` (`s1`, only the decision heap changed since `self`) finds no used,
    /// unassigned variable, every used variable is assigned, and the invariant holds.
    pub(crate) proof fn lemma_none_picked<P: ExternalPropagator>(&self, s1: &Internal, p: Option<Connected<P>>)
        requires
            self.cdcl_invariant(),
            *s1 == (Internal { order: s1.order, ..*self }),
            decision_heap_wf(&s1.order, self.num_vars + 1),
            forall|u: int| #[trigger] in_decision_heap(&self.order, u) && self.is_used(u) ==> on_trail(&self.assignment, u),
        ensures
            s1.cdcl_invariant(),
            s1.all_assigned(),
            s1.assumptions_placed_kept(self),
            s1.notif_kept(self),
            self.prop_ok(p) ==> s1.prop_ok(p),
    {
        lemma_placed_frame(self, s1);
        self.lemma_notif_frame(s1);
        if self.prop_ok(p) {
            crate::internal::external_propagate::lemma_prop_kept(self, s1, p);
        }
        let a = &self.assignment;
        let t = trail_view(a);
        lemma_asg_facts(a);
        assert forall|v: int| 1 <= v <= self.num_vars && self.is_used(v) implies on_trail(a, v) by {
            if !on_trail(a, v) {
                assert(self.unassigned_in_decision_heap_except(0));
                assert(in_decision_heap(&self.order, v));
            }
        }
        assert forall|v: int| 1 <= v <= s1.num_vars && s1.is_used(v) implies #[trigger] s1.holds(v) || s1.holds(-v) by {
            assert(on_trail(a, v));
            let j = choose|j: int| 0 <= j < t.len() && abs_lit(#[trigger] t[j]) == v;
            if t[j] > 0 {
                assert(t[j] == v);
            } else {
                assert(t[j] == -v);
            }
        }
    }

    /// With variable `|lit|` unassigned there is room for one more decision level, and `lit` is a
    /// literal of the solver's variables.
    pub(crate) proof fn lemma_decision_room(&self, lit: int)
        requires
            self.parts_ok(),
            self.trail_inv_with(level_start_view(&self.assignment)),
            1 <= abs_lit(lit) <= self.num_vars,
            !on_trail(&self.assignment, abs_lit(lit)),
        ensures
            cur_level_view(&self.assignment) < u32::MAX,
            lit_ok(lit, self.num_vars as int),
    {
        let a = &self.assignment;
        lemma_asg_facts(a);
        lemma_trail_room(a, abs_lit(lit));
        lemma_trail_inv_sound(trail_view(a), trail_reasons(a), trail_levels(a), level_start_view(a), db_view(&self.clauses));
    }

    /// Opening a level keeps the parts, the watches, the trail invariant for the levels before it,
    /// and which variables are assigned.
    pub(crate) proof fn lemma_opened_parts(&self, s1: &Internal)
        requires
            self.parts_ok(),
            self.trail_inv_with(level_start_view(&self.assignment)),
            watches_ok(watch_lists(self.watches@), db_view(&self.clauses)),
            *s1 == (Internal { assignment: s1.assignment, incremental: s1.incremental, ..*self }),
            s1.incremental.observed == self.incremental.observed,
            asg_wf(&s1.assignment),
            trail_view(&s1.assignment) == trail_view(&self.assignment),
            trail_levels(&s1.assignment) == trail_levels(&self.assignment),
            trail_reasons(&s1.assignment) == trail_reasons(&self.assignment),
            num_vars_view(&s1.assignment) == num_vars_view(&self.assignment),
            level_start_view(&s1.assignment)
                == level_start_view(&self.assignment).push(trail_view(&self.assignment).len() as int),
        ensures
            s1.parts_ok(),
            s1.trail_inv_with(level_start_view(&s1.assignment).drop_last()),
            watches_ok(watch_lists(s1.watches@), db_view(&s1.clauses)),
            forall|v: int| on_trail(&s1.assignment, v) == on_trail(&self.assignment, v),
            forall|x: int| #[trigger] self.unassigned_in_decision_heap_except(x) ==> s1.unassigned_in_decision_heap_except(x),
    {
        lemma_asg_facts(&self.assignment);
        lemma_asg_facts(&s1.assignment);
        assert(level_start_view(&s1.assignment).drop_last() =~= level_start_view(&self.assignment));
    }

    /// Recording the learned clause (literals `lits`, in range, the same as the analyzed clause
    /// `c0`) as a new clause DB entry keeps the invariant, and no watch names it yet.
    pub(crate) proof fn lemma_record_inv(&self, s1: &Internal, lits: Seq<int>, c0: Seq<int>)
        requires
            self.cdcl_invariant(),
            *s1 == (Internal { clauses: s1.clauses, next_clause_id: s1.next_clause_id, ..*self }),
            db_wf(&s1.clauses),
            db_view(&s1.clauses) == db_view(&self.clauses).push(db_view(&s1.clauses).last()),
            db_view(&s1.clauses).last().lits == lits,
            same_lits(lits, c0),
            forall|k: int| 0 <= k < c0.len() ==> lit_ok(#[trigger] c0[k], self.num_vars as int),
            forall|k: int| 0 <= k < c0.len() ==> self.is_used(abs_lit(#[trigger] c0[k])),
        ensures
            s1.cdcl_invariant(),
            forall|x: int, p: int| 0 <= x < s1.watches@.len() && 0 <= p < s1.watches@[x]@.len()
                ==> (#[trigger] s1.watches@[x]@[p]).spec_clause() < db_view(&self.clauses).len(),
    {
        let db = db_view(&self.clauses);
        let db1 = db_view(&s1.clauses);
        assert forall|c: int, m: int| db.len() <= c < db1.len() && #[trigger] db1[c].lits.contains(m)
            implies lit_ok(m, self.num_vars as int) && self.is_used(abs_lit(m)) by {
            assert(c0.contains(m));
            let k = choose|k: int| 0 <= k < c0.len() && c0[k] == m;
        }
        lemma_lits_kept_inv(self, s1);
    }

    /// After backjumping to `target` (at least the backjump level `bj`, below the current level
    /// `cur`), the learned clause at index `ci` (literals `lits`, the same as the analyzed clause
    /// `c0`) implies its asserting literal, the last of `c0`, which is now unassigned.
    pub(crate) proof fn lemma_asserting(
        &self,
        a_pre: &crate::internal::assignment::Assignment,
        cur: int,
        c0: Seq<i32>,
        bj: int,
        target: int,
        lits: Seq<int>,
        ci: int,
    )
        requires
            self.parts_ok(),
            asg_wf(a_pre),
            backjumped(a_pre, &self.assignment, target),
            cur == cur_level_view(a_pre),
            asserts_after_backjump(trail_view(a_pre), trail_levels(a_pre), cur, c0, bj),
            bj <= target < cur,
            0 <= ci < db_view(&self.clauses).len(),
            !db_view(&self.clauses)[ci].deleted,
            db_view(&self.clauses)[ci].lits == lits,
            same_lits(lits, view_clause(c0)),
        ensures
            lit_ok(c0.last() as int, self.num_vars as int),
            !on_trail(&self.assignment, abs_lit(c0.last() as int)),
            self.implied_by(c0.last() as int, ci),
    {
        let t0 = trail_view(a_pre);
        let lv0 = trail_levels(a_pre);
        let t1 = trail_view(&self.assignment);
        let a = c0.last() as int;
        let n = c0.len() as int;
        lemma_asg_facts(a_pre);
        let ja = choose|j: int| 0 <= j < t0.len() && t0[j] == -a && lv0[j] == cur;
        assert(abs_lit(t0[ja]) == abs_lit(a));
        assert(view_clause(c0)[n - 1] == a);
        assert(lits.contains(a)) by {
            assert(view_clause(c0).contains(a));
        }
        assert forall|m: int| #[trigger] lits.contains(m) && m != a implies t1.contains(-m) by {
            assert(view_clause(c0).contains(m));
            let k = choose|k: int| 0 <= k < n && view_clause(c0)[k] == m;
            assert(k != n - 1);
            assert(c0[k] as int == m);
            let j = choose|j: int| 0 <= j < t0.len() && #[trigger] t0[j] == -(c0[k] as int) && lv0[j] <= bj;
        }
    }

    /// `backjump`'s backtrack (`s1`, from `start`) keeps the notification invariant.
    pub(crate) proof fn lemma_backjump_notif(&self, s1: &Internal, nl: int, start: int)
        requires
            self.cdcl_invariant(),
            asg_wf(&s1.assignment),
            0 <= nl,
            backtracked(&self.assignment, &s1.assignment, nl, start),
            s1.incremental.notified as int == if self.incremental.notified as int <= start { self.incremental.notified as int } else { start },
            s1.incremental.notified_level == self.incremental.notified_level,
            s1.incremental.assigned_at_root_but_not_yet_notified == self.incremental.assigned_at_root_but_not_yet_notified,
            s1.incremental.observed == self.incremental.observed,
            forall|v: int| #[trigger] self.used_set().contains(v) ==> s1.used_set().contains(v),
        ensures
            s1.notif_kept(self),
    {
        let a0 = &self.assignment;
        let a1 = &s1.assignment;
        let ls0 = level_start_view(a0);
        lemma_asg_facts(a0);
        if cur_level_view(a0) > nl {
            let src = choose|src: Seq<int>| #[trigger] kept_positions(trail_view(a0), trail_view(a1), src, trail_levels(a0), nl, start);
            assert forall|p: int| 0 <= p < start implies #[trigger] trail_view(a1)[p] == trail_view(a0)[p] by {
                assert(src[p] == p);
            }
            assert(level_start_view(a1) =~= ls0.take(nl));
        }
        self.lemma_notif_backjump(s1, nl, start);
    }

    /// `cb_decide`'s answer `lit`, given in `s0` with `queued` queued, is still a valid decision
    /// once the queue is observed (`self`) without a backjump: a literal of an observed variable of
    /// the solver that is not assigned.
    pub(crate) proof fn lemma_decision_answer(&self, lit: i32)
        requires
            self.cdcl_invariant(),
            lit != 0,
            lit != i32::MIN,
            self.observed_set().contains(crate::specs::satisfiability::abs_i32(lit)),
        ensures
            self.observed_set().contains(abs_lit(lit as int)),
            1 <= abs_lit(lit as int) <= self.num_vars,
            abs_lit(lit as int) < crate::internal::assignment::num_vars_view(&self.assignment),
    {
        lemma_asg_facts(&self.assignment);
        let v = crate::specs::satisfiability::abs_i32(lit);
        self.lemma_observed_in_range(v);
        assert(abs_lit(lit as int) == v);
    }

    /// A model check's model, the observed literals on the trail (`m`), when every used variable
    /// is assigned: each entry of `m` is a literal that holds, and every observed variable is the
    /// variable of one.
    pub(crate) proof fn lemma_model_covers(&self, m: Seq<i32>)
        requires
            self.cdcl_invariant(),
            self.all_assigned(),
            self.observed_used(),
            forall|l: i32| #[trigger] m.contains(l) <==> self.observed_true(l),
        ensures
            forall|k: int| 0 <= k < m.len() ==> #[trigger] m[k] != 0 && m[k] != i32::MIN && self.holds(m[k] as int),
            forall|v: int| #[trigger] self.observed_set().contains(v)
                ==> exists|k: int| 0 <= k < m.len() && var_of(m[k] as int) == v,
    {
        lemma_asg_facts(&self.assignment);
        assert forall|k: int| 0 <= k < m.len() implies #[trigger] m[k] != 0 && m[k] != i32::MIN && self.holds(m[k] as int) by {
            assert(m.contains(m[k]));
            let p = choose|p: int| 0 <= p < trail_view(&self.assignment).len() && trail_view(&self.assignment)[p] == m[k] as int;
        }
        assert forall|v: int| #[trigger] self.observed_set().contains(v)
            implies exists|k: int| 0 <= k < m.len() && var_of(m[k] as int) == v by {
            assert(self.used_set().contains(v));
            self.lemma_observed_in_range(v);
            lemma_asg_facts(&self.assignment);
            assert(self.num_vars < 0x8000_0000);
            assert(self.holds(v) || self.holds(-v));
            let l: i32 = if self.holds(v) { v as i32 } else { (-v) as i32 };
            assert(abs_lit(l as int) == v);
            assert(self.observed_true(l));
            assert(m.contains(l));
            let k = choose|k: int| 0 <= k < m.len() && m[k] == l;
            assert(var_of(m[k] as int) == v);
        }
    }

    /// Entering `SOLUTION_ANALYSIS` (`self`, from `s0`) with every variable assigned at a fixpoint
    /// and every assumption placed: the trail is a model of the clauses and of the assumptions `a`.
    pub(crate) proof fn lemma_model_found(&self, s0: &Internal, a: Seq<i32>)
        requires
            s0.all_assigned(),
            *self == (Internal { search_state: self.search_state, ..*s0 }),
            self.cdcl_invariant(),
            self.watches_complete(),
            self.propagated_to_trail_end(),
            self.assumptions_placed(a),
            self.incremental.next_assumption == a.len(),
        ensures
            self.all_assigned(),
            self.model_ok(),
            self.all_hold(a),
    {
        assert forall|v: int| 1 <= v <= self.num_vars && self.is_used(v) implies
            #[trigger] self.holds(v) || self.holds(-v) by {
            assert(s0.holds(v) || s0.holds(-v));
        }
        self.lemma_fixpoint_model();
        self.lemma_placed_all_hold(a);
    }

    /// A model check that observed no variable and left the level as it was (`s1`, from `self`)
    /// keeps the model: the trail is still a model, assigning every used variable.
    pub(crate) proof fn lemma_model_accepted(&self, s1: &Internal)
        requires
            self.cdcl_invariant(),
            self.model_ok(),
            self.all_assigned(),
            s1.preserved_from(self),
            cur_level_view(&s1.assignment) == cur_level_view(&self.assignment),
            s1.used_set() == self.used_set(),
        ensures
            s1.model_ok(),
            s1.all_assigned(),
    {
        self.lemma_model_kept(s1);
        self.lemma_holds_kept(s1);
        assert forall|v: int| 1 <= v <= s1.num_vars && s1.is_used(v) implies
            #[trigger] s1.holds(v) || s1.holds(-v) by {
            assert(s1.used_set().contains(v));
            assert(self.is_used(v));
            assert(self.holds(v) || self.holds(-v));
        }
    }

    /// Propagating (`s1`, from `self`), or not (`s1` is `self`), keeps the proof consistent, the
    /// placed assumptions and the notifications.
    pub(crate) proof fn lemma_propagated_kept(&self, s1: &Internal, steps: Seq<ProofStep>)
        requires
            self.cdcl_invariant(),
            s1.cdcl_invariant(),
            s1.propagated_from(self) || *s1 == *self,
            consistent(db_view(&self.clauses), steps),
        ensures
            consistent(db_view(&s1.clauses), steps),
            s1.assumptions_placed_kept(self),
            s1.notif_kept(self),
    {
        if *s1 == *self {
            lemma_placed_frame(self, s1);
        } else {
            lemma_reordered_consistent(db_view(&self.clauses), db_view(&s1.clauses), steps);
            lemma_asg_facts(&self.assignment);
            lemma_asg_facts(&s1.assignment);
            lemma_placed_after_push(self, s1);
        }
        self.lemma_notif_frame(s1);
    }

    /// Backjumping to the conflict's level `cl` when it is below the current one (`s1`, from
    /// `self`) leaves conflict `c` false at the current level, and keeps the placed assumptions and
    /// the notifications since `s0`.
    pub(crate) proof fn lemma_conflict_level_reached(&self, s1: &Internal, s0: &Internal, c: int, cl: int)
        requires
            self.cdcl_invariant(),
            conflict_wf(trail_view(&self.assignment), db_view(&self.clauses), c),
            forall|m: int| #[trigger] db_view(&self.clauses)[c].lits.contains(m) ==>
                level_view(&self.assignment, abs_lit(m)) <= cl,
            cl == 0 || exists|m: int| #[trigger] db_view(&self.clauses)[c].lits.contains(m)
                && level_view(&self.assignment, abs_lit(m)) == cl,
            self.assumptions_placed_kept(s0),
            self.notif_kept(s0),
            cur_level_view(&self.assignment) <= cl ==> *s1 == *self,
            cl < cur_level_view(&self.assignment) ==> {
                &&& s1.backjumped_from(self, cl)
                &&& s1.assumptions_placed_kept(self)
                &&& s1.notif_kept(self)
            },
        ensures
            s1.cdcl_invariant(),
            conflict_wf(trail_view(&s1.assignment), db_view(&s1.clauses), c),
            cur_level_view(&s1.assignment) != 0 ==> s1.conflict_at_level(c),
            s1.assumptions_placed_kept(s0),
            s1.notif_kept(s0),
    {
        lemma_asg_facts(&self.assignment);
        if !(cl < cur_level_view(&self.assignment)) {
            crate::internal::external_propagate::lemma_notif_refl(self);
            lemma_placed_frame(self, s1);
        }
        s1.lemma_conflict_after_backjump(&self.assignment, c, cl);
        crate::internal::external_propagate::lemma_notif_trans(s0, self, s1);
        lemma_placed_trans(s0, self, s1);
    }

    /// After a conflict was handled (`self`, from `s_b`), propagating (`s1`) keeps the proof
    /// consistent, the placed assumptions and the notifications since `s0`.
    pub(crate) proof fn lemma_conflict_handled(&self, s1: &Internal, s_b: &Internal, s0: &Internal, steps: Seq<ProofStep>)
        requires
            s_b.assumptions_placed_kept(s0),
            s_b.notif_kept(s0),
            self.assumptions_placed_kept(s_b),
            self.notif_kept(s_b),
            self.cdcl_invariant(),
            s1.cdcl_invariant(),
            s1.propagated_from(self),
            consistent(db_view(&self.clauses), steps),
        ensures
            consistent(db_view(&s1.clauses), steps),
            s1.assumptions_placed_kept(s0),
            s1.notif_kept(s0),
    {
        self.lemma_propagated_kept(s1, steps);
        lemma_placed_trans(s0, s_b, self);
        lemma_placed_trans(s0, self, s1);
        crate::internal::external_propagate::lemma_notif_trans(s0, s_b, self);
        crate::internal::external_propagate::lemma_notif_trans(s0, self, s1);
    }

    /// Backtracking the trail to level `nl` (`s1`, from `self`), then lowering the propagation
    /// cursor, the notification cursor and the next assumption to what is left (`s2`), is a
    /// backjump that keeps the watches, the placed assumptions and the notifications.
    pub(crate) proof fn lemma_backjumped(&self, s1: &Internal, s2: &Internal, nl: int, start: int)
        requires
            self.cdcl_invariant(),
            0 <= nl,
            s1.assignment.backtrack_post(&self.assignment, &s1.order, nl, start),
            forall|u: int| #[trigger] in_decision_heap(&self.order, u) ==> in_decision_heap(&s1.order, u),
            forall|j: int| 0 <= j < trail_view(&self.assignment).len() && #[trigger] trail_levels(&self.assignment)[j] > nl ==>
                in_decision_heap(&s1.order, abs_lit(trail_view(&self.assignment)[j])),
            *s1 == (Internal { assignment: s1.assignment, order: s1.order, ..*self }),
            *s2 == (Internal {
                propagated: if self.propagated <= start { self.propagated } else { start as usize },
                incremental: IncrementalState {
                    notified: if self.incremental.notified <= start { self.incremental.notified } else { start as usize },
                    next_assumption: if self.incremental.next_assumption as int <= cur_level_view(&s1.assignment) {
                        self.incremental.next_assumption
                    } else {
                        cur_level_view(&s1.assignment) as usize
                    },
                    ..self.incremental
                },
                ..*s1
            }),
        ensures
            s2.backjumped_from(self, nl),
            self.watches_complete() ==> s2.watches_complete(),
            s2.assumptions_placed_kept(self),
            s2.notif_kept(self),
    {
        lemma_asg_facts(&self.assignment);
        lemma_asg_facts(&s2.assignment);
        lemma_backjump_inv(&self.assignment, &s2.assignment, nl, start, db_view(&s2.clauses));
        lemma_backjump_decision_heap(self, s2, nl);
        if self.watches_complete() {
            lemma_backjump_complete(self, s2, nl, start);
        }
        self.lemma_backjump_trail_kept(s2, nl);
        lemma_placed_backjump(self, s2);
        self.lemma_backjump_kept(s2, nl);
        self.lemma_backjump_notif(s2, nl, start);
    }

    /// Backjumping to the root (`s1`, from `self`) leaves no level open and preserves the state, the
    /// root conflict and the propagator's view; the proof `rec` has grown from itself.
    pub(crate) proof fn lemma_restarted_at_root<P: ExternalPropagator>(&self, s1: &Internal, rec: &ProofRecorder<'_>, p: Option<Connected<P>>)
        requires
            self.cdcl_invariant(),
            self.root_conflict matches Some(c) ==> self.root_refuted(c as int),
            self.prop_ok(p),
            s1.backjumped_from(self, 0),
            s1.num_vars == self.num_vars,
            self.watches_complete() ==> s1.watches_complete(),
            s1.assumptions_placed_kept(self),
            s1.notif_kept(self),
        ensures
            s1.preserved_from(self),
            s1.root_conflict matches Some(c) ==> s1.root_refuted(c as int),
            s1.prop_ok(p),
            cur_level_view(&s1.assignment) == 0,
            level_start_view(&s1.assignment).len() == 0,
            inputs_grown_from(rec, rec),
    {
        lemma_inputs_grown_refl(rec);
        lemma_asg_facts(&self.assignment);
        lemma_asg_facts(&s1.assignment);
        self.lemma_backjump_kept(s1, 0);
        self.lemma_root_conflict_kept(s1);
        crate::internal::external_propagate::lemma_prop_kept(self, s1, p);
    }

    /// Clearing the assumptions and the failed core after the search (`s1`, from `self`) keeps a
    /// model of the search's assumptions `a`, which are the solve's assumptions `a0`.
    pub(crate) proof fn lemma_search_end_frame(&self, s1: &Internal, a: Seq<i32>, a0: Seq<i32>)
        requires
            s1.clauses == self.clauses,
            s1.assignment == self.assignment,
            s1.used == self.used,
            s1.num_vars == self.num_vars,
            a == a0,
        ensures
            self.model_ok() ==> s1.model_ok(),
            self.all_assigned() ==> s1.all_assigned(),
            self.all_hold(a) ==> s1.all_hold(a0),
    {
        self.lemma_model_frame(s1);
        assert forall|v: int| 1 <= v <= s1.num_vars && s1.is_used(v) && self.all_assigned() implies
            #[trigger] s1.holds(v) || s1.holds(-v) by {
            assert(self.holds(v) || self.holds(-v));
        }
    }

    /// Moving past assumption `a[i]` (`s1`, from `self`, where `i` is `self`'s `next_assumption`)
    /// keeps the notifications and the propagator's view; `a[i]` is an assumption of the solver's
    /// variables.
    pub(crate) proof fn lemma_next_assumption<P: ExternalPropagator>(&self, s1: &Internal, a: Seq<i32>, n0: int, p: Option<Connected<P>>)
        requires
            self.prop_ok(p),
            (self.incremental.next_assumption as int) < a.len(),
            *s1 == (Internal {
                incremental: IncrementalState { next_assumption: (self.incremental.next_assumption + 1) as usize, ..self.incremental },
                ..*self
            }),
            assumptions_ok(a, n0),
            n0 <= self.num_vars,
        ensures
            s1.notif_kept(self),
            s1.prop_ok(p),
            a.contains(a[self.incremental.next_assumption as int]),
            assumptions_ok(a, s1.num_vars as int),
    {
        self.lemma_frame_prop_kept(s1, p);
        lemma_assumptions_ok_mono(a, n0, self.num_vars as int);
    }

    /// An unassigned literal `lit` whose variable is used leaves room for one more decision level.
    pub(crate) proof fn lemma_unset_used(&self, lit: int)
        requires
            self.cdcl_invariant(),
            lit != 0,
            1 <= abs_lit(lit) <= self.num_vars,
            !trail_view(&self.assignment).contains(lit),
            !trail_view(&self.assignment).contains(-lit),
            self.used_set().contains(abs_lit(lit)),
        ensures
            !on_trail(&self.assignment, abs_lit(lit)),
            cur_level_view(&self.assignment) < u32::MAX,
            lit_ok(lit, self.num_vars as int),
            self.is_used(abs_lit(lit)),
    {
        lemma_unset(&self.assignment, lit);
        self.lemma_decision_room(lit);
    }

    /// Deciding assumption `lit` (`a[i]`, where `i` is `self`'s `next_assumption`) on a new level
    /// (`s2`, from `s1`, opened from `s0`, which moved past `lit` and marked it used) keeps the
    /// watches, the placed assumptions, the notifications and the propagator's view.
    pub(crate) proof fn lemma_assumption_decided<P: ExternalPropagator>(
        &self,
        s0: &Internal,
        s1: &Internal,
        s2: &Internal,
        a: Seq<i32>,
        p: Option<Connected<P>>,
    )
        requires
            self.cdcl_invariant(),
            (self.incremental.next_assumption as int) < a.len(),
            s0.cdcl_invariant(),
            s0.assignment == self.assignment,
            s0.incremental.next_assumption == self.incremental.next_assumption + 1,
            s1.new_trail_level_post(s0),
            s1.prop_ok(p),
            s2.assigned_from(s1, a[self.incremental.next_assumption as int] as int),
            trail_levels(&s2.assignment).last() == cur_level_view(&s1.assignment),
        ensures
            s0.watches_complete() && s0.propagated_to_trail_end() ==> s2.watches_complete(),
            self.assumptions_placed(a) ==> s2.assumptions_placed(a),
            s2.notif_kept(s1),
            s2.prop_ok(p),
    {
        let lit = a[self.incremental.next_assumption as int] as int;
        if s0.watches_complete() && s0.propagated_to_trail_end() {
            s0.lemma_decided_complete(s1, s2, lit);
        }
        lemma_asg_facts(&s1.assignment);
        lemma_asg_facts(&self.assignment);
        lemma_asg_facts(&s2.assignment);
        if self.assumptions_placed(a) {
            lemma_placed_decided(self, s2, a);
        }
        s1.lemma_frame_prop_kept(s2, p);
    }

    /// Recording the learned clause `clause` (`s1`, from `self`, the backjump from `s0` to `bj`)
    /// keeps the invariant: the clause asserts its last literal of `c0` on trail `a` of `s0`.
    pub(crate) proof fn lemma_learned_recorded(
        &self,
        s1: &Internal,
        s0: &Internal,
        a: &crate::internal::assignment::Assignment,
        c0: Seq<i32>,
        clause: Seq<i32>,
        bj: int,
    )
        requires
            s0.cdcl_invariant(),
            self.cdcl_invariant(),
            self.used == s0.used,
            trail_view(a) == trail_view(&s0.assignment),
            asg_wf(a),
            num_vars_view(a) == self.num_vars + 1,
            asserts_after_backjump(trail_view(a), trail_levels(a), cur_level_view(a), c0, bj),
            same_lits(view_clause(clause), view_clause(c0)),
            *s1 == (Internal { clauses: s1.clauses, next_clause_id: s1.next_clause_id, ..*self }),
            db_wf(&s1.clauses),
            db_view(&s1.clauses) == db_view(&self.clauses).push(db_view(&s1.clauses).last()),
            db_view(&s1.clauses).last().lits == view_clause(clause),
        ensures
            s1.cdcl_invariant(),
            forall|x: int, p: int| 0 <= x < s1.watches@.len() && 0 <= p < s1.watches@[x]@.len()
                ==> (#[trigger] s1.watches@[x]@[p]).spec_clause() < db_view(&self.clauses).len(),
    {
        assert forall|j: int| 0 <= j < trail_view(a).len() implies
            self.is_used(abs_lit(#[trigger] trail_view(a)[j])) by {
            assert(s0.is_used(abs_lit(trail_view(&s0.assignment)[j])));
        }
        self.lemma_record_learned_inv(s1, a, c0, clause, bj);
    }

    /// Learning a clause keeps the placed assumptions and the notifications: the steps from `self`
    /// to `s1` (ordering the clause), from `s2` to `s3` (recording and watching it) and from `s4`
    /// to `s5` (reducing) leave the trail alone, `s2` is a backjump from `s1`, and `s4` assigns
    /// the asserting literal in `s3`.
    pub(crate) proof fn lemma_learned_kept(&self, s1: &Internal, s2: &Internal, s3: &Internal, s4: &Internal, s5: &Internal)
        requires
            trail_view(&s1.assignment) == trail_view(&self.assignment),
            trail_levels(&s1.assignment) == trail_levels(&self.assignment),
            cur_level_view(&s1.assignment) == cur_level_view(&self.assignment),
            s1.incremental.next_assumption == self.incremental.next_assumption,
            s2.assumptions_placed_kept(s1),
            trail_view(&s3.assignment) == trail_view(&s2.assignment),
            trail_levels(&s3.assignment) == trail_levels(&s2.assignment),
            cur_level_view(&s3.assignment) == cur_level_view(&s2.assignment),
            s3.incremental.next_assumption == s2.incremental.next_assumption,
            s4.assumptions_placed_kept(s3),
            trail_view(&s5.assignment) == trail_view(&s4.assignment),
            trail_levels(&s5.assignment) == trail_levels(&s4.assignment),
            cur_level_view(&s5.assignment) == cur_level_view(&s4.assignment),
            s5.incremental.next_assumption == s4.incremental.next_assumption,
            s2.notif_kept(self),
            s5.notif_frame(s2),
        ensures
            s5.assumptions_placed_kept(self),
            s5.notif_kept(self),
    {
        lemma_placed_frame(self, s1);
        lemma_placed_frame(s2, s3);
        lemma_placed_frame(s4, s5);
        lemma_placed_trans(self, s1, s2);
        lemma_placed_trans(self, s2, s3);
        lemma_placed_trans(self, s3, s4);
        lemma_placed_trans(self, s4, s5);
        s2.lemma_frame_trans(self, s5);
    }

    /// A change that keeps the trail, the levels and the next assumption, and only extends the trail
    /// at the current level for the notifications (`s2`, from `self`), keeps the placed
    /// assumptions and the notifications since `s0`.
    pub(crate) proof fn lemma_trail_frame_kept(&self, s0: &Internal, s2: &Internal)
        requires
            self.assumptions_placed_kept(s0),
            self.notif_kept(s0),
            trail_view(&s2.assignment) == trail_view(&self.assignment),
            trail_levels(&s2.assignment) == trail_levels(&self.assignment),
            cur_level_view(&s2.assignment) == cur_level_view(&self.assignment),
            s2.incremental.next_assumption == self.incremental.next_assumption,
            s2.notif_frame(self),
        ensures
            s2.assumptions_placed_kept(s0),
            s2.notif_kept(s0),
    {
        lemma_placed_frame(self, s2);
        lemma_placed_trans(s0, self, s2);
        self.lemma_frame_trans(s0, s2);
    }

    /// Deciding `lit` on a new level (`s2`, from `s1`, opened from `self`) keeps the watches, the
    /// assumptions once all are placed, the notifications and the propagator's view.
    pub(crate) proof fn lemma_decision_placed<P: ExternalPropagator>(&self, s1: &Internal, s2: &Internal, lit: int, p: Option<Connected<P>>)
        requires
            self.cdcl_invariant_without_heap(),
            s1.new_trail_level_post(self),
            s1.prop_ok(p),
            s2.assigned_from(s1, lit),
        ensures
            self.watches_complete() && self.propagated_to_trail_end() ==> s2.watches_complete(),
            forall|a: Seq<i32>| #[trigger] self.assumptions_placed(a) && self.incremental.next_assumption == a.len()
                ==> s2.assumptions_placed(a),
            s2.notif_kept(s1),
            s2.prop_ok(p),
    {
        if self.watches_complete() && self.propagated_to_trail_end() {
            self.lemma_decided_complete(s1, s2, lit);
        }
        lemma_placed_all(self, s2);
        s1.lemma_frame_prop_kept(s2, p);
    }

    /// Marking the decision `lit`'s variable used (`s1`, from `self`) preserves the state since
    /// `s0` and the notifications.
    pub(crate) proof fn lemma_decision_used(&self, s0: &Internal, s1: &Internal, lit: int)
        requires
            self.preserved_from(s0),
            self.cdcl_invariant(),
            s1.cdcl_invariant(),
            *s1 == (Internal { used: s1.used, order: s1.order, ..*self }),
            s1.used_set() == self.used_set().insert(abs_lit(lit)),
            forall|v: int| #[trigger] self.is_used(v) ==> s1.is_used(v),
        ensures
            s1.preserved_from(s0),
            forall|n: Seq<ipasir_spec::notifications::Notification>| #[trigger] self.notif_inv(n) ==> s1.notif_inv(n),
            s1.used_set().contains(abs_lit(lit)),
    {
        lemma_preserved_trans(s0, self, s1);
        assert forall|n: Seq<ipasir_spec::notifications::Notification>| #[trigger] self.notif_inv(n) implies s1.notif_inv(n) by {}
    }
}

} // verus!
