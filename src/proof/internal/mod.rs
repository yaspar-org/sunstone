// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Lemmas for the solver logic in `src/internal/`, one file per solver file. This file holds the
//! lemmas for `src/internal/mod.rs`.

pub(crate) mod add_clause;
pub(crate) mod analyze;
pub(crate) mod assume;
pub(crate) mod decide;
pub(crate) mod external_propagate;
pub(crate) mod propagate;
pub(crate) mod reduce;
pub(crate) mod search;

use vstd::prelude::*;

verus! {

#[allow(unused_imports)]
use crate::internal::*;
#[allow(unused_imports)]
use crate::proof_log::Proof;
#[allow(unused_imports)]
use crate::stats::Stats;
#[allow(unused_imports)]
use crate::tracer::ProofRecorder;
#[allow(unused_imports)]
use crate::internal::assignment::Assignment;
#[allow(unused_imports)]
use crate::internal::clausedb::ClauseDb;
#[allow(unused_imports)]
use crate::internal::heap::VarOrder;
#[allow(unused_imports)]
use crate::internal::incremental::IncrementalState;
#[allow(unused_imports)]
use crate::internal::search::Schedule;
#[allow(unused_imports)]
use crate::proof::consistency::*;
#[allow(unused_imports)]
use crate::proof::equisat::*;
#[allow(unused_imports)]
use crate::specs::proof_semantics::*;
#[allow(unused_imports)]
use crate::specs::satisfiability::*;
#[allow(unused_imports)]
use crate::proof_log::ProofStep;
#[allow(unused_imports)]
use crate::internal::clausedb::*;
#[allow(unused_imports)]
use crate::internal::assignment::*;
#[allow(unused_imports)]
use crate::proof::closure::*;
#[allow(unused_imports)]
use crate::proof::refutation::*;
#[allow(unused_imports)]
use crate::proof::trail::*;
#[allow(unused_imports)]
use crate::internal::heap::*;
#[allow(unused_imports)]
use crate::internal::watch::*;

/// Growing to `n1 - 1` variables (new values unassigned, new arrays entries fresh, new watch lists
/// empty) keeps the invariant and the trail.
pub(crate) proof fn lemma_init_variables(s0: &Internal, s1: &Internal)
    requires
        s0.cdcl_invariant(),
        s1.num_vars > s0.num_vars,
        s1.num_vars < 0x8000_0000,
        s1.clauses == s0.clauses,
        s1.learned == s0.learned,
        s1.seen_gen == s0.seen_gen,
        asg_wf(&s1.assignment),
        num_vars_view(&s1.assignment) == s1.num_vars + 1,
        trail_view(&s1.assignment) == trail_view(&s0.assignment),
        level_start_view(&s1.assignment) == level_start_view(&s0.assignment),
        forall|v: int| 0 <= v < num_vars_view(&s0.assignment) ==>
            level_view(&s1.assignment, v) == level_view(&s0.assignment, v)
            && reason_view(&s1.assignment, v) == reason_view(&s0.assignment, v),
        s1.watches@.len() == 2 * (s1.num_vars + 1),
        s1.watches@.subrange(0, s0.watches@.len() as int) == s0.watches@,
        forall|x: int| s0.watches@.len() <= x < s1.watches@.len() ==> #[trigger] s1.watches@[x]@.len() == 0,
        s1.activity@.len() == s1.num_vars + 1,
        s1.phase@.len() == s1.num_vars + 1,
        s1.seen_stamp@.len() == s1.num_vars + 1,
        s1.seen_stamp@.subrange(0, s0.seen_stamp@.len() as int) == s0.seen_stamp@,
        forall|v: int| s0.seen_stamp@.len() <= v < s1.seen_stamp@.len() ==>
            cloned::<u32>(0u32, #[trigger] s1.seen_stamp@[v]),
        s1.used@.len() == s1.num_vars + 1,
        s1.used@.subrange(0, s0.used@.len() as int) == s0.used@,
        forall|v: int| s0.used@.len() <= v < s1.used@.len() ==> cloned::<bool>(false, #[trigger] s1.used@[v]),
        decision_heap_wf(&s1.order, s1.num_vars + 1),
        s1.unassigned_in_decision_heap(),
        s1.incremental.observed@.len() == s1.num_vars + 1,
    ensures
        s1.cdcl_invariant(),
        s1.same_trail(s0),
        s1.used_set() == s0.used_set(),
{
    lemma_used_grown(s0, s1);
    let a0 = &s0.assignment;
    let a1 = &s1.assignment;
    lemma_asg_facts(a0);
    let t = trail_view(a0);
    assert(trail_levels(a1) =~= trail_levels(a0));
    assert(trail_reasons(a1) =~= trail_reasons(a0));
    assert forall|v: int| 0 <= v < s1.num_vars + 1 implies s1.seen_stamp@[v] <= s1.seen_gen by {
        if v < s0.seen_stamp@.len() {
            assert(s1.seen_stamp@[v] == s1.seen_stamp@.subrange(0, s0.seen_stamp@.len() as int)[v]);
        }
    }
    let ws0 = watch_lists(s0.watches@);
    let ws1 = watch_lists(s1.watches@);
    let db = db_view(&s1.clauses);
    assert forall|x: int| 0 <= x < ws1.len() implies
        (x < ws0.len() ==> #[trigger] ws1[x] == ws0[x]) && (x >= ws0.len() ==> ws1[x].len() == 0) by {
        if x < ws0.len() {
            assert(s1.watches@[x] == s1.watches@.subrange(0, s0.watches@.len() as int)[x]);
        }
    }
    assert forall|x: int, c: int| 2 <= x < ws1.len() && 0 <= c < db.len() implies
        #[trigger] nb_count(ws1[x], c) <= occ2(#[trigger] db[c].lits, lit_of_index(x)) by {
        if x < ws0.len() {
            assert(ws1[x] == ws0[x]);
        } else {
            assert(ws1[x] =~= Seq::<Watch>::empty());
        }
    }
    assert forall|x: int, p: int| 0 <= x < ws1.len() && 0 <= p < ws1[x].len() implies {
        &&& (#[trigger] ws1[x][p]).spec_clause() < db.len()
        &&& db[ws1[x][p].spec_clause() as int].lits.contains(ws1[x][p].spec_blocking_lit() as int)
    } by {
        assert(x < ws0.len());
        assert(ws1[x] == ws0[x]);
    }
    assert forall|x: int, p: int| 2 <= x < ws1.len() && 0 <= p < ws1[x].len()
        && (#[trigger] ws1[x][p]).spec_binary() implies
        binary_ok(db[ws1[x][p].spec_clause() as int].lits, lit_of_index(x), ws1[x][p].spec_blocking_lit() as int) by {
        assert(x < ws0.len());
        assert(ws1[x] == ws0[x]);
    }
}

/// Assigning `lit` (`s1`, the decision heap and variables unchanged) when every other unassigned
/// variable is in the heap leaves every unassigned variable in the heap.
pub(crate) proof fn lemma_decision_heap_after_assign(s0: &Internal, s1: &Internal, lit: int)
    requires
        asg_wf(&s0.assignment),
        asg_wf(&s1.assignment),
        trail_view(&s1.assignment) == trail_view(&s0.assignment).push(lit),
        s1.order == s0.order,
        s1.num_vars == s0.num_vars,
        s1.used == s0.used,
    ensures
        s0.unassigned_in_decision_heap_except(abs_lit(lit)) ==> s1.unassigned_in_decision_heap(),
{
    let t0 = trail_view(&s0.assignment);
    let t1 = trail_view(&s1.assignment);
    lemma_asg_facts(&s0.assignment);
    lemma_asg_facts(&s1.assignment);
    if s0.unassigned_in_decision_heap_except(abs_lit(lit)) {
        assert forall|v: int| 1 <= v <= s1.num_vars && v != 0 && s1.is_used(v) && !on_trail(&s1.assignment, v) implies
            #[trigger] in_decision_heap(&s1.order, v) by {
            if v == abs_lit(lit) {
                assert(abs_lit(t1[t0.len() as int]) == v);
            } else if on_trail(&s0.assignment, v) {
                let j = choose|j: int| 0 <= j < t0.len() && abs_lit(#[trigger] t0[j]) == v;
                assert(t1[j] == t0[j]);
            }
        }
    }
}

/// Appending to the trail (`s1`: earlier positions kept, each at its level or moved to level 0; the
/// level starts and `next_assumption` unchanged) keeps the placed assumptions.
pub(crate) proof fn lemma_placed_after_push(s0: &Internal, s1: &Internal)
    requires
        trail_view(&s0.assignment).len() <= trail_view(&s1.assignment).len(),
        forall|k: int| 0 <= k < trail_view(&s0.assignment).len() ==>
            #[trigger] trail_view(&s1.assignment)[k] == trail_view(&s0.assignment)[k]
            && (trail_levels(&s1.assignment)[k] == trail_levels(&s0.assignment)[k]
                || trail_levels(&s1.assignment)[k] == 0),
        asg_wf(&s0.assignment),
        asg_wf(&s1.assignment),
        level_start_view(&s1.assignment) == level_start_view(&s0.assignment),
        s1.incremental.next_assumption == s0.incremental.next_assumption,
    ensures
        s1.assumptions_placed_kept(s0),
{
    lemma_asg_facts(&s0.assignment);
    lemma_asg_facts(&s1.assignment);
    let t0 = trail_view(&s0.assignment);
    let t1 = trail_view(&s1.assignment);
    let lv0 = trail_levels(&s0.assignment);
    let lv1 = trail_levels(&s1.assignment);
    assert forall|l: int, i: int| 0 <= i && #[trigger] assumption_placed_at(t0, lv0, l, i) implies assumption_placed_at(t1, lv1, l, i) by {
        let k = choose|k: int| 0 <= k < t0.len() && #[trigger] t0[k] == l && lv0[k] <= i + 1;
        assert(t1[k] == t0[k] && lv1[k] <= i + 1);
    }
    assert(cur_level_view(&s1.assignment) == cur_level_view(&s0.assignment));
    assert forall|a: Seq<i32>| #[trigger] s0.assumptions_placed(a) implies s1.assumptions_placed(a) by {
        assert forall|i: int| 0 <= i < s1.incremental.next_assumption as int implies
            #[trigger] assumption_placed_at(t1, lv1, a[i] as int, i) by {
            assert(assumption_placed_at(t0, lv0, a[i] as int, i));
        }
    }
}

/// A step that changes neither the assignment nor the incremental state keeps the placed
/// assumptions.
pub(crate) proof fn lemma_placed_frame(s0: &Internal, s1: &Internal)
    requires
        trail_view(&s1.assignment) == trail_view(&s0.assignment),
        trail_levels(&s1.assignment) == trail_levels(&s0.assignment),
        cur_level_view(&s1.assignment) == cur_level_view(&s0.assignment),
        s1.incremental.next_assumption == s0.incremental.next_assumption,
    ensures
        s1.assumptions_placed_kept(s0),
{
}

/// Keeping the placed assumptions composes.
pub(crate) proof fn lemma_placed_trans(s0: &Internal, s1: &Internal, s2: &Internal)
    requires
        s1.assumptions_placed_kept(s0),
        s2.assumptions_placed_kept(s1),
    ensures
        s2.assumptions_placed_kept(s0),
{
    assert forall|a: Seq<i32>| #[trigger] s0.assumptions_placed(a) implies s2.assumptions_placed(a) by {
        assert(s1.assumptions_placed(a));
    }
}

/// The variables of `lits` are those of its clause view.
pub(crate) proof fn lemma_lit_vars_view(lits: Seq<i32>)
    ensures
        lit_vars(lits) == clause_vars(view_clause(lits)),
{
    let c = view_clause(lits);
    assert forall|v: int| lit_vars(lits).contains(v) == clause_vars(c).contains(v) by {
        if lit_vars(lits).contains(v) {
            let k = choose|k: int| 0 <= k < lits.len() && abs_lit(lits[k] as int) == v;
            assert(c[k] == lits[k] as int);
        }
        if clause_vars(c).contains(v) {
            let k = choose|k: int| 0 <= k < c.len() && var_of(c[k]) == v;
            assert(c[k] == lits[k] as int);
        }
    }
    assert(lit_vars(lits) =~= clause_vars(c));
}

/// One more clause adds its variables.
pub(crate) proof fn lemma_formula_vars_push(f: Seq<Vec<i32>>, i: int)
    requires
        0 <= i < f.len(),
    ensures
        formula_vars(view(f.subrange(0, i + 1)))
            == formula_vars(view(f.subrange(0, i))).union(clause_vars(view_clause(f[i]@))),
{
    let a = view(f.subrange(0, i));
    let b = view(f.subrange(0, i + 1));
    let c = view_clause(f[i]@);
    assert forall|v: int| formula_vars(b).contains(v) == formula_vars(a).union(clause_vars(c)).contains(v) by {
        if formula_vars(b).contains(v) {
            let (j, k) = choose|j: int, k: int| 0 <= j < b.len() && 0 <= k < b[j].len() && var_of(b[j][k]) == v;
            if j < i {
                assert(b[j] == a[j]);
            } else {
                assert(b[j] == c);
            }
        }
        if formula_vars(a).contains(v) {
            let (j, k) = choose|j: int, k: int| 0 <= j < a.len() && 0 <= k < a[j].len() && var_of(a[j][k]) == v;
            assert(b[j] == a[j]);
        }
        if clause_vars(c).contains(v) {
            let k = choose|k: int| 0 <= k < c.len() && var_of(c[k]) == v;
            assert(b[i] == c);
        }
    }
    assert(formula_vars(b) =~= formula_vars(a).union(clause_vars(c)));
}

/// One more literal adds its variable.
pub(crate) proof fn lemma_lit_vars_push(lits: Seq<i32>, i: int)
    requires
        0 <= i < lits.len(),
    ensures
        lit_vars(lits.subrange(0, i + 1)) == lit_vars(lits.subrange(0, i)).insert(abs_lit(lits[i] as int)),
{
    let a = lits.subrange(0, i);
    let b = lits.subrange(0, i + 1);
    assert forall|v: int| lit_vars(b).contains(v) == lit_vars(a).insert(abs_lit(lits[i] as int)).contains(v) by {
        if lit_vars(b).contains(v) {
            let k = choose|k: int| 0 <= k < b.len() && abs_lit(b[k] as int) == v;
            if k < i {
                assert(a[k] == b[k]);
            }
        }
        if lit_vars(a).contains(v) {
            let k = choose|k: int| 0 <= k < a.len() && abs_lit(a[k] as int) == v;
            assert(b[k] == a[k]);
        }
        if v == abs_lit(lits[i] as int) {
            assert(b[i] == lits[i]);
        }
    }
    assert(lit_vars(b) =~= lit_vars(a).insert(abs_lit(lits[i] as int)));
}

/// Growing the used flags with unused variables keeps which variables are used.
pub(crate) proof fn lemma_used_grown(s0: &Internal, s1: &Internal)
    requires
        s0.used@.len() <= s1.used@.len(),
        s1.used@.subrange(0, s0.used@.len() as int) == s0.used@,
        forall|v: int| s0.used@.len() <= v < s1.used@.len() ==> cloned::<bool>(false, #[trigger] s1.used@[v]),
    ensures
        forall|v: int| #[trigger] s1.is_used(v) == s0.is_used(v),
        s1.used_set() == s0.used_set(),
{
    assert forall|v: int| #[trigger] s1.is_used(v) == s0.is_used(v) by {
        if 0 <= v < s0.used@.len() {
            assert(s1.used@[v] == s1.used@.subrange(0, s0.used@.len() as int)[v]);
        } else if s0.used@.len() <= v < s1.used@.len() {
            assert(cloned::<bool>(false, s1.used@[v]));
        }
    }
    assert(s1.used_set() =~= s0.used_set());
}

/// Growing the variables (`s1` after growing the decision heap, `s2` after inserting the new
/// variables) keeps every unassigned used variable in the heap.
pub(crate) proof fn lemma_init_decision_heap(s0: &Internal, s1: &Internal, s2: &Internal)
    requires
        s0.cdcl_invariant(),
        forall|v: int| #[trigger] s2.is_used(v) == s0.is_used(v),
        asg_wf(&s2.assignment),
        trail_view(&s2.assignment) == trail_view(&s0.assignment),
        slots(&s0.order) == s0.num_vars + 1,
        forall|v: int| 0 <= v < slots(&s0.order) ==> #[trigger] in_decision_heap(&s1.order, v) == in_decision_heap(&s0.order, v),
        forall|u: int| #[trigger] in_decision_heap(&s1.order, u) ==> in_decision_heap(&s2.order, u),
        forall|u: int| s0.num_vars < u <= s2.num_vars ==> #[trigger] in_decision_heap(&s2.order, u),
    ensures
        s2.unassigned_in_decision_heap(),
{
    lemma_asg_facts(&s0.assignment);
    lemma_asg_facts(&s2.assignment);
    assert forall|v: int| 1 <= v <= s2.num_vars && v != 0 && s2.is_used(v) && !on_trail(&s2.assignment, v) implies
        #[trigger] in_decision_heap(&s2.order, v) by {
        if v <= s0.num_vars {
            assert(!on_trail(&s0.assignment, v));
            assert(in_decision_heap(&s0.order, v));
            assert(in_decision_heap(&s1.order, v));
        }
    }
}

/// With no clauses, an empty trail at the root and the cursor at 0, the watches are complete.
pub(crate) proof fn lemma_empty_complete(ws: Seq<Seq<Watch>>, lv: Seq<int>)
    ensures
        watch_complete(ws, Seq::<ClauseEntry>::empty(), Seq::<int>::empty(), lv, Seq::<int>::empty(), 0),
{
    reveal(watch_complete);
}

/// Growing the variables (`s1`, new watch lists empty, the trail and the clause DB unchanged)
/// keeps the watches complete: no clause literal names a new list.
pub(crate) proof fn lemma_init_complete(s0: &Internal, s1: &Internal)
    requires
        s0.cdcl_invariant(),
        s0.watches_complete(),
        s1.clauses == s0.clauses,
        s1.propagated == s0.propagated,
        trail_view(&s1.assignment) == trail_view(&s0.assignment),
        trail_levels(&s1.assignment) == trail_levels(&s0.assignment),
        level_start_view(&s1.assignment) == level_start_view(&s0.assignment),
        s1.watches@.len() >= s0.watches@.len(),
        s1.watches@.subrange(0, s0.watches@.len() as int) == s0.watches@,
    ensures
        s1.watches_complete(),
{
    reveal(watch_complete);
    let ws0 = watch_lists(s0.watches@);
    let ws1 = watch_lists(s1.watches@);
    let db = db_view(&s0.clauses);
    assert forall|x: int, c: int| 2 <= x < ws1.len() && 0 <= c < db.len() && !(#[trigger] db[c]).deleted
        && db[c].lits.len() >= 2 implies occ2(db[c].lits, lit_of_index(x)) <= #[trigger] watch_count(ws1[x], c) by {
        if x < ws0.len() {
            assert(s1.watches@[x] == s1.watches@.subrange(0, s0.watches@.len() as int)[x]);
            assert(ws1[x] == ws0[x]);
            assert(occ2(db[c].lits, lit_of_index(x)) <= watch_count(ws0[x], c));
        } else {
            let lits = db[c].lits;
            assert(lits.contains(lits[0]) && lits.contains(lits[1]));
            lemma_lit_index_range(lits[0], s0.num_vars as int);
            lemma_lit_index_range(lits[1], s0.num_vars as int);
            if lits[0] == lit_of_index(x) {
                assert(lit_index_spec(lits[0]) == x);
            }
            if lits[1] == lit_of_index(x) {
                assert(lit_index_spec(lits[1]) == x);
            }
        }
    }
}

/// The one way the clause DB changes outside propagation: every existing clause keeps its
/// literals and learned flag exactly (other fields, like the deleted flag, may change), new
/// clauses may be appended with literals in range, and nothing but the clause DB and the ID
/// counter changes. That keeps the invariant, and no watch names an appended clause.
pub(crate) proof fn lemma_lits_kept_inv(s0: &Internal, s1: &Internal)
    requires
        s0.cdcl_invariant(),
        *s1 == (Internal { clauses: s1.clauses, next_clause_id: s1.next_clause_id, ..*s0 }),
        db_wf(&s1.clauses),
        db_view(&s0.clauses).len() <= db_view(&s1.clauses).len(),
        forall|c: int| 0 <= c < db_view(&s0.clauses).len() ==>
            #[trigger] db_view(&s1.clauses)[c].lits == db_view(&s0.clauses)[c].lits
            && db_view(&s1.clauses)[c].learned == db_view(&s0.clauses)[c].learned,
        forall|c: int, m: int| db_view(&s0.clauses).len() <= c < db_view(&s1.clauses).len()
            && #[trigger] db_view(&s1.clauses)[c].lits.contains(m) ==> lit_ok(m, s0.num_vars as int),
        forall|c: int, m: int| db_view(&s0.clauses).len() <= c < db_view(&s1.clauses).len()
            && #[trigger] db_view(&s1.clauses)[c].lits.contains(m) ==> s0.is_used(abs_lit(m)),
        forall|c: int| 0 <= c < db_view(&s0.clauses).len() && #[trigger] db_view(&s1.clauses)[c].deleted
            && !db_view(&s0.clauses)[c].deleted ==> s0.unused(c),
    ensures
        s1.cdcl_invariant(),
        forall|x: int, p: int| 0 <= x < s1.watches@.len() && 0 <= p < s1.watches@[x]@.len()
            ==> (#[trigger] s1.watches@[x]@[p]).spec_clause() < db_view(&s0.clauses).len(),
{
    let db = db_view(&s0.clauses);
    let db1 = db_view(&s1.clauses);
    assert forall|c: int, m: int| 0 <= c < db1.len() && #[trigger] db1[c].lits.contains(m) implies
        lit_ok(m, s1.num_vars as int) && s1.is_used(abs_lit(m)) by {
        if c < db.len() {
            assert(db1[c].lits == db[c].lits);
        }
    }
    assert forall|c: int| 0 <= c < db.len() implies #[trigger] same_lits(db1[c].lits, db[c].lits) by {
        assert(db1[c].lits == db[c].lits);
    }
    assert forall|k: int| 0 <= k < s1.learned@.len() implies db1[#[trigger] s1.learned@[k] as int].learned by {
        let c = s1.learned@[k] as int;
        assert(db1[c].lits == db[c].lits);
    }
    let a = &s0.assignment;
    assert forall|i: int| 0 <= i < trail_view(a).len() && 0 <= #[trigger] trail_reasons(a)[i] < db.len()
        && db1[trail_reasons(a)[i]].deleted implies db[trail_reasons(a)[i]].deleted by {
        let c = trail_reasons(a)[i];
        if !db[c].deleted {
            assert(s0.unused(c));
        }
    }
    lemma_trail_inv_db(trail_view(a), trail_reasons(a), trail_levels(a), level_start_view(a), db, db1);
    lemma_watches_lits_kept(watch_lists(s0.watches@), db, db1);
    assert forall|x: int, p: int| 0 <= x < s1.watches@.len() && 0 <= p < s1.watches@[x]@.len()
        implies (#[trigger] s1.watches@[x]@[p]).spec_clause() < db.len() by {
        assert(watch_lists(s0.watches@)[x] == s0.watches@[x]@);
    }
}

/// Conflict analysis keeps the invariant: it changes only the seen stamps (keeping them at most
/// the generation), the activities and decision heap (keeping them well formed), and clause
/// activity words (keeping the clause DB view).
pub(crate) proof fn lemma_analyze_inv(s0: &Internal, s1: &Internal)
    requires
        s0.cdcl_invariant(),
        s1.analyze_frame(s0),
        s1.assignment == s0.assignment,
        db_wf(&s1.clauses),
        db_view(&s1.clauses) == db_view(&s0.clauses),
        s1.seen_stamp@.len() == s0.seen_stamp@.len(),
        forall|v: int| 0 <= v < s1.seen_stamp@.len() ==> s1.seen_stamp@[v] <= s1.seen_gen,
    ensures
        s1.cdcl_invariant(),
{
}

/// A literal of the solver's variables names a watch list, of index 2 or above, that belongs to it.
pub(crate) proof fn lemma_lit_index_range(l: int, num_vars: int)
    requires
        lit_ok(l, num_vars),
    ensures
        2 <= lit_index_spec(l) < 2 * (num_vars + 1),
        lit_of_index(lit_index_spec(l)) == l,
{
}

/// Different nonzero literals have different watch lists.
pub(crate) proof fn lemma_lit_index_inj(a: int, b: int)
    requires
        a != 0,
        b != 0,
    ensures
        lit_index_spec(a) == lit_index_spec(b) <==> a == b,
{
}

/// Literal `l`, number `k` of clause `c` (input clause `i` of `f`), is neither 0 nor `i32::MIN`.
pub(crate) proof fn lemma_input_lit(f: Seq<Vec<i32>>, i: int, c: Seq<i32>, k: int, l: i32)
    requires
        well_formed(view(f)),
        0 <= i < f.len(),
        view(f)[i] == view_clause(c),
        0 <= k < c.len(),
        l == c[k],
    ensures
        l != 0,
        l != i32::MIN,
{
    assert(view_clause(c)[k] == l as int);
}

/// Before anything is recorded: the empty clause DB is consistent with the empty proof, which has
/// no clauses and no inputs, and no input clause of `f` has been added.
pub(crate) proof fn lemma_nothing_recorded(f: Seq<Vec<i32>>)
    ensures
        consistent(Seq::<ClauseEntry>::empty(), Seq::<ProofStep>::empty()),
        proof_clauses(Seq::<ProofStep>::empty()) == Seq::<Clause>::empty(),
        originals(Seq::<ProofStep>::empty()) == Seq::<Clause>::empty(),
        view(f.subrange(0, 0)) == Seq::<Clause>::empty(),
{
    lemma_empty_consistent();
    lemma_empty_proof();
    assert(view(f.subrange(0, 0)) =~= Seq::<Clause>::empty());
}

/// Input clause `i` of `f` (`c`) has no literal 0 or `i32::MIN`, and adding it extends the inputs
/// added so far by it.
pub(crate) proof fn lemma_input_clause(f: Seq<Vec<i32>>, i: int, c: Seq<i32>)
    requires
        well_formed(view(f)),
        0 <= i < f.len(),
        f[i]@ == c,
    ensures
        forall|k: int| 0 <= k < c.len() ==> #[trigger] c[k] != 0 && c[k] != i32::MIN,
        view(f.subrange(0, i + 1)) == view(f.subrange(0, i)).push(view_clause(c)),
{
    assert(view(f)[i] == view_clause(c));
    assert forall|k: int| 0 <= k < c.len() implies #[trigger] c[k] != 0 && c[k] != i32::MIN by {
        assert(view(f)[i][k] == c[k] as int);
    }
    assert(view(f.subrange(0, i + 1)) =~= view(f.subrange(0, i)).push(view_clause(c)));
}

/// `2 * x` as a shift, for sizes that fit.
pub(crate) proof fn lemma_shl1(x: usize)
    requires
        x <= 0x8000_0000,
    ensures
        (x << 1usize) == x * 2,
{
    assert((x << 1usize) == x * 2) by (bit_vector)
        requires x <= 0x8000_0000usize;
}

/// Pushing a watch on clause `ci` to the list of `lits[0]` (`vs0` to `vs1`) and another to the
/// list of `lits[1]` (`vs1` to `vs2`) adds, in each list of a literal, as many watches on `ci` as
/// the first two literals have copies of that literal.
pub(crate) proof fn lemma_watched_counts(
    vs0: Seq<Vec<Watch>>,
    vs1: Seq<Vec<Watch>>,
    vs2: Seq<Vec<Watch>>,
    ci: int,
    lits: Seq<int>,
    w0: Watch,
    w1: Watch,
)
    requires
        lits.len() >= 2,
        lits[0] != 0,
        lits[1] != 0,
        pushed_watch(vs0, vs1, lit_index_spec(lits[0]), w0),
        pushed_watch(vs1, vs2, lit_index_spec(lits[1]), w1),
        w0.spec_clause() == ci,
        w1.spec_clause() == ci,
    ensures
        forall|x: int, c: int| 2 <= x < vs2.len() ==>
            #[trigger] watch_count(watch_lists(vs2)[x], c)
                == watch_count(watch_lists(vs0)[x], c) + if c == ci { occ2(lits, lit_of_index(x)) } else { 0 },
{
    let x0 = lit_index_spec(lits[0]);
    let x1 = lit_index_spec(lits[1]);
    lemma_lit_of_index(lits[0]);
    lemma_lit_of_index(lits[1]);
    assert forall|x: int, c: int| 2 <= x < vs2.len() implies
        #[trigger] watch_count(watch_lists(vs2)[x], c)
            == watch_count(watch_lists(vs0)[x], c) + if c == ci { occ2(lits, lit_of_index(x)) } else { 0 } by {
        let l = lit_of_index(x);
        assert(l == lits[0] <==> x == x0) by {
            if l == lits[0] { lemma_lit_index_of(x, l); }
        }
        assert(l == lits[1] <==> x == x1) by {
            if l == lits[1] { lemma_lit_index_of(x, l); }
        }
        if x == x0 {
            lemma_watch_count_push(vs0[x]@, w0, c);
        }
        if x == x1 {
            lemma_watch_count_push(vs1[x]@, w1, c);
        }
        assert(watch_lists(vs0)[x] == vs0[x]@);
        assert(watch_lists(vs1)[x] == vs1[x]@);
        assert(watch_lists(vs2)[x] == vs2[x]@);
    }
}

/// A watch list index of 2 or above is the index of its own literal.
pub(crate) proof fn lemma_lit_index_of(z: int, l: int)
    requires
        z >= 2,
        lit_of_index(z) == l,
    ensures
        lit_index_spec(l) == z,
{
}

/// The array index of literal `v` or `-v`, for a variable `v`, by shifting and setting the low bit.
pub(crate) proof fn lemma_lit_index_bits(v: usize)
    requires
        v <= 0x8000_0000usize,
    ensures
        (v << 1usize) | 1usize == v * 2 + 1,
        (v << 1usize) | 0usize == v * 2,
{
    assert((v << 1usize) | 1usize == v * 2 + 1) by (bit_vector)
        requires v <= 0x8000_0000usize;
    assert((v << 1usize) | 0usize == v * 2) by (bit_vector)
        requires v <= 0x8000_0000usize;
}

/// Inserting variable `var` (`o1`, from `o0`) into a heap that holds every variable of `o` and
/// every one from `n + 1` below `var` holds them and `var` as well.
pub(crate) proof fn lemma_heap_filled(o: &VarOrder, o0: &VarOrder, o1: &VarOrder, n: int, var: int)
    requires
        forall|u: int| #[trigger] in_decision_heap(o, u) ==> in_decision_heap(o0, u),
        forall|u: int| n < u < var ==> #[trigger] in_decision_heap(o0, u),
        in_decision_heap(o1, var),
        forall|u: int| #[trigger] in_decision_heap(o0, u) ==> in_decision_heap(o1, u),
    ensures
        forall|u: int| #[trigger] in_decision_heap(o, u) ==> in_decision_heap(o1, u),
        forall|u: int| n < u < var + 1 ==> #[trigger] in_decision_heap(o1, u),
{
    assert forall|u: int| n < u < var + 1 implies #[trigger] in_decision_heap(o1, u) by {
        if u < var {
            assert(in_decision_heap(o0, u));
        }
    }
    assert forall|u: int| #[trigger] in_decision_heap(o, u) implies in_decision_heap(o1, u) by {
        assert(in_decision_heap(o0, u));
    }
}

impl Internal {
    /// Literal `k` of clause `ci` is in range.
    pub(crate) proof fn lemma_clause_lit(&self, ci: int, k: int)
        requires
            self.parts_ok(),
            0 <= ci < db_view(&self.clauses).len(),
            0 <= k < db_view(&self.clauses)[ci].lits.len(),
        ensures
            db_view(&self.clauses)[ci].lits.contains(db_view(&self.clauses)[ci].lits[k]),
            lit_ok(db_view(&self.clauses)[ci].lits[k], self.num_vars as int),
    {
        assert(db_view(&self.clauses)[ci].lits.contains(db_view(&self.clauses)[ci].lits[k]));
    }

    /// When `ci` implies `lit` and the other literals sit at levels up to `level`, each is false
    /// by a trail position at its own level.
    pub(crate) proof fn lemma_implied_levels(&self, lit: int, ci: int, level: int)
        requires
            self.parts_ok(),
            self.implied_by(lit, ci),
            forall|m: int| #[trigger] db_view(&self.clauses)[ci].lits.contains(m) && m != lit ==>
                level_view(&self.assignment, abs_lit(m)) <= level,
        ensures
            forall|m: int| #[trigger] db_view(&self.clauses)[ci].lits.contains(m) && m != lit ==>
                exists|j: int| 0 <= j < trail_view(&self.assignment).len()
                    && #[trigger] trail_view(&self.assignment)[j] == -m
                    && trail_levels(&self.assignment)[j] <= level,
    {
        let t = trail_view(&self.assignment);
        assert forall|m: int| #[trigger] db_view(&self.clauses)[ci].lits.contains(m) && m != lit implies
            exists|j: int| 0 <= j < t.len() && #[trigger] t[j] == -m && trail_levels(&self.assignment)[j] <= level by {
            let j = choose|j: int| 0 <= j < t.len() && t[j] == -m;
            assert(abs_lit(-m) == abs_lit(m));
            assert(trail_levels(&self.assignment)[j] == level_view(&self.assignment, abs_lit(t[j])));
        }
    }

    /// The literals of a clause that implies `lit` other than `lit` sit at levels up to the
    /// current one.
    pub(crate) proof fn lemma_implied_cur(&self, lit: int, ci: int)
        requires
            self.parts_ok(),
            self.implied_by(lit, ci),
        ensures
            forall|m: int| #[trigger] db_view(&self.clauses)[ci].lits.contains(m) && m != lit ==>
                level_view(&self.assignment, abs_lit(m)) <= cur_level_view(&self.assignment),
    {
        lemma_asg_facts(&self.assignment);
        let t = trail_view(&self.assignment);
        assert forall|m: int| #[trigger] db_view(&self.clauses)[ci].lits.contains(m) && m != lit implies
            level_view(&self.assignment, abs_lit(m)) <= cur_level_view(&self.assignment) by {
            let j = choose|j: int| 0 <= j < t.len() && t[j] == -m;
            assert(abs_lit(t[j]) == abs_lit(m));
        }
    }

    /// Reordering the literals of clauses keeps the parts and the trail invariant.
    pub(crate) proof fn lemma_reordered_parts(&self, s1: &Internal)
        requires
            self.parts_ok(),
            self.trail_inv_with(level_start_view(&self.assignment)),
            db_wf(&s1.clauses),
            db_reordered(db_view(&self.clauses), db_view(&s1.clauses)),
            *s1 == (Internal { clauses: s1.clauses, ..*self }),
        ensures
            s1.parts_ok(),
            s1.trail_inv_with(level_start_view(&s1.assignment)),
    {
        let db = db_view(&self.clauses);
        let db1 = db_view(&s1.clauses);
        assert forall|ci: int, m: int| 0 <= ci < db1.len() && #[trigger] db1[ci].lits.contains(m) implies
            lit_ok(m, s1.num_vars as int) by {
            assert(same_lits(db1[ci].lits, db[ci].lits));
            assert(db[ci].lits.contains(m));
        }
        assert forall|ci: int| 0 <= ci < db.len() implies #[trigger] same_lits(db1[ci].lits, db[ci].lits) by {}
        let a = &self.assignment;
        lemma_trail_inv_db(trail_view(a), trail_reasons(a), trail_levels(a), level_start_view(a), db, db1);
    }

    /// Changing only the assignment (keeping it well formed and its size) and the phases keeps the
    /// parts.
    pub(crate) proof fn lemma_parts_after_assign(&self, s1: &Internal, lit: int)
        requires
            self.parts_ok(),
            s1.same_except_trail(self),
            asg_wf(&s1.assignment),
            num_vars_view(&s1.assignment) == num_vars_view(&self.assignment),
            s1.phase@.len() == self.phase@.len(),
            trail_view(&s1.assignment) == trail_view(&self.assignment).push(lit),
            self.is_used(abs_lit(lit)),
        ensures
            s1.parts_ok(),
    {
        let t0 = trail_view(&self.assignment);
        let t1 = trail_view(&s1.assignment);
        assert forall|j: int| 0 <= j < t1.len() implies s1.is_used(abs_lit(#[trigger] t1[j])) by {
            if j < t0.len() {
                assert(t1[j] == t0[j]);
            }
        }
    }

    /// Marking `var` used (`s1`: the used flags and the decision heap changed, the heap stays well
    /// formed, keeps its variables and holds `var` when it is unassigned) keeps the invariant.
    pub(crate) proof fn lemma_marked_used(&self, s1: &Internal, var: int)
        requires
            self.cdcl_invariant(),
            1 <= var <= self.num_vars,
            *s1 == (Internal { used: s1.used, order: s1.order, ..*self }),
            s1.used@ == self.used@.update(var, true),
            decision_heap_wf(&s1.order, self.num_vars + 1),
            forall|u: int| #[trigger] in_decision_heap(&self.order, u) ==> in_decision_heap(&s1.order, u),
            !on_trail(&self.assignment, var) ==> in_decision_heap(&s1.order, var),
        ensures
            s1.cdcl_invariant(),
            s1.used_set() == self.used_set().insert(var),
            forall|v: int| #[trigger] self.is_used(v) ==> s1.is_used(v),
            s1.preserved_from(self),
            self.watches_complete() ==> s1.watches_complete(),
    {
        assert forall|v: int| #[trigger] self.is_used(v) implies s1.is_used(v) by {}
        assert(s1.used_set() =~= self.used_set().insert(var));
        assert forall|v: int| 1 <= v <= s1.num_vars && v != 0 && s1.is_used(v) && !on_trail(&s1.assignment, v) implies
            #[trigger] in_decision_heap(&s1.order, v) by {
            if v != var {
                assert(self.is_used(v));
                assert(in_decision_heap(&self.order, v));
            }
        }
        let t = trail_view(&self.assignment);
        assert forall|j: int| 0 <= j < t.len() && #[trigger] trail_levels(&self.assignment)[j] <= cur_level_view(&s1.assignment) implies
            exists|k: int| 0 <= k < trail_view(&s1.assignment).len() && trail_view(&s1.assignment)[k] == t[j]
                && trail_levels(&s1.assignment)[k] == trail_levels(&self.assignment)[j] by {
            assert(trail_view(&s1.assignment)[j] == t[j]);
        }
    }

    /// A solver with an empty clause DB, trail and watch lists keeps the invariant.
    pub(crate) proof fn lemma_inv_empty(&self)
        requires
            db_wf(&self.clauses),
            asg_wf(&self.assignment),
            num_vars_view(&self.assignment) == self.num_vars + 1,
            db_view(&self.clauses) == Seq::<ClauseEntry>::empty(),
            trail_view(&self.assignment) == Seq::<int>::empty(),
            cur_level_view(&self.assignment) == 0,
            self.watches@.len() == 2 * (self.num_vars + 1),
            forall|x: int| 0 <= x < self.watches@.len() ==> #[trigger] self.watches@[x]@.len() == 0,
            self.activity@.len() == self.num_vars + 1,
            self.phase@.len() == self.num_vars + 1,
            self.used@.len() == self.num_vars + 1,
            self.seen_stamp@.len() == self.num_vars + 1,
            forall|v: int| 0 <= v < self.num_vars + 1 ==> self.seen_stamp@[v] <= self.seen_gen,
            decision_heap_wf(&self.order, self.num_vars + 1),
            forall|v: int| 1 <= v <= self.num_vars ==> #[trigger] in_decision_heap(&self.order, v),
            self.learned@.len() == 0,
            self.incremental.observed@.len() == self.num_vars + 1,
        ensures
            self.cdcl_invariant(),
            level_start_view(&self.assignment) == Seq::<int>::empty(),
    {
        lemma_asg_facts(&self.assignment);
        assert(level_start_view(&self.assignment) =~= Seq::<int>::empty());
        let ws = watch_lists(self.watches@);
        assert forall|x: int, c: int| 2 <= x < ws.len() && 0 <= c < 0 implies
            #[trigger] nb_count(ws[x], c) <= 0 by {}
        assert forall|x: int| 0 <= x < ws.len() implies #[trigger] ws[x].len() == 0 by {
            assert(ws[x] == self.watches@[x]@);
        }
    }

    /// The invariant gives the trail facts conflict analysis and the refutation use, and at the
    /// root every trail position is a propagation.
    pub(crate) proof fn lemma_inv_trail_ok(&self)
        requires
            self.cdcl_invariant(),
        ensures
            self.trail_ok(),
            cur_level_view(&self.assignment) == 0 ==> forall|i: int|
                0 <= i < trail_reasons(&self.assignment).len() ==> #[trigger] trail_reasons(&self.assignment)[i] >= 0,
    {
        let a = &self.assignment;
        lemma_asg_facts(a);
        lemma_trail_short(a);
        lemma_trail_inv_sound(trail_view(a), trail_reasons(a), trail_levels(a), level_start_view(a), db_view(&self.clauses));
    }

    /// Assigning `lit` for `reason` at the current level (`s1`) keeps the parts and the trail
    /// invariant.
    pub(crate) proof fn lemma_assign_keeps(&self, s1: &Internal, lit: int, reason: Reason)
        requires
            self.assign_pre(lit, reason),
            s1.same_except_trail(self),
            s1.phase@.len() == self.phase@.len(),
            asg_wf(&s1.assignment),
            assigned(&self.assignment, &s1.assignment, lit, cur_level_view(&self.assignment), reason),
        ensures
            s1.assigned_from(self, lit),
    {
        let a0 = &self.assignment;
        lemma_asg_facts(a0);
        lemma_assigned_seqs(a0, &s1.assignment, lit, cur_level_view(a0), reason);
        let t = trail_view(a0);
        let ls = level_start_view(a0);
        assert forall|j: int| 0 <= j < t.len() implies abs_lit(#[trigger] t[j]) != abs_lit(lit) by {
            if abs_lit(t[j]) == abs_lit(lit) {
                assert(on_trail(a0, abs_lit(lit)));
            }
        }
        match reason {
            Reason::Decision => {
                assert(ls.drop_last().push(t.len() as int) =~= ls);
                lemma_trail_inv_decide(t, trail_reasons(a0), trail_levels(a0), ls.drop_last(), db_view(&self.clauses), lit);
            },
            Reason::Clause(ci) => {
                self.lemma_implied_cur(lit, ci as int);
                self.lemma_implied_levels(lit, ci as int, cur_level_view(a0));
                lemma_trail_inv_propagate(t, trail_reasons(a0), trail_levels(a0), ls, db_view(&self.clauses), lit, ci as int, cur_level_view(a0));
            },
        }
        self.lemma_parts_after_assign(s1, lit);
    }

    /// Another literal `other` of a clause that implies `lit` is false, so its variable is at a
    /// level up to the current one.
    pub(crate) proof fn lemma_other_level(&self, lit: int, ci: int, other: int)
        requires
            self.parts_ok(),
            self.implied_by(lit, ci),
            db_view(&self.clauses)[ci].lits.contains(other),
            other != lit,
        ensures
            level_view(&self.assignment, abs_lit(other)) <= cur_level_view(&self.assignment),
    {
        lemma_asg_facts(&self.assignment);
        let t = trail_view(&self.assignment);
        let j = choose|j: int| 0 <= j < t.len() && t[j] == -other;
        assert(abs_lit(t[j]) == abs_lit(other));
    }

    /// Assigning the implied `lit` at `level`, which is at least the level of every other literal
    /// of clause `ci` (`s1`), keeps the parts and the trail invariant.
    pub(crate) proof fn lemma_implied_assign_keeps(&self, s1: &Internal, lit: int, cu: usize, level: int)
        requires
            self.implied_pre(lit, cu as int),
            0 <= level <= cur_level_view(&self.assignment),
            forall|t: int| 0 <= t < db_view(&self.clauses)[cu as int].lits.len() && db_view(&self.clauses)[cu as int].lits[t] != lit ==>
                level_view(&self.assignment, abs_lit(#[trigger] db_view(&self.clauses)[cu as int].lits[t])) <= level,
            s1.same_except_trail(self),
            s1.phase@.len() == self.phase@.len(),
            asg_wf(&s1.assignment),
            assigned(&self.assignment, &s1.assignment, lit, level, Reason::Clause(cu)),
            0 <= cu < db_view(&self.clauses).len(),
        ensures
            s1.assigned_from(self, lit),
    {
        let ci = cu as int;
        let a0 = &self.assignment;
        let lits = db_view(&self.clauses)[ci].lits;
        lemma_asg_facts(a0);
        lemma_assigned_seqs(a0, &s1.assignment, lit, level, Reason::Clause(cu));
        let t = trail_view(a0);
        assert forall|j: int| 0 <= j < t.len() implies abs_lit(#[trigger] t[j]) != abs_lit(lit) by {
            if abs_lit(t[j]) == abs_lit(lit) {
                assert(on_trail(a0, abs_lit(lit)));
            }
        }
        assert forall|m: int| #[trigger] lits.contains(m) && m != lit implies level_view(a0, abs_lit(m)) <= level by {
            let t2 = choose|t2: int| 0 <= t2 < lits.len() && lits[t2] == m;
        }
        self.lemma_implied_levels(lit, ci, level);
        lemma_trail_inv_propagate(t, trail_reasons(a0), trail_levels(a0), level_start_view(a0), db_view(&self.clauses), lit, ci, level);
        self.lemma_parts_after_assign(s1, lit);
    }

    /// The first two literals of clause `ci` can be watched: they are in range, their lists exist,
    /// and clause indices fit a watch.
    pub(crate) proof fn lemma_watchable(&self, ci: int)
        requires
            self.parts_ok(),
            0 <= ci < db_view(&self.clauses).len(),
            db_view(&self.clauses)[ci].lits.len() >= 2,
        ensures
            ({
                let lits = db_view(&self.clauses)[ci].lits;
                &&& db_view(&self.clauses).len() < 0x8000_0000
                &&& lit_ok(lits[0], self.num_vars as int)
                &&& lit_ok(lits[1], self.num_vars as int)
                &&& 2 <= lit_index_spec(lits[0]) < 2 * (self.num_vars + 1)
                &&& 2 <= lit_index_spec(lits[1]) < 2 * (self.num_vars + 1)
                &&& lit_of_index(lit_index_spec(lits[0])) == lits[0]
                &&& lit_of_index(lit_index_spec(lits[1])) == lits[1]
            }),
    {
        let lits = db_view(&self.clauses)[ci].lits;
        self.lemma_clause_lit(ci, 0);
        self.lemma_clause_lit(ci, 1);
        lemma_db_len_bound(&self.clauses);
        lemma_lit_index_range(lits[0], self.num_vars as int);
        lemma_lit_index_range(lits[1], self.num_vars as int);
    }

    /// Watching clause `ci` (no watch names it yet) on its first two literals, each watch blocked
    /// by the other literal: `vs0` to `vs1` to `vs2` push them. The watches still fit the clause DB.
    pub(crate) proof fn lemma_watched_new(&self, vs0: Seq<Vec<Watch>>, vs1: Seq<Vec<Watch>>, vs2: Seq<Vec<Watch>>, ci: int, w0: Watch, w1: Watch)
        requires
            self.cdcl_invariant(),
            vs0 == self.watches@,
            0 <= ci < db_view(&self.clauses).len(),
            !db_view(&self.clauses)[ci].deleted,
            ({
                let lits = db_view(&self.clauses)[ci].lits;
                &&& lits.len() >= 2
                &&& pushed_watch(vs0, vs1, lit_index_spec(lits[0]), w0)
                &&& pushed_watch(vs1, vs2, lit_index_spec(lits[1]), w1)
                &&& w0.spec_blocking_lit() as int == lits[1]
                &&& w1.spec_blocking_lit() as int == lits[0]
                &&& w0.spec_binary() == (lits.len() == 2)
                &&& w1.spec_binary() == (lits.len() == 2)
            }),
            w0.spec_clause() == ci,
            w1.spec_clause() == ci,
            forall|x: int, p: int| 0 <= x < self.watches@.len() && 0 <= p < self.watches@[x]@.len()
                ==> (#[trigger] self.watches@[x]@[p]).spec_clause() < ci,
        ensures
            watches_ok(watch_lists(vs2), db_view(&self.clauses)),
            vs2.len() == vs0.len(),
    {
        let lits = db_view(&self.clauses)[ci].lits;
        self.lemma_watchable(ci);
        let ws0 = watch_lists(vs0);
        let x0 = lit_index_spec(lits[0]);
        let x1 = lit_index_spec(lits[1]);
        let ws1 = watch_lists(vs1);
        assert(ws1 =~= ws0.update(x0, ws0[x0].push(w0)));
        assert(watch_lists(vs2) =~= ws1.update(x1, ws1[x1].push(w1)));
        lemma_watch_new_clause(ws0, db_view(&self.clauses), ci, lits[0], lits[1], w0, w1);
    }

    /// A literal that is 0, `i32::MIN` or of a variable above the solver's is not on the trail,
    /// and neither is its negation or its variable.
    pub(crate) proof fn lemma_lit_out_of_range(&self, lit: int)
        requires
            self.parts_ok(),
            i32::MIN <= lit <= i32::MAX,
            lit == 0 || lit == i32::MIN || abs_lit(lit) > self.num_vars,
        ensures
            lit != 0 ==> !trail_view(&self.assignment).contains(lit),
            lit != 0 && lit != i32::MIN ==> !trail_view(&self.assignment).contains(-lit),
            lit != 0 && lit != i32::MIN ==> !on_trail(&self.assignment, abs_lit(lit)),
    {
        lemma_asg_facts(&self.assignment);
        let t = trail_view(&self.assignment);
        if lit != 0 && t.contains(lit) {
            let j = choose|j: int| 0 <= j < t.len() && t[j] == lit;
        }
        if lit != 0 && lit != i32::MIN && t.contains(-lit) {
            let j = choose|j: int| 0 <= j < t.len() && t[j] == -lit;
        }
        if lit != 0 && lit != i32::MIN && on_trail(&self.assignment, abs_lit(lit)) {
            let j = choose|j: int| 0 <= j < t.len() && abs_lit(#[trigger] t[j]) == abs_lit(lit);
        }
    }

    /// The trail does not hold both `lit` and `-lit`.
    pub(crate) proof fn lemma_not_both(&self, lit: int)
        requires
            self.parts_ok(),
            trail_view(&self.assignment).contains(-lit),
        ensures
            !trail_view(&self.assignment).contains(lit),
    {
        lemma_asg_facts(&self.assignment);
        let t = trail_view(&self.assignment);
        if t.contains(lit) {
            let i = choose|i: int| 0 <= i < t.len() && t[i] == lit;
            let j = choose|j: int| 0 <= j < t.len() && t[j] == -lit;
            assert(abs_lit(t[i]) == abs_lit(t[j]));
        }
    }

    /// Assigning `lit` for `reason` at the current level (`s1`, from `self`) is an assignment that
    /// keeps the decision heap and the placed assumptions.
    pub(crate) proof fn lemma_assigned(&self, s1: &Internal, lit: int, reason: Reason)
        requires
            self.assign_pre(lit, reason),
            s1.same_except_trail(self),
            s1.phase@.len() == self.phase@.len(),
            asg_wf(&s1.assignment),
            assigned(&self.assignment, &s1.assignment, lit, cur_level_view(&self.assignment), reason),
        ensures
            s1.assigned_from(self, lit),
            self.unassigned_in_decision_heap_except(abs_lit(lit)) ==> s1.unassigned_in_decision_heap(),
            s1.assumptions_placed_kept(self),
            trail_levels(&s1.assignment).last() == cur_level_view(&self.assignment),
    {
        lemma_assigned_seqs(&self.assignment, &s1.assignment, lit, cur_level_view(&self.assignment), reason);
        self.lemma_assign_keeps(s1, lit, reason);
        lemma_decision_heap_after_assign(self, s1, lit);
        lemma_placed_after_push(self, s1);
    }

    /// Assigning `lit` implied by clause `ci` at `level`, the highest level of its other literals
    /// (`s1`, from `self`), is an assignment that keeps the decision heap and the placed
    /// assumptions, at level 0 or that of another literal of the clause.
    pub(crate) proof fn lemma_implied_assigned(&self, s1: &Internal, lit: int, ci: usize, level: int)
        requires
            self.implied_pre(lit, ci as int),
            0 <= level <= cur_level_view(&self.assignment),
            forall|t: int| 0 <= t < db_view(&self.clauses)[ci as int].lits.len() && db_view(&self.clauses)[ci as int].lits[t] != lit ==>
                level_view(&self.assignment, abs_lit(#[trigger] db_view(&self.clauses)[ci as int].lits[t])) <= level,
            level == 0 || exists|t: int| 0 <= t < db_view(&self.clauses)[ci as int].lits.len()
                && db_view(&self.clauses)[ci as int].lits[t] != lit
                && level_view(&self.assignment, abs_lit(#[trigger] db_view(&self.clauses)[ci as int].lits[t])) == level,
            s1.same_except_trail(self),
            s1.phase@.len() == self.phase@.len(),
            asg_wf(&s1.assignment),
            assigned(&self.assignment, &s1.assignment, lit, level, Reason::Clause(ci)),
            0 <= ci < db_view(&self.clauses).len(),
        ensures
            s1.assigned_from(self, lit),
            self.unassigned_in_decision_heap_except(abs_lit(lit)) ==> s1.unassigned_in_decision_heap(),
            s1.assumptions_placed_kept(self),
            trail_levels(&s1.assignment).last() == 0 || exists|m: int|
                #[trigger] db_view(&self.clauses)[ci as int].lits.contains(m) && m != lit
                && level_view(&self.assignment, abs_lit(m)) == trail_levels(&s1.assignment).last(),
    {
        self.lemma_implied_assign_keeps(s1, lit, ci, level);
        lemma_decision_heap_after_assign(self, s1, lit);
        lemma_placed_after_push(self, s1);
        if level != 0 {
            let lits = db_view(&self.clauses)[ci as int].lits;
            let t = choose|t: int| 0 <= t < lits.len() && lits[t] != lit
                && level_view(&self.assignment, abs_lit(#[trigger] lits[t])) == level;
            assert(lits.contains(lits[t]));
        }
    }
}

} // verus!
