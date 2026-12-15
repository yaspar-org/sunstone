// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Lemmas for `src/internal/external_propagate.rs`.

use vstd::prelude::*;

verus! {

#[allow(unused_imports)]
use crate::internal::*;
#[allow(unused_imports)]
use crate::internal::incremental::IncrementalState;
#[allow(unused_imports)]
use crate::internal::external_propagate::*;
#[allow(unused_imports)]
use crate::internal::assignment::Assignment;
#[allow(unused_imports)]
use crate::internal::{Internal, Reason};
#[allow(unused_imports)]
use crate::incremental::ExternalPropagator;
#[allow(unused_imports)]
use crate::specs::protocol::SearchState;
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
use crate::proof::refutation::*;
#[allow(unused_imports)]
use crate::proof::trail::*;
#[allow(unused_imports)]
use crate::specs::satisfiability::*;
#[allow(unused_imports)]
use crate::internal::add_clause::*;
#[allow(unused_imports)]
use crate::internal::assignment::*;
#[allow(unused_imports)]
use crate::internal::clausedb::*;
#[allow(unused_imports)]
use crate::internal::watch::*;
#[allow(unused_imports)]
use ipasir_spec::notifications::*;
#[allow(unused_imports)]
use crate::proof::notifications::*;

/// A clause of at most one literal is in watching order.
pub(crate) proof fn lemma_short_sorted(a: &Assignment, c: Seq<i32>)
    requires
        c.len() <= 1,
        forall|k: int| 0 <= k < c.len() ==> a.known_lit(#[trigger] c[k] as int),
    ensures
        sort_for_watching_post(a, c, c),
{
}

/// Sorting the keys of `c0` (`keys0`) in place with its literals gives `c`, the literals of `c0`
/// in watching order.
pub(crate) proof fn lemma_pairs_sorted(a: &Assignment, c0: Seq<i32>, keys0: Seq<u64>, keys: Seq<u64>, c: Seq<i32>)
    requires
        keys0.len() == c0.len(),
        forall|j: int| 0 <= j < keys0.len() ==> #[trigger] keys0[j] as int == watch_key_spec(a, c0[j] as int),
        forall|j: int| 0 <= j < c0.len() ==> a.known_lit(#[trigger] c0[j] as int),
        crate::internal::msort::pairs_post(keys, c, keys0, c0),
        crate::internal::msort::keys_desc(keys),
    ensures
        sort_for_watching_post(a, c, c0),
{
    assert forall|p: int| 0 <= p < c.len() implies
        a.known_lit(#[trigger] c[p] as int) && keys[p] as int == watch_key_spec(a, c[p] as int) by {
        assert(crate::internal::msort::has_pair(keys0, c0, keys[p], c[p]));
        let j = choose|j: int| 0 <= j < keys0.len() && #[trigger] keys0[j] == keys[p] && c0[j] == c[p];
    }
    assert forall|l: int| view_clause(c).contains(l) <==> view_clause(c0).contains(l) by {
        if view_clause(c).contains(l) {
            let p = choose|p: int| 0 <= p < view_clause(c).len() && view_clause(c)[p] == l;
            assert(crate::internal::msort::has_pair(keys0, c0, keys[p], c[p]));
            let j = choose|j: int| 0 <= j < keys0.len() && #[trigger] keys0[j] == keys[p] && c0[j] == c[p];
            assert(view_clause(c0)[j] == l);
        }
        if view_clause(c0).contains(l) {
            let j = choose|j: int| 0 <= j < view_clause(c0).len() && view_clause(c0)[j] == l;
            assert(crate::internal::msort::has_pair(keys, c, keys0[j], c0[j]));
            let p = choose|p: int| 0 <= p < keys.len() && #[trigger] keys[p] == keys0[j] && c[p] == c0[j];
            assert(view_clause(c)[p] == l);
        }
    }
    assert forall|p: int, q: int| 0 <= p < q < c.len() implies
        watch_key_spec(a, #[trigger] c[p] as int) >= watch_key_spec(a, #[trigger] c[q] as int) by {
        assert(keys[p] as int == watch_key_spec(a, c[p] as int));
        assert(keys[q] as int == watch_key_spec(a, c[q] as int));
        assert(keys[p] >= keys[q]);
    }
}

/// Placing the literals of `c0` by `order`, the positions sorted by their watching-order keys
/// (`keys`), gives `c`, the literals of `c0` in watching order.
pub(crate) proof fn lemma_order_sorted(a: &Assignment, c0: Seq<i32>, keys: Seq<u64>, order: Seq<usize>, c: Seq<i32>)
    requires
        keys.len() == c0.len(),
        c0.len() <= usize::MAX,
        forall|j: int| 0 <= j < keys.len() ==> #[trigger] keys[j] as int == watch_key_spec(a, c0[j] as int),
        forall|j: int| 0 <= j < c0.len() ==> a.known_lit(#[trigger] c0[j] as int),
        crate::internal::msort::sort_post(order, keys),
        c.len() == order.len(),
        forall|k: int| 0 <= k < c.len() ==> #[trigger] c[k] == c0[order[k] as int],
    ensures
        sort_for_watching_post(a, c, c0),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    let n = c0.len() as int;
    let pos = crate::internal::msort::positions(n);
    assert forall|l: int| view_clause(c).contains(l) <==> view_clause(c0).contains(l) by {
        if view_clause(c).contains(l) {
            let k = choose|k: int| 0 <= k < view_clause(c).len() && view_clause(c)[k] == l;
            assert(view_clause(c0)[order[k] as int] == l);
        }
        if view_clause(c0).contains(l) {
            let j = choose|j: int| 0 <= j < view_clause(c0).len() && view_clause(c0)[j] == l;
            assert(pos[j] == j as usize);
            assert(pos.contains(j as usize));
            assert(pos.to_multiset().count(j as usize) > 0);
            assert(order.contains(j as usize));
            let k = choose|k: int| 0 <= k < order.len() && order[k] == j as usize;
            assert(order[k] as int == j);
            assert(c[k] == c0[j]);
            assert(view_clause(c)[k] == c[k] as int);
            assert(view_clause(c0)[j] == c0[j] as int);
        }
    }
    assert forall|k: int| 0 <= k < c.len() implies a.known_lit(#[trigger] c[k] as int) by {
        assert((order[k] as int) < n);
    }
    assert forall|p: int, q: int| 0 <= p < q < c.len() implies
        watch_key_spec(a, #[trigger] c[p] as int) >= watch_key_spec(a, #[trigger] c[q] as int) by {
        assert((order[p] as int) < n && (order[q] as int) < n);
        assert(keys[order[p] as int] >= keys[order[q] as int]);
    }
}

/// A literal with a key below `2^32` is false.
pub(crate) proof fn lemma_low_key_false(a: &Assignment, l: int)
    requires
        asg_wf(a),
        watch_key_spec(a, l) < 0x1_0000_0000,
    ensures
        trail_view(a).contains(-l),
{
    lemma_level_u32(a, abs_lit(l));
}

/// A variable assigned at the root stays assigned after backjumping to the root.
pub(crate) proof fn lemma_root_kept(a0: &Assignment, a1: &Assignment, v: int)
    requires
        asg_wf(a0),
        backjumped(a0, a1, 0),
        v > 0,
        on_trail(a0, v),
        level_view(a0, v) == 0,
    ensures
        on_trail(a1, v),
{
    let t0 = trail_view(a0);
    let t1 = trail_view(a1);
    lemma_on_trail_contains(a0, v);
    let j = choose|j: int| 0 <= j < t0.len() && (t0[j] == v || t0[j] == -v);
    assert(abs_lit(t0[j]) == v);
    assert(trail_levels(a0)[j] == level_view(a0, abs_lit(t0[j])));
    assert(t1.contains(t0[j]));
    lemma_on_trail_contains(a1, v);
}

/// `a1` is `a0` backjumped to `nl`, below the level of `lit`'s variable, which was assigned: it
/// is unassigned now.
pub(crate) proof fn lemma_unassigned_after_backjump(a0: &Assignment, a1: &Assignment, lit: int, nl: int)
    requires
        asg_wf(a0),
        backjumped(a0, a1, nl),
        trail_view(a0).contains(lit) || trail_view(a0).contains(-lit),
        level_view(a0, abs_lit(lit)) > nl,
    ensures
        !on_trail(a1, abs_lit(lit)),
{
    let t0 = trail_view(a0);
    let j = choose|j: int| 0 <= j < t0.len() && (t0[j] == lit || t0[j] == -lit);
    assert(abs_lit(t0[j]) == abs_lit(lit));
    assert(trail_levels(a0)[j] == level_view(a0, abs_lit(t0[j])));
}

/// Every trail extends itself.
pub(crate) proof fn lemma_extended_refl(a: &Assignment)
    ensures
        trail_extended(a, a),
{
}

/// Pushing a literal extends the trail.
pub(crate) proof fn lemma_pushed_extended(a0: &Assignment, a1: &Assignment)
    requires
        trail_view(a1) == trail_view(a0).push(trail_view(a1).last()),
        trail_levels(a1) == trail_levels(a0).push(trail_levels(a1).last()),
    ensures
        trail_extended(a0, a1),
{
    assert forall|k: int| 0 <= k < trail_view(a0).len() implies #[trigger] trail_view(a1)[k] == trail_view(a0)[k]
        && trail_levels(a1)[k] == trail_levels(a0)[k] by {
        assert(trail_view(a0).push(trail_view(a1).last())[k] == trail_view(a0)[k]);
        assert(trail_levels(a0).push(trail_levels(a1).last())[k] == trail_levels(a0)[k]);
    }
}

/// Moving the true literal `lit` to level 0 in place extends the trail.
pub(crate) proof fn lemma_moved_extended(a0: &Assignment, a1: &Assignment, lit: int)
    requires
        asg_wf(a0),
        trail_view(a0).contains(lit),
        exists|r: Reason| a1.moved_to_root(a0, abs_lit(lit), r),
    ensures
        trail_extended(a0, a1),
{
    let t = trail_view(a0);
    lemma_asg_facts(a0);
    let r = choose|r: Reason| a1.moved_to_root(a0, abs_lit(lit), r);
    lemma_asg_facts(a1);
    assert forall|k: int| 0 <= k < t.len() implies #[trigger] trail_view(a1)[k] == t[k]
        && (trail_levels(a1)[k] == trail_levels(a0)[k] || trail_levels(a1)[k] == 0) by {
        assert(trail_levels(a0)[k] == level_view(a0, abs_lit(t[k])));
        assert(trail_levels(a1)[k] == level_view(a1, abs_lit(trail_view(a1)[k])));
    }
}

/// `a1` is `a0` backjumped to `nl`: a literal false at a level up to `nl` stays false.
pub(crate) proof fn lemma_false_kept_after_backjump(a0: &Assignment, a1: &Assignment, nl: int, l: int)
    requires
        asg_wf(a0),
        backjumped(a0, a1, nl),
        trail_view(a0).contains(-l),
        level_view(a0, abs_lit(l)) <= nl,
    ensures
        trail_view(a1).contains(-l),
{
    let t0 = trail_view(a0);
    lemma_asg_facts(a0);
    let j = choose|j: int| 0 <= j < t0.len() && t0[j] == -l;
    assert(abs_lit(t0[j]) == abs_lit(l));
    assert(trail_levels(a0)[j] == level_view(a0, abs_lit(t0[j])));
}

/// Backjumping `a0` to `nl` keeps a clause in watching order when every literal is false: the
/// literals above `nl` come first and become unassigned, and the others keep their keys.
pub(crate) proof fn lemma_sorted_after_backjump(a0: &Assignment, a1: &Assignment, nl: int, c: Seq<i32>)
    requires
        asg_wf(a0),
        asg_wf(a1),
        backjumped(a0, a1, nl),
        watch_sorted(a0, c),
        forall|k: int| 0 <= k < c.len() ==> a0.known_lit(#[trigger] c[k] as int),
        forall|k: int| 0 <= k < c.len() ==> trail_view(a0).contains(-(#[trigger] c[k] as int)),
    ensures
        watch_sorted(a1, c),
        forall|k: int| 0 <= k < c.len() ==> a1.known_lit(#[trigger] c[k] as int),
{
    assert forall|k: int| 0 <= k < c.len() implies #[trigger] watch_key_spec(a1, c[k] as int) == if level_view(a0, abs_lit(c[k] as int)) > nl {
        0x1_0000_0000
    } else {
        watch_key_spec(a0, c[k] as int)
    } by {
        let l = c[k] as int;
        lemma_asg_facts(a0);
        lemma_asg_facts(a1);
        lemma_level_u32(a0, abs_lit(l));
        if trail_view(a0).contains(l) {
            let i = choose|i: int| 0 <= i < trail_view(a0).len() && trail_view(a0)[i] == l;
            let j = choose|j: int| 0 <= j < trail_view(a0).len() && trail_view(a0)[j] == -l;
            assert(abs_lit(trail_view(a0)[i]) == abs_lit(trail_view(a0)[j]));
        }
        if level_view(a0, abs_lit(l)) > nl {
            lemma_unassigned_after_backjump(a0, a1, l, nl);
            lemma_on_trail_contains(a1, abs_lit(l));
            if l < 0 { assert(abs_lit(l) == -l); } else { assert(abs_lit(l) == l); }
        } else {
            lemma_false_kept_after_backjump(a0, a1, nl, l);
            if trail_view(a1).contains(l) {
                let i = choose|i: int| 0 <= i < trail_view(a1).len() && trail_view(a1)[i] == l;
                let j = choose|j: int| 0 <= j < trail_view(a1).len() && trail_view(a1)[j] == -l;
                assert(abs_lit(trail_view(a1)[i]) == abs_lit(trail_view(a1)[j]));
            }
        }
    }
    assert forall|p: int, q: int| 0 <= p < q < c.len() implies
        watch_key_spec(a1, #[trigger] c[p] as int) >= watch_key_spec(a1, #[trigger] c[q] as int) by {
        assert(watch_key_spec(a0, c[p] as int) >= watch_key_spec(a0, c[q] as int));
        lemma_level_u32(a0, abs_lit(c[p] as int));
        lemma_level_u32(a0, abs_lit(c[q] as int));
    }
}

/// The inputs of `rec` begin themselves.
pub(crate) proof fn lemma_inputs_grown_refl(rec: &ProofRecorder<'_>)
    ensures
        inputs_grown_from(rec, rec),
{
    assert(originals(rec.steps()).subrange(0, originals(rec.steps()).len() as int) =~= originals(rec.steps()));
}

/// Appending one input keeps the inputs of `rec0` at the start.
pub(crate) proof fn lemma_inputs_grown_push(rec: &ProofRecorder<'_>, rec1: &ProofRecorder<'_>, rec0: &ProofRecorder<'_>, c: Clause)
    requires
        inputs_grown_from(rec1, rec0),
        originals(rec.steps()) == originals(rec1.steps()).push(c),
    ensures
        inputs_grown_from(rec, rec0),
{
    let f0 = originals(rec0.steps());
    let f1 = originals(rec1.steps());
    let f = originals(rec.steps());
    assert(f.subrange(0, f0.len() as int) =~= f1.subrange(0, f0.len() as int));
}

/// `notif_grown` is transitive.
pub(crate) proof fn lemma_notif_grown_trans(s0: &Internal, s1: &Internal, s2: &Internal)
    requires
        s1.notif_grown(s0),
        s2.notif_grown(s1),
    ensures
        s2.notif_grown(s0),
{
}

/// The notification invariant carries along a chain of steps.
pub(crate) proof fn lemma_notif_trans(s0: &Internal, s1: &Internal, s2: &Internal)
    requires
        s1.notif_kept(s0),
        s2.notif_kept(s1),
    ensures
        s2.notif_kept(s0),
{
    assert forall|notifications: Seq<Notification>| #[trigger] s0.notif_inv(notifications) implies s2.notif_inv(notifications) by {
        assert(s1.notif_inv(notifications));
    }
}

/// A step that keeps the notification invariant keeps it against a connected propagator.
pub(crate) proof fn lemma_prop_kept<P: ExternalPropagator>(s0: &Internal, s1: &Internal, p: Option<Connected<P>>)
    requires
        s0.prop_ok(p),
        s1.notif_kept(s0),
    ensures
        s1.prop_ok(p),
{
    if let Some(q) = p {
        assert(s0.notif_inv(q.notifications_received()));
        assert forall|v: int| #[trigger] q.observed().contains(v) implies s1.observed_set().contains(v) || q.queued().contains(v) by {
            if s0.observed_set().contains(v) { assert(s1.observed_set().contains(v)); }
        }
        assert forall|v: int| #[trigger] s1.observed_set().contains(v) implies q.observed().contains(v) by {
            assert(s0.observed_set().contains(v));
        }
    }
}

/// The gate carries over a step that kept the assignment and the observed variables (`s1`, from
/// `s0`).
pub(crate) proof fn lemma_model_accepted_frame<P: ExternalPropagator>(s0: &Internal, s1: &Internal, p: Option<Connected<P>>)
    requires
        s1.assignment == s0.assignment,
        s1.incremental.observed == s0.incremental.observed,
    ensures
        s0.model_accepted_by(p) ==> s1.model_accepted_by(p),
{
    assert(s1.observed_set() =~= s0.observed_set());
}

/// A step that kept the observed variables and kept or added used ones (`s1`, from `s0`) keeps
/// them (`observed_kept`).
pub(crate) proof fn lemma_observed_kept_frame(s0: &Internal, s1: &Internal)
    requires
        s1.incremental.observed == s0.incremental.observed,
        forall|v: int| #[trigger] s0.used_set().contains(v) ==> s1.used_set().contains(v),
    ensures
        s1.observed_kept(s0),
        s1.observed_set() == s0.observed_set(),
{
    assert(s1.observed_set() =~= s0.observed_set());
}

/// `notif_kept` carries over a step that changed neither the assignment, the notification state,
/// the observed variables nor the used variables (`s2`, from `s1`).
pub(crate) proof fn lemma_notif_kept_frame(s0: &Internal, s1: &Internal, s2: &Internal)
    requires
        s1.notif_kept(s0),
        s2.assignment == s1.assignment,
        s2.incremental.notified == s1.incremental.notified,
        s2.incremental.notified_level == s1.incremental.notified_level,
        s2.incremental.assigned_at_root_but_not_yet_notified == s1.incremental.assigned_at_root_but_not_yet_notified,
        s2.incremental.observed == s1.incremental.observed,
        s2.used == s1.used,
        s2.num_vars == s1.num_vars,
    ensures
        s2.notif_kept(s0),
{
    assert(s2.observed_set() =~= s1.observed_set());
    assert(s2.used_set() =~= s1.used_set());
    assert forall|n: Seq<Notification>| #[trigger] s0.notif_inv(n) implies s2.notif_inv(n) by {
        assert(s1.notif_inv(n));
    }
}

pub(crate) proof fn lemma_notif_refl(s0: &Internal)
    ensures
        s0.notif_kept(s0),
{
}

/// The first `n` keys of buffer `b`, taken as `keys`, are the watch keys of `clause`.
pub(crate) proof fn lemma_keys_taken(a: &Assignment, clause: Seq<i32>, b: Seq<u64>, keys: Seq<u64>, n: int)
    requires
        0 <= n <= b.len(),
        keys == b.subrange(0, n),
        forall|j: int| 0 <= j < n ==> #[trigger] b[j] as int == watch_key_spec(a, clause[j] as int),
    ensures
        forall|j: int| 0 <= j < n ==> #[trigger] keys[j] as int == watch_key_spec(a, clause[j] as int),
{
    assert forall|j: int| 0 <= j < n implies #[trigger] keys[j] as int == watch_key_spec(a, clause[j] as int) by {
        assert(keys[j] == b[j]);
    }
}

impl Internal {
    /// A unit clause `[lit]` whose literal is true at level 0 meets the watch invariant.
    pub(crate) proof fn lemma_unit_true_at_root(&self, ci: int, lit: int)
        requires
            asg_wf(&self.assignment),
            0 <= ci < db_view(&self.clauses).len(),
            db_view(&self.clauses)[ci].lits == seq![lit],
            trail_view(&self.assignment).contains(lit),
            level_view(&self.assignment, abs_lit(lit)) == 0,
        ensures
            clause_watch_complete(
                trail_view(&self.assignment),
                trail_levels(&self.assignment),
                level_start_view(&self.assignment),
                self.propagated as int,
                db_view(&self.clauses)[ci].lits,
            ),
    {
        let a = &self.assignment;
        let t = trail_view(a);
        lemma_asg_facts(a);
        let k = choose|k: int| 0 <= k < t.len() && t[k] == lit;
        assert(trail_levels(a)[k] == level_view(a, abs_lit(t[k])));
        assert(seq![lit].contains(t[k])) by {
            assert(seq![lit][0] == t[k]);
        }
    }

    /// A clause of two or more literals whose first literal is not false meets the watch
    /// invariant.
    pub(crate) proof fn lemma_first_not_false_complete(&self, lits: Seq<int>)
        requires
            lits.len() >= 2,
            self.propagated as int <= trail_view(&self.assignment).len(),
            !trail_view(&self.assignment).contains(-lits[0]),
        ensures
            clause_watch_complete(
                trail_view(&self.assignment),
                trail_levels(&self.assignment),
                level_start_view(&self.assignment),
                self.propagated as int,
                lits,
            ),
    {
        let t = trail_view(&self.assignment);
        assert forall|j0: int, j1: int| #![trigger t[j0], t[j1]]
            0 <= j0 < self.propagated as int && 0 <= j1 < self.propagated as int
            && t[j0] == -lits[0] && t[j1] == -lits[1]
            implies clause_true_by_position(t, trail_levels(&self.assignment), level_start_view(&self.assignment), lits, later_position(j0, j1)) by {
            assert(t.contains(-lits[0]));
        }
    }

    /// A clause of two or more literals whose first literal is true meets the watch invariant.
    pub(crate) proof fn lemma_first_true_complete(&self, lits: Seq<int>)
        requires
            asg_wf(&self.assignment),
            self.propagated as int <= trail_view(&self.assignment).len(),
            lits.len() >= 2,
            lits[0] != 0,
            trail_view(&self.assignment).contains(lits[0]),
        ensures
            clause_watch_complete(
                trail_view(&self.assignment),
                trail_levels(&self.assignment),
                level_start_view(&self.assignment),
                self.propagated as int,
                lits,
            ),
    {
        let t = trail_view(&self.assignment);
        lemma_asg_facts(&self.assignment);
        if t.contains(-lits[0]) {
            let i = choose|i: int| 0 <= i < t.len() && t[i] == lits[0];
            let j = choose|j: int| 0 <= j < t.len() && t[j] == -lits[0];
            assert(abs_lit(t[i]) == abs_lit(t[j]));
        }
        self.lemma_first_not_false_complete(lits);
    }

    /// A clause whose first two literals are false at the current level, which starts at the
    /// propagation cursor, meets the watch invariant: no position of those literals is below the
    /// cursor.
    pub(crate) proof fn lemma_conflict_ahead_of_cursor(&self, lits: Seq<int>)
        requires
            self.cdcl_invariant(),
            lits.len() >= 2,
            cur_level_view(&self.assignment) > 0,
            level_view(&self.assignment, abs_lit(lits[0])) == cur_level_view(&self.assignment),
            self.propagated as int == level_start_view(&self.assignment).last(),
        ensures
            clause_watch_complete(
                trail_view(&self.assignment),
                trail_levels(&self.assignment),
                level_start_view(&self.assignment),
                self.propagated as int,
                lits,
            ),
    {
        let a = &self.assignment;
        let t = trail_view(a);
        let lv = trail_levels(a);
        let ls = level_start_view(a);
        lemma_asg_facts(a);
        lemma_level_starts(t, trail_reasons(a), lv, ls, db_view(&self.clauses));
        assert forall|j0: int, j1: int| #![trigger t[j0], t[j1]]
            0 <= j0 < self.propagated as int && 0 <= j1 < self.propagated as int
            && t[j0] == -lits[0] && t[j1] == -lits[1]
            implies clause_true_by_position(t, lv, ls, lits, later_position(j0, j1)) by {
            assert(abs_lit(t[j0]) == abs_lit(lits[0]));
            assert(lv[j0] == level_view(a, abs_lit(t[j0])));
            assert(ls[lv[j0] - 1] <= j0);
        }
    }

    /// Adding the external clause `ci` (`s1`: recorded and watched on its first two literals) and
    /// acting on it (`s2`) keeps the watches complete, unless the outcome is a clause falsified at
    /// the root.
    pub(crate) proof fn lemma_external_complete(&self, s1: &Internal, s2: &Internal, ci: int, outcome: ExternalPropOutcome)
        requires
            self.cdcl_invariant(),
            self.watches_complete(),
            s2.cdcl_invariant(),
            ci == db_view(&self.clauses).len(),
            db_view(&s1.clauses).len() == ci + 1,
            forall|c: int| 0 <= c < ci ==> #[trigger] db_view(&s1.clauses)[c] == db_view(&self.clauses)[c],
            s1.assignment == self.assignment,
            s1.propagated == self.propagated,
            s1.watches@.len() == self.watches@.len(),
            forall|x: int, c: int| 2 <= x < s1.watches@.len() ==>
                #[trigger] watch_count(watch_lists(s1.watches@)[x], c)
                    == watch_count(watch_lists(self.watches@)[x], c)
                    + if c == ci && db_view(&s1.clauses)[ci].lits.len() >= 2 {
                        occ2(db_view(&s1.clauses)[ci].lits, lit_of_index(x))
                    } else { 0 },
            s2.clauses == s1.clauses,
            s2.watches == s1.watches,
            s2.propagated == s1.propagated,
            level_start_view(&s2.assignment) == level_start_view(&s1.assignment),
            trail_extended(&s1.assignment, &s2.assignment),
            s2.external_clause_complete(ci, outcome),
            !(outcome is FalsifiedClause && cur_level_view(&s2.assignment) == 0),
        ensures
            s2.watches_complete(),
    {
        reveal(watch_complete);
        let a = &self.assignment;
        let a4 = &s2.assignment;
        let t = trail_view(a);
        let lv = trail_levels(a);
        let t4 = trail_view(a4);
        let lv4 = trail_levels(a4);
        let ls = level_start_view(a);
        let p = self.propagated as int;
        let db = db_view(&self.clauses);
        let db4 = db_view(&s2.clauses);
        lemma_asg_facts(a);
        lemma_asg_facts(a4);
        assert forall|c: int| 0 <= c < db4.len() && !(#[trigger] db4[c]).deleted implies
            clause_watch_complete(t4, lv4, ls, p, db4[c].lits) by {
            if c < ci {
                assert(db4[c] == db[c]);
                let lits_c = db[c].lits;
                assert(clause_watch_complete(t, lv, ls, p, lits_c));
                if lits_c.len() < 2 {
                    let k = choose|k: int| 0 <= k < t.len() && #[trigger] lits_c.contains(t[k]) && lv[k] == 0;
                    assert(t4[k] == t[k]);
                } else {
                    assert forall|j0: int, j1: int| #![trigger t4[j0], t4[j1]]
                        0 <= j0 < p && 0 <= j1 < p && t4[j0] == -lits_c[0] && t4[j1] == -lits_c[1]
                        implies clause_true_by_position(t4, lv4, ls, lits_c, later_position(j0, j1)) by {
                        let j = later_position(j0, j1);
                        assert(t4[j0] == t[j0] && t4[j1] == t[j1]);
                        assert(clause_true_by_position(t, lv, ls, lits_c, j));
                        let k = choose|k: int| 0 <= k < t.len() && #[trigger] lits_c.contains(t[k]) && (lv[k] == 0 || ls[lv[k] - 1] <= j);
                        assert(t4[k] == t[k]);
                    }
                }
            }
        }
        let ws = watch_lists(self.watches@);
        let ws4 = watch_lists(s2.watches@);
        assert forall|x: int, c: int| 2 <= x < ws4.len() && 0 <= c < db4.len() && !(#[trigger] db4[c]).deleted
            && db4[c].lits.len() >= 2 implies occ2(db4[c].lits, lit_of_index(x)) <= #[trigger] watch_count(ws4[x], c) by {
            if c < ci {
                assert(db4[c] == db[c]);
                assert(occ2(db[c].lits, lit_of_index(x)) <= watch_count(ws[x], c));
            }
        }
    }

    /// An assigned variable is at a level up to the current one.
    pub(crate) proof fn lemma_false_level_open(&self, l: int)
        requires
            self.cdcl_invariant(),
            trail_view(&self.assignment).contains(-l),
        ensures
            level_view(&self.assignment, abs_lit(l)) <= cur_level_view(&self.assignment),
    {
        let a = &self.assignment;
        let t = trail_view(a);
        lemma_asg_facts(a);
        let j = choose|j: int| 0 <= j < t.len() && t[j] == -l;
        assert(abs_lit(t[j]) == abs_lit(l));
        assert(trail_levels(a)[j] == level_view(a, abs_lit(t[j])));
    }

    /// Moving the propagation cursor back to the start of the current level (`s1`) keeps the
    /// invariant, and keeps the watches complete.
    pub(crate) proof fn lemma_cursor_to_level_start(&self, s1: &Internal)
        requires
            self.cdcl_invariant(),
            cur_level_view(&self.assignment) > 0,
            *s1 == (Internal { propagated: s1.propagated, ..*self }),
            s1.propagated as int == level_start_view(&self.assignment).last(),
        ensures
            s1.cdcl_invariant(),
            self.watches_complete() ==> s1.watches_complete(),
    {
        let a = &self.assignment;
        lemma_asg_facts(a);
        if self.watches_complete() {
            reveal(watch_complete);
            let db = db_view(&self.clauses);
            let t = trail_view(a);
            let lv = trail_levels(a);
            let ls = level_start_view(a);
            assert forall|c: int| 0 <= c < db.len() && !(#[trigger] db[c]).deleted implies
                clause_watch_complete(t, lv, ls, s1.propagated as int, db[c].lits) by {
                assert(clause_watch_complete(t, lv, ls, self.propagated as int, db[c].lits));
            }
        }
    }

    /// The literals of an input clause are literals of the solver's variables, once they fit.
    pub(crate) proof fn lemma_input_in_range(&self, lits: Seq<i32>)
        requires
            self.parts_ok(),
            lits_wf(lits),
            forall|k: int| 0 <= k < lits.len() ==> abs_lit(#[trigger] lits[k] as int) <= self.num_vars,
        ensures
            forall|k: int| 0 <= k < lits.len() ==> self.assignment.known_lit(#[trigger] lits[k] as int),
            forall|k: int| 0 <= k < lits.len() ==> lit_ok(#[trigger] lits[k] as int, self.num_vars as int),
    {
    }

    /// Adding a clause and watching it (`s1`) keeps the assignment, so a clause in watching order
    /// stays so.
    pub(crate) proof fn lemma_sorted_kept(&self, s1: &Internal, c: Seq<i32>)
        requires
            s1.assignment == self.assignment,
            watch_sorted(&self.assignment, c),
        ensures
            watch_sorted(&s1.assignment, c),
    {
    }

    /// The literals of clause `ci` (`clause`) are literals of the solver's variables.
    pub(crate) proof fn lemma_react_lits(&self, ci: int, clause: Seq<i32>)
        requires
            self.react_pre(ci, clause),
        ensures
            forall|k: int| 0 <= k < clause.len() ==> lit_ok(#[trigger] clause[k] as int, self.num_vars as int),
            forall|k: int| 0 <= k < clause.len() ==> self.assignment.known_lit(#[trigger] clause[k] as int),
    {
        assert forall|k: int| 0 <= k < clause.len() implies lit_ok(#[trigger] clause[k] as int, self.num_vars as int) by {
            assert(view_clause(clause)[k] == clause[k] as int);
            assert(db_view(&self.clauses)[ci].lits.contains(clause[k] as int));
        }
    }

    /// When the first literal of clause `ci` (`clause`, in watching order) is false, or the clause
    /// is empty, every literal is false.
    pub(crate) proof fn lemma_all_false_sorted(&self, ci: int, clause: Seq<i32>)
        requires
            self.react_pre(ci, clause),
            clause.len() == 0 || trail_view(&self.assignment).contains(-(clause[0] as int)),
        ensures
            conflict_wf(trail_view(&self.assignment), db_view(&self.clauses), ci),
    {
        let a = &self.assignment;
        let t = trail_view(a);
        lemma_asg_facts(a);
        assert forall|l: int| db_view(&self.clauses)[ci].lits.contains(l) implies
            exists|j: int| 0 <= j < t.len() && #[trigger] t[j] == -l by {
            let k = choose|k: int| 0 <= k < clause.len() && view_clause(clause)[k] == l;
            assert(view_clause(clause)[k] == clause[k] as int);
            if k > 0 {
                assert(watch_key_spec(a, clause[0] as int) >= watch_key_spec(a, clause[k] as int));
            }
            self.lemma_false_key(clause[0] as int);
            lemma_low_key_false(a, l);
        }
    }

    /// A false literal has a key below `2^32`.
    pub(crate) proof fn lemma_false_key(&self, l: int)
        requires
            self.parts_ok(),
            l != 0,
            trail_view(&self.assignment).contains(-l),
        ensures
            watch_key_spec(&self.assignment, l) < 0x1_0000_0000,
    {
        let a = &self.assignment;
        let t = trail_view(a);
        lemma_asg_facts(a);
        lemma_level_u32(a, abs_lit(l));
        let j = choose|j: int| 0 <= j < t.len() && t[j] == -l;
        if t.contains(l) {
            let i = choose|i: int| 0 <= i < t.len() && t[i] == l;
            assert(i != j);
            assert(abs_lit(t[i]) == abs_lit(t[j]));
        }
    }

    /// The unit clause `ci` (`clause`) implies its literal.
    pub(crate) proof fn lemma_unit_implies(&self, ci: int, clause: Seq<i32>)
        requires
            self.parts_ok(),
            0 <= ci < db_view(&self.clauses).len(),
            !db_view(&self.clauses)[ci].deleted,
            db_view(&self.clauses)[ci].lits == view_clause(clause),
            clause.len() == 1,
        ensures
            self.implied_by(clause[0] as int, ci),
    {
        let lits = db_view(&self.clauses)[ci].lits;
        assert(lits[0] == clause[0] as int);
        assert(lits.contains(clause[0] as int));
    }

    /// When the first literal of clause `ci` (`clause`, in watching order) is unassigned and the
    /// second is false, the clause implies the first.
    pub(crate) proof fn lemma_first_implied(&self, ci: int, clause: Seq<i32>)
        requires
            self.react_pre(ci, clause),
            clause.len() >= 2,
            !on_trail(&self.assignment, abs_lit(clause[0] as int)),
            trail_view(&self.assignment).contains(-(clause[1] as int)),
        ensures
            self.implied_by(clause[0] as int, ci),
    {
        let a = &self.assignment;
        let lits = db_view(&self.clauses)[ci].lits;
        let first = clause[0] as int;
        lemma_asg_facts(a);
        assert(lits[0] == first);
        assert(lits.contains(first));
        self.lemma_false_key(clause[1] as int);
        assert forall|m: int| #[trigger] lits.contains(m) && m != first implies trail_view(a).contains(-m) by {
            let k = choose|k: int| 0 <= k < lits.len() && lits[k] == m;
            assert(lits[k] == clause[k] as int);
            assert(k != 0);
            if k > 1 {
                assert(watch_key_spec(a, clause[1] as int) >= watch_key_spec(a, clause[k] as int));
            }
            lemma_low_key_false(a, m);
        }
    }

    /// Moving the true literal `lit` to level 0 with the unit clause `ci` as its reason (`s1`)
    /// keeps the invariant and the rest of the search.
    pub(crate) proof fn lemma_moved_inv(&self, s1: &Internal, lit: int, cu: usize)
        requires
            self.cdcl_invariant(),
            cu < db_view(&self.clauses).len(),
            !db_view(&self.clauses)[cu as int].deleted,
            db_view(&self.clauses)[cu as int].lits == seq![lit],
            trail_view(&self.assignment).contains(lit),
            *s1 == (Internal { assignment: s1.assignment, ..*self }),
            s1.assignment.moved_to_root(&self.assignment, abs_lit(lit), Reason::Clause(cu)),
        ensures
            s1.react_post(self, ExternalPropOutcome::Ok),
    {
        let ci = cu as int;
        let a0 = &self.assignment;
        let a1 = &s1.assignment;
        let t = trail_view(a0);
        lemma_asg_facts(a0);
        let i = choose|i: int| 0 <= i < t.len() && t[i] == lit;
        assert forall|k: int| 0 <= k < t.len() implies
            #[trigger] trail_reasons(a1)[k] == trail_reasons(a0).update(i, ci)[k]
            && trail_levels(a1)[k] == trail_levels(a0).update(i, 0)[k] by {
            if k != i {
                assert(abs_lit(t[k]) != abs_lit(t[i]));
            }
        }
        assert(trail_reasons(a1) =~= trail_reasons(a0).update(i, ci));
        assert(trail_levels(a1) =~= trail_levels(a0).update(i, 0));
        assert(db_view(&self.clauses)[ci].lits.contains(lit)) by {
            assert(seq![lit][0] == lit);
        }
        lemma_trail_inv_relevel(t, trail_reasons(a0), trail_levels(a0), level_start_view(a0), db_view(&self.clauses), i, ci);
        assert forall|v: int| #[trigger] on_trail(a1, v) == on_trail(a0, v) by {
            crate::internal::assignment::lemma_on_trail_same(a0, a1, v);
        }
    }

    /// A propagator call (`q1`, from `q0`) that only appended to the queue, observed only what it
    /// queued and kept what it observed, with the solver's observed variables kept (`s1`, from
    /// `self`), keeps `observed_matches_propagator`.
    pub(crate) proof fn lemma_obs_kept<P: ExternalPropagator>(&self, s1: &Internal, q0: Connected<P>, q1: Connected<P>)
        requires
            self.observed_matches_propagator(q0),
            s1.observed_grew(self),
            self.observed_grew(s1),
            q0.queued().is_prefix_of(q1.queued()),
            forall|v: int| #[trigger] q1.observed().contains(v) ==> q0.observed().contains(v) || q1.queued().contains(v),
            forall|v: int| #[trigger] q0.observed().contains(v) ==> q1.observed().contains(v),
        ensures
            s1.observed_matches_propagator(q1),
    {
        assert forall|v: int| #[trigger] q1.observed().contains(v) implies s1.observed_set().contains(v) || q1.queued().contains(v) by {
            if q0.observed().contains(v) && !self.observed_set().contains(v) {
                let i = choose|i: int| 0 <= i < q0.queued().len() && q0.queued()[i] == v;
                assert(q1.queued().subrange(0, q0.queued().len() as int)[i] == q1.queued()[i]);
            }
        }
    }

    /// With nothing queued, a model `m` that assigns every variable the solver observes assigns
    /// every variable the propagator `q` observes.
    pub(crate) proof fn lemma_quiet_covers<P: ExternalPropagator>(&self, q: Connected<P>, m: Seq<i32>)
        requires
            self.observed_matches_propagator(q),
            q.queued().len() == 0,
            forall|v: int| #[trigger] self.observed_set().contains(v)
                ==> exists|k: int| 0 <= k < m.len() && var_of(m[k] as int) == v,
        ensures
            forall|v: int| #[trigger] q.observed().contains(v)
                ==> exists|k: int| 0 <= k < m.len() && var_of(#[trigger] m[k] as int) == v,
    {
        assert forall|v: int| #[trigger] q.observed().contains(v)
            implies exists|k: int| 0 <= k < m.len() && var_of(#[trigger] m[k] as int) == v by {
            assert(!q.queued().contains(v));
            assert(self.observed_set().contains(v));
        }
    }

    /// A step that keeps the observed variables (`s1`, from `self`) keeps `observed_matches_propagator`.
    pub(crate) proof fn lemma_obs_frame<P: ExternalPropagator>(&self, s1: &Internal, q: Connected<P>)
        requires
            self.observed_matches_propagator(q),
            s1.notif_kept(self),
        ensures
            s1.observed_matches_propagator(q),
    {
    }

    /// Clearing the observed variables (`s1`, from `self`) keeps the search invariant and observes
    /// nothing.
    pub(crate) proof fn lemma_observed_cleared(&self, s1: &Internal)
        requires
            self.cdcl_invariant(),
            *s1 == (Internal {
                incremental: IncrementalState { observed: s1.incremental.observed, ..self.incremental },
                ..*self
            }),
            s1.incremental.observed@.len() == self.incremental.observed@.len(),
            forall|v: int| 0 <= v < s1.incremental.observed@.len() ==> !#[trigger] s1.incremental.observed@[v],
        ensures
            s1.cdcl_invariant(),
            s1.preserved_from(self),
            s1.observed_set() == ISet::<int>::empty(),
            s1.observed_used(),
            self.watches_complete() ==> s1.watches_complete(),
    {
        assert(s1.observed_set() =~= ISet::<int>::empty());
    }

    /// An observed variable is one of the solver's.
    pub(crate) proof fn lemma_observed_in_range(&self, v: int)
        requires
            self.cdcl_invariant(),
            self.observed_set().contains(v),
        ensures
            v <= self.num_vars,
    {
    }

    /// Marking a variable observed (`s1`) changes nothing else the search relies on.
    pub(crate) proof fn lemma_observe_marked(&self, s1: &Internal)
        requires
            self.cdcl_invariant(),
            *s1 == (Internal { incremental: s1.incremental, ..*self }),
            s1.incremental.observed@.len() == self.incremental.observed@.len(),
            s1.incremental.next_assumption == self.incremental.next_assumption,
        ensures
            s1.preserved_from(self),
    {
        self.lemma_preserved_refl();
    }

    /// Notifying (`s1`) changes nothing else the search relies on.
    pub(crate) proof fn lemma_notified_kept(&self, s1: &Internal)
        requires
            self.cdcl_invariant(),
            s1.notified_from(self),
        ensures
            s1.preserved_from(self),
    {
        self.lemma_preserved_refl();
    }

    /// A round of external propagation starts with nothing changed.
    pub(crate) proof fn lemma_external_round_start(&self, rec: &ProofRecorder<'_>)
        requires
            self.cdcl_invariant(),
            self.watches_complete_unless_refuted(),
            self.proof_consistent(rec),
        ensures
            self.external_round_inv(self, rec, rec),
    {
        assert(originals(rec.steps()).subrange(0, originals(rec.steps()).len() as int) =~= originals(rec.steps()));
    }

    /// Observing variables (`s1`) during a round keeps the round going.
    pub(crate) proof fn lemma_round_observed(&self, s1: &Internal, rec: &ProofRecorder<'_>, s0: &Internal, rec0: &ProofRecorder<'_>)
        requires
            self.external_round_inv(s0, rec, rec0),
            s1.preserved_from(self),
        ensures
            s1.external_round_inv(s0, rec, rec0),
    {
        lemma_placed_trans(s0, self, s1);
    }

    /// Adding an external clause (`s1`, recording it in `rec` since `rec1`) during a round keeps
    /// the round going.
    pub(crate) proof fn lemma_round_added(
        &self,
        s1: &Internal,
        rec1: &ProofRecorder<'_>,
        rec: &ProofRecorder<'_>,
        s0: &Internal,
        rec0: &ProofRecorder<'_>,
        lits: Seq<i32>,
        outcome: ExternalPropOutcome,
    )
        requires
            self.external_round_inv(s0, rec1, rec0),
            s1.cdcl_invariant(),
            s1.watches_complete_unless_refuted()
                || outcome is FalsifiedClause && cur_level_view(&s1.assignment) == 0,
            s1.proof_consistent(rec),
            input_recorded_from(rec, rec1, view_clause(lits)),
            s1.root_conflict == self.root_conflict,
            s1.num_vars >= self.num_vars,
            s1.assumptions_placed_kept(self),
            outcome matches ExternalPropOutcome::FalsifiedClause(c) ==>
                conflict_wf(trail_view(&s1.assignment), db_view(&s1.clauses), c as int),
        ensures
            s1.external_round_post(s0, rec, rec0, outcome),
            outcome is Ok ==> s1.external_round_inv(s0, rec, rec0),
    {
        lemma_placed_trans(s0, self, s1);
        lemma_inputs_grown_push(rec, rec1, rec0, view_clause(lits));
    }

    /// The notification state unchanged, as far as the invariant looks, keeps it.
    pub(crate) proof fn lemma_notif_frame(&self, s1: &Internal)
        requires
            s1.notif_frame(self),
        ensures
            s1.notif_kept(self),
    {
        let t0 = trail_view(&self.assignment);
        let t1 = trail_view(&s1.assignment);
        assert forall|notifications: Seq<Notification>| #[trigger] self.notif_inv(notifications) implies s1.notif_inv(notifications) by {
            let vl = view_levels(notifications);
            let ls = level_start_view(&s1.assignment);
            assert forall|k: int, i: int| 0 <= k <= ls.len() && 0 <= i < vl[k].len()
                implies s1.view_lit_ok(#[trigger] vl[k][i], k) by {
                assert(self.view_lit_ok(vl[k][i], k));
                let p = choose|p: int| 0 <= p < self.incremental.notified && #[trigger] t0[p] == vl[k][i] as int
                    && in_level(ls, p, k) && self.observed_lit(vl[k][i] as int);
                assert(t1[p] == t0[p]);
                assert(s1.observed_lit(t0[p]) == self.observed_lit(t0[p]));
            }
            assert forall|p: int| 0 <= p < s1.incremental.notified && s1.observed_lit(#[trigger] t1[p])
                implies s1.position_notified(vl, p) by {
                assert(t1[p] == t0[p]);
                assert(s1.observed_lit(t0[p]) == self.observed_lit(t0[p]));
                assert(self.position_notified(vl, p));
            }
            let q = s1.incremental.assigned_at_root_but_not_yet_notified@;
            assert forall|i: int| 0 <= i < q.len() implies s1.queued_ok(vl, #[trigger] q[i]) by {
                assert(self.queued_ok(vl, q[i]));
                let p = choose|p: int| 0 <= p < self.incremental.notified && #[trigger] t0[p] == q[i] as int;
                assert(t1[p] == t0[p]);
                assert(s1.observed_lit(t0[p]) == self.observed_lit(t0[p]));
            }
        }
    }

    /// Backjumping to `nl`, which keeps the trail before `start` and moves the notified position
    /// back to it, keeps the invariant: the view's levels up to `nl` lie before `start`.
    pub(crate) proof fn lemma_notif_backjump(&self, s1: &Internal, nl: int, start: int)
        requires
            asg_wf(&self.assignment),
            asg_wf(&s1.assignment),
            0 <= nl,
            level_start_view(&self.assignment).len() > nl ==> {
                &&& level_start_view(&s1.assignment) == level_start_view(&self.assignment).take(nl)
                &&& start == level_start_view(&self.assignment)[nl]
            },
            level_start_view(&self.assignment).len() <= nl ==> {
                &&& level_start_view(&s1.assignment) == level_start_view(&self.assignment)
                &&& start == trail_view(&self.assignment).len()
            },
            start <= trail_view(&s1.assignment).len(),
            forall|p: int| 0 <= p < start ==> #[trigger] trail_view(&s1.assignment)[p] == trail_view(&self.assignment)[p],
            s1.incremental.notified as int == if self.incremental.notified as int <= start { self.incremental.notified as int } else { start },
            s1.incremental.notified_level == self.incremental.notified_level,
            s1.incremental.assigned_at_root_but_not_yet_notified == self.incremental.assigned_at_root_but_not_yet_notified,
            s1.incremental.observed == self.incremental.observed,
            forall|v: int| #[trigger] self.used_set().contains(v) ==> s1.used_set().contains(v),
        ensures
            s1.notif_kept(self),
    {
        assert(s1.observed_set() =~= self.observed_set());
        let t0 = trail_view(&self.assignment);
        let t1 = trail_view(&s1.assignment);
        let ls0 = level_start_view(&self.assignment);
        let ls1 = level_start_view(&s1.assignment);
        lemma_asg_facts(&self.assignment);
        lemma_starts_sorted(&self.assignment);
        assert forall|notifications: Seq<Notification>| #[trigger] self.notif_inv(notifications) implies s1.notif_inv(notifications) by {
            let vl = view_levels(notifications);
            let n0 = self.incremental.notified as int;
            let n1 = s1.incremental.notified as int;
            if ls0.len() > nl {
                if nl >= 1 {
                    assert(ls1[nl - 1] == ls0[nl - 1]);
                    assert(ls0[ls0.len() - 1] <= n0);
                }
            }
            assert forall|k: int, i: int| 0 <= k <= ls1.len() && 0 <= i < vl[k].len()
                implies s1.view_lit_ok(#[trigger] vl[k][i], k) by {
                assert(self.view_lit_ok(vl[k][i], k));
                let p = choose|p: int| 0 <= p < n0 && #[trigger] t0[p] == vl[k][i] as int
                    && in_level(ls0, p, k) && self.observed_lit(vl[k][i] as int);
                if ls0.len() > nl {
                    assert(k <= nl);
                    if k < nl {
                        assert(p < ls0[k]);
                        assert(ls0[k] <= ls0[nl]);
                    }
                    assert(p < start);
                    assert(in_level(ls1, p, k));
                }
                assert(t1[p] == t0[p]);
            }
            assert forall|p: int| 0 <= p < n1 && s1.observed_lit(#[trigger] t1[p])
                implies s1.position_notified(vl, p) by {
                assert(t1[p] == t0[p]);
                assert(self.observed_lit(t0[p]));
                assert(self.position_notified(vl, p));
                let l = t0[p] as i32;
                if !self.incremental.assigned_at_root_but_not_yet_notified@.contains(l) {
                    let k = choose|k: int| in_level(ls0, p, k) && #[trigger] vl[k].contains(l);
                    if ls0.len() > nl {
                        if k > nl {
                            assert(ls0[k - 1] <= p);
                            assert(ls0[nl] <= ls0[k - 1]);
                        }
                        assert(in_level(ls1, p, k));
                    }
                }
            }
            let q = s1.incremental.assigned_at_root_but_not_yet_notified@;
            assert forall|i: int| 0 <= i < q.len() implies s1.queued_ok(vl, #[trigger] q[i]) by {
                assert(self.queued_ok(vl, q[i]));
                assert(ls0.len() == 0);
                let p = choose|p: int| 0 <= p < n0 && #[trigger] t0[p] == q[i] as int;
                assert(start == t0.len());
                assert(t1[p] == t0[p]);
            }
        }
    }

    /// Growing the variables (new ones unobserved) keeps the invariant.
    /// Observing `v` (`s1`), which was not observed, keeps the invariant when each trail literal of
    /// `v` before the notified position is queued. The queue stays, or gets one such literal `l`
    /// at the root (`pushed`).
    pub(crate) proof fn lemma_notif_observe(&self, s1: &Internal, v: int, pushed: bool, l: i32)
        requires
            self.parts_ok(),
            s1.assignment == self.assignment,
            s1.incremental.notified == self.incremental.notified,
            s1.incremental.notified_level == self.incremental.notified_level,
            0 <= v < self.incremental.observed@.len(),
            !self.incremental.observed@[v],
            s1.incremental.observed@ == self.incremental.observed@.update(v, true),
            pushed ==> {
                &&& abs_lit(l as int) == v
                &&& exists|p: int| 0 <= p < self.incremental.notified && p < trail_view(&self.assignment).len()
                    && #[trigger] trail_view(&self.assignment)[p] == l as int
                &&& level_start_view(&self.assignment).len() == 0
                &&& s1.incremental.assigned_at_root_but_not_yet_notified@
                    == self.incremental.assigned_at_root_but_not_yet_notified@.push(l)
            },
            !pushed ==> s1.incremental.assigned_at_root_but_not_yet_notified@
                == self.incremental.assigned_at_root_but_not_yet_notified@,
            forall|p: int| 0 <= p < self.incremental.notified && p < trail_view(&self.assignment).len()
                && abs_lit(#[trigger] trail_view(&self.assignment)[p]) == v
                ==> s1.incremental.assigned_at_root_but_not_yet_notified@.contains(trail_view(&self.assignment)[p] as i32),
            forall|v: int| #[trigger] self.used_set().contains(v) ==> s1.used_set().contains(v),
            s1.used_set().contains(v),
        ensures
            s1.notif_grown(self),
    {
        assert(s1.observed_set() =~= self.observed_set().insert(v));
        let t = trail_view(&self.assignment);
        let ls = level_start_view(&self.assignment);
        let q0 = self.incremental.assigned_at_root_but_not_yet_notified@;
        let q1 = s1.incremental.assigned_at_root_but_not_yet_notified@;
        let n = self.incremental.notified as int;
        lemma_asg_facts(&self.assignment);
        assert forall|x: int| 0 <= abs_lit(x) < self.incremental.observed@.len() && #[trigger] self.observed_lit(x)
            implies s1.observed_lit(x) by {}
        assert forall|notifications: Seq<Notification>| #[trigger] self.notif_inv(notifications) implies s1.notif_inv(notifications) by {
            let vl = view_levels(notifications);
            assert forall|k: int, i: int| 0 <= k <= ls.len() && 0 <= i < vl[k].len()
                implies s1.view_lit_ok(#[trigger] vl[k][i], k) by {
                assert(self.view_lit_ok(vl[k][i], k));
                let p = choose|p: int| 0 <= p < n && #[trigger] t[p] == vl[k][i] as int
                    && in_level(ls, p, k) && self.observed_lit(vl[k][i] as int);
                assert(s1.observed_lit(t[p]));
            }
            assert forall|p: int| 0 <= p < n && s1.observed_lit(#[trigger] t[p]) implies s1.position_notified(vl, p) by {
                if abs_lit(t[p]) != v {
                    assert(self.observed_lit(t[p]));
                    assert(self.position_notified(vl, p));
                    let x = t[p] as i32;
                    if q0.contains(x) {
                        let i = choose|i: int| 0 <= i < q0.len() && q0[i] == x;
                        assert(q1[i] == x);
                    }
                }
            }
            if pushed {
                assert(!q0.contains(l)) by {
                    if q0.contains(l) {
                        let i = choose|i: int| 0 <= i < q0.len() && q0[i] == l;
                        assert(self.queued_ok(vl, q0[i]));
                    }
                }
                assert forall|i: int, j: int| 0 <= i < j < q1.len() implies q1[i] != q1[j] by {
                    if j == q0.len() {
                        assert(q0.contains(q1[i]));
                    }
                }
            }
            assert forall|i: int| 0 <= i < q1.len() implies s1.queued_ok(vl, #[trigger] q1[i]) by {
                if i < q0.len() {
                    assert(q1[i] == q0[i]);
                    assert(self.queued_ok(vl, q0[i]));
                    let p = choose|p: int| 0 <= p < n && #[trigger] t[p] == q0[i] as int;
                    assert(s1.observed_lit(t[p]));
                } else {
                    assert(q1[i] == l);
                    let p = choose|p: int| 0 <= p < n && p < t.len() && #[trigger] t[p] == l as int;
                    assert forall|k: int| 0 <= k <= ls.len() implies !(#[trigger] vl[k]).contains(l) by {
                        if vl[k].contains(l) {
                            let m = choose|m: int| 0 <= m < vl[k].len() && vl[k][m] == l;
                            assert(self.view_lit_ok(vl[k][m], k));
                        }
                    }
                }
            }
        }
    }

    /// Observing `v`, fixed at the root with true literal `lit` (`s1`), and queueing `lit` when it is
    /// before the notified position (`queue`), keeps the invariant.
    pub(crate) proof fn lemma_root_observe(&self, s1: &Internal, v: int, lit: i32, queue: bool)
        requires
            self.parts_ok(),
            cur_level_view(&self.assignment) == 0,
            1 <= v < self.incremental.observed@.len(),
            !self.incremental.observed@[v],
            lit as int == v || lit as int == -v,
            trail_view(&self.assignment).contains(lit as int),
            queue <==> exists|j: int| 0 <= j < self.incremental.notified && j < trail_view(&self.assignment).len()
                && #[trigger] trail_view(&self.assignment)[j] == lit as int,
            s1.assignment == self.assignment,
            s1.incremental.notified == self.incremental.notified,
            s1.incremental.notified_level == self.incremental.notified_level,
            s1.incremental.observed@ == self.incremental.observed@.update(v, true),
            s1.incremental.assigned_at_root_but_not_yet_notified@ == if queue {
                self.incremental.assigned_at_root_but_not_yet_notified@.push(lit)
            } else {
                self.incremental.assigned_at_root_but_not_yet_notified@
            },
            forall|v: int| #[trigger] self.used_set().contains(v) ==> s1.used_set().contains(v),
            s1.used_set().contains(v),
        ensures
            s1.notif_grown(self),
    {
        let t = trail_view(&self.assignment);
        lemma_asg_facts(&self.assignment);
        let p0 = choose|p: int| 0 <= p < t.len() && t[p] == lit as int;
        assert forall|p: int| 0 <= p < self.incremental.notified && p < t.len() && abs_lit(#[trigger] t[p]) == v
            implies s1.incremental.assigned_at_root_but_not_yet_notified@.contains(t[p] as i32) by {
            assert(abs_lit(t[p]) == abs_lit(t[p0]));
            assert(p == p0);
            let q0 = self.incremental.assigned_at_root_but_not_yet_notified@;
            assert(s1.incremental.assigned_at_root_but_not_yet_notified@[q0.len() as int] == lit);
        }
        self.lemma_notif_observe(s1, v, queue, lit);
    }

    /// Backtracking the view to the current level (`s1`, which only lowers the notified level to
    /// it) keeps the invariant against what was told plus the backtrack.
    pub(crate) proof fn lemma_notif_backtrack(&self, s1: &Internal, notifications: Seq<Notification>)
        requires
            asg_wf(&self.assignment),
            self.notif_inv(notifications),
            level_start_view(&self.assignment).len() < self.incremental.notified_level,
            s1.assignment == self.assignment,
            s1.incremental == (IncrementalState {
                notified_level: level_start_view(&self.assignment).len() as u32,
                ..self.incremental
            }),
        ensures
            0 <= level_start_view(&self.assignment).len() < view_levels(notifications).len() - 1,
            s1.notif_inv(notifications.push(Notification::Backtrack { level: level_start_view(&self.assignment).len() as int })),
    {
        let ls = level_start_view(&self.assignment);
        let c = ls.len() as int;
        let vl = view_levels(notifications);
        let x = Notification::Backtrack { level: c };
        lemma_view_push(notifications, x);
        let vl1 = view_levels(notifications.push(x));
        assert(vl1 == vl.take(c + 1));
        assert forall|k: int, i: int| 0 <= k <= c && 0 <= i < vl1[k].len() implies s1.view_lit_ok(#[trigger] vl1[k][i], k) by {
            assert(vl1[k] == vl[k]);
            assert(self.view_lit_ok(vl[k][i], k));
        }
        assert forall|p: int| 0 <= p < s1.incremental.notified && s1.observed_lit(#[trigger] trail_view(&s1.assignment)[p])
            implies s1.position_notified(vl1, p) by {
            assert(self.position_notified(vl, p));
            let l = trail_view(&self.assignment)[p] as i32;
            if !self.incremental.assigned_at_root_but_not_yet_notified@.contains(l) {
                let k = choose|k: int| in_level(ls, p, k) && #[trigger] vl[k].contains(l);
                assert(vl1[k] == vl[k]);
            }
        }
        let q = self.incremental.assigned_at_root_but_not_yet_notified@;
        assert forall|i: int| 0 <= i < q.len() implies s1.queued_ok(vl1, #[trigger] q[i]) by {
            assert(self.queued_ok(vl, q[i]));
            assert forall|k: int| 0 <= k <= c implies !(#[trigger] vl1[k]).contains(q[i]) by {
                assert(vl1[k] == vl[k]);
            }
        }
    }

    /// With the view at the current level (`self`, before the queue was taken), `assigned` (the
    /// queue, then trail literals from the notified position on, all distinct) can be notified.
    pub(crate) proof fn lemma_assignment_ok(&self, notifications: Seq<Notification>, assigned: Seq<i32>)
        requires
            asg_wf(&self.assignment),
            self.notif_inv(notifications),
            self.incremental.notified_level == level_start_view(&self.assignment).len(),
            self.assigned_ok(assigned, trail_view(&self.assignment).len() as int),
        ensures
            lits_unassigned(notifications, assigned),
    {
        let t = trail_view(&self.assignment);
        let ls = level_start_view(&self.assignment);
        let vl = view_levels(notifications);
        let q = self.incremental.assigned_at_root_but_not_yet_notified@;
        let n0 = self.incremental.notified as int;
        lemma_asg_facts(&self.assignment);
        assert forall|j: int| 0 <= j < assigned.len() implies t.contains(#[trigger] assigned[j] as int) by {
            if j < q.len() {
                assert(self.queued_ok(vl, q[j]));
                let p = choose|p: int| 0 <= p < n0 && #[trigger] t[p] == q[j] as int;
                assert(t[p] == assigned[j] as int);
            } else {
                assert(self.observed_in(assigned[j], n0, t.len() as int));
                let p = choose|p: int| n0 <= p < t.len() && #[trigger] t[p] == assigned[j] as int && self.observed_lit(assigned[j] as int);
            }
        }
        assert forall|i: int| 0 <= i < assigned.len() implies #[trigger] assigned[i] != 0 && assigned[i] != i32::MIN by {
            assert(t.contains(assigned[i] as int));
            let p = choose|p: int| 0 <= p < t.len() && #[trigger] t[p] == assigned[i] as int;
        }
        assert forall|i: int| 0 <= i < assigned.len() implies !var_notified(notifications, abs_i32(#[trigger] assigned[i])) by {
            let a = assigned[i];
            if var_notified(notifications, abs_i32(a)) {
                let l2 = choose|l2: i32| #[trigger] lit_notified(notifications, l2) && var_of(l2 as int) == var_of(a as int);
                let k = choose|k: int| 0 <= k < vl.len() && #[trigger] vl[k].contains(l2);
                let m = choose|m: int| 0 <= m < vl[k].len() && vl[k][m] == l2;
                assert(self.view_lit_ok(vl[k][m], k));
                let p2 = choose|p2: int| 0 <= p2 < n0 && #[trigger] t[p2] == l2 as int
                    && in_level(ls, p2, k) && self.observed_lit(l2 as int);
                assert(t.contains(assigned[i] as int));
                let p = choose|p: int| 0 <= p < t.len() && #[trigger] t[p] == a as int;
                assert(abs_lit(t[p]) == abs_lit(t[p2]));
                if i < q.len() {
                    assert(self.queued_ok(vl, q[i]));
                    assert(q[i] == a);
                } else {
                    assert(self.observed_in(assigned[i], n0, t.len() as int));
                    let p3 = choose|p3: int| n0 <= p3 < t.len() && #[trigger] t[p3] == assigned[i] as int
                        && self.observed_lit(assigned[i] as int);
                    assert(abs_lit(t[p3]) == abs_lit(t[p2]));
                }
            }
        }
        assert forall|i: int, j: int| 0 <= i < j < assigned.len() implies abs_i32(#[trigger] assigned[i]) != abs_i32(#[trigger] assigned[j]) by {
            assert(t.contains(assigned[i] as int));
            assert(t.contains(assigned[j] as int));
            let pi = choose|p: int| 0 <= p < t.len() && #[trigger] t[p] == assigned[i] as int;
            let pj = choose|p: int| 0 <= p < t.len() && #[trigger] t[p] == assigned[j] as int;
            if abs_i32(assigned[i]) == abs_i32(assigned[j]) {
                assert(abs_lit(t[pi]) == abs_lit(t[pj]));
            }
        }
    }

    /// The observed trail literal at `k` is not yet in `assigned`.
    pub(crate) proof fn lemma_assigned_fresh(&self, assigned: Seq<i32>, k: int)
        requires
            asg_wf(&self.assignment),
            self.notif_inv_q(),
            self.assigned_ok(assigned, k),
            k < trail_view(&self.assignment).len(),
        ensures
            !assigned.contains(trail_view(&self.assignment)[k] as i32),
    {
        let t = trail_view(&self.assignment);
        let q = self.incremental.assigned_at_root_but_not_yet_notified@;
        lemma_asg_facts(&self.assignment);
        if assigned.contains(t[k] as i32) {
            let j = choose|j: int| 0 <= j < assigned.len() && assigned[j] == t[k] as i32;
            if j < q.len() {
                assert(self.before_notified(q[j]));
                let p = choose|p: int| 0 <= p < self.incremental.notified && #[trigger] t[p] == q[j] as int;
                assert(abs_lit(t[p]) == abs_lit(t[k]));
            } else {
                assert(self.observed_in(assigned[j], self.incremental.notified as int, k));
                let p = choose|p: int| self.incremental.notified <= p < k
                    && #[trigger] t[p] == assigned[j] as int && self.observed_lit(assigned[j] as int);
                assert(abs_lit(t[p]) == abs_lit(t[k]));
            }
        }
    }

    /// Pushing the observed trail literal at `k` keeps `assigned_ok`, one position on.
    pub(crate) proof fn lemma_assigned_push(&self, a0: Seq<i32>, a1: Seq<i32>, k: int)
        requires
            asg_wf(&self.assignment),
            self.assigned_ok(a0, k),
            k < trail_view(&self.assignment).len(),
            self.observed_lit(trail_view(&self.assignment)[k]),
            !a0.contains(trail_view(&self.assignment)[k] as i32),
            a1 == a0.push(trail_view(&self.assignment)[k] as i32),
            i32::MIN < trail_view(&self.assignment)[k] <= i32::MAX,
        ensures
            self.assigned_ok(a1, k + 1),
    {
        let t = trail_view(&self.assignment);
        let q = self.incremental.assigned_at_root_but_not_yet_notified@;
        assert forall|j: int| q.len() <= j < a1.len() implies self.observed_in(#[trigger] a1[j], self.incremental.notified as int, k + 1) by {
            if j < a0.len() {
                assert(a1[j] == a0[j]);
                assert(self.observed_in(a0[j], self.incremental.notified as int, k));
                let p = choose|p: int| self.incremental.notified <= p < k
                    && #[trigger] t[p] == a0[j] as int && self.observed_lit(a0[j] as int);
                assert(t[p] == a1[j] as int);
            } else {
                assert(t[k] == a1[j] as int);
            }
        }
        assert forall|p: int| self.incremental.notified <= p < k + 1 && self.observed_lit(#[trigger] t[p]) implies a1.contains(t[p] as i32) by {
            if p < k {
                let j = choose|j: int| 0 <= j < a0.len() && a0[j] == t[p] as i32;
                assert(a1[j] == a0[j]);
            } else {
                assert(a1[a0.len() as int] == t[p] as i32);
            }
        }
        assert forall|i: int, j: int| 0 <= i < j < a1.len() implies a1[i] != a1[j] by {
            if j == a0.len() {
                assert(a0.contains(a0[i]));
            } else {
                assert(a1[i] == a0[i] && a1[j] == a0[j]);
            }
        }
    }

    /// Skipping the unobserved trail literal at `k` keeps `assigned_ok`, one position on.
    pub(crate) proof fn lemma_assigned_skip(&self, a: Seq<i32>, k: int)
        requires
            self.assigned_ok(a, k),
            k < trail_view(&self.assignment).len(),
            !self.observed_lit(trail_view(&self.assignment)[k]),
        ensures
            self.assigned_ok(a, k + 1),
    {
        let t = trail_view(&self.assignment);
        let n0 = self.incremental.notified as int;
        assert forall|j: int| self.incremental.assigned_at_root_but_not_yet_notified@.len() <= j < a.len()
            implies self.observed_in(#[trigger] a[j], n0, k + 1) by {
            assert(self.observed_in(a[j], n0, k));
            let p = choose|p: int| n0 <= p < k && #[trigger] t[p] == a[j] as int && self.observed_lit(a[j] as int);
            assert(t[p] == a[j] as int);
        }
        assert forall|p: int| n0 <= p < k + 1 && self.observed_lit(#[trigger] t[p])
            implies a.contains(t[p] as i32) by {
            assert(p != k);
        }
    }

    /// Notifying `assigned` (see `assigned_ok`) at the current level, from `self` (before the queue
    /// was taken) to `s1` (notified up to the end of the trail, queue empty), puts it in the view.
    pub(crate) proof fn lemma_notif_assigned(&self, s1: &Internal, notifications: Seq<Notification>, assigned: Seq<i32>)
        requires
            asg_wf(&self.assignment),
            self.notif_inv(notifications),
            self.incremental.notified_level == level_start_view(&self.assignment).len(),
            self.assigned_ok(assigned, trail_view(&self.assignment).len() as int),
            s1.assignment == self.assignment,
            s1.incremental.notified == trail_view(&self.assignment).len(),
            s1.incremental.notified_level == self.incremental.notified_level,
            s1.incremental.observed == self.incremental.observed,
            s1.incremental.assigned_at_root_but_not_yet_notified@.len() == 0,
        ensures
            s1.view_inv(view_levels(notifications).update(
                level_start_view(&self.assignment).len() as int,
                view_levels(notifications)[level_start_view(&self.assignment).len() as int] + assigned,
            )),
    {
        let t = trail_view(&self.assignment);
        let ls = level_start_view(&self.assignment);
        let c = ls.len() as int;
        let vl = view_levels(notifications);
        let vl2 = vl.update(c, vl[c] + assigned);
        let q = self.incremental.assigned_at_root_but_not_yet_notified@;
        let n0 = self.incremental.notified as int;
        lemma_asg_facts(&self.assignment);
        assert forall|k: int, i: int| 0 <= k <= c && 0 <= i < vl2[k].len() implies s1.view_lit_ok(#[trigger] vl2[k][i], k) by {
            if k < c || i < vl[c].len() {
                assert(vl2[k][i] == vl[k][i]);
                assert(self.view_lit_ok(vl[k][i], k));
            } else {
                let j = i - vl[c].len();
                assert(vl2[k][i] == assigned[j]);
                if j < q.len() {
                    assert(self.queued_ok(vl, q[j]));
                    assert(c == 0);
                } else {
                    assert(self.observed_in(assigned[j], n0, t.len() as int));
                    let p = choose|p: int| n0 <= p < t.len() && #[trigger] t[p] == assigned[j] as int && self.observed_lit(assigned[j] as int);
                    assert(in_level(ls, p, c));
                }
            }
        }
        assert forall|p: int| 0 <= p < t.len() && s1.observed_lit(#[trigger] t[p]) implies s1.position_notified(vl2, p) by {
            let l = t[p] as i32;
            if p < n0 {
                assert(self.position_notified(vl, p));
                if q.contains(l) {
                    let j = choose|j: int| 0 <= j < q.len() && q[j] == l;
                    assert(assigned[j] == l);
                    assert(c == 0);
                    assert(vl2[c][vl[c].len() + j] == l);
                    assert(vl2[c].contains(l));
                    assert(in_level(ls, p, c));
                } else {
                    let k = choose|k: int| in_level(ls, p, k) && #[trigger] vl[k].contains(l);
                    let m = choose|m: int| 0 <= m < vl[k].len() && vl[k][m] == l;
                    assert(vl2[k][m] == l);
                    assert(vl2[k].contains(l));
                }
            } else {
                assert(assigned.contains(l));
                let j = choose|j: int| 0 <= j < assigned.len() && assigned[j] == l;
                assert(vl2[c][vl[c].len() + j] == l);
                assert(vl2[c].contains(l));
                assert(in_level(ls, p, c));
            }
        }
    }

    /// Opening a level (`s1`) right after notifying everything keeps the invariant against what
    /// was told plus the new level.
    pub(crate) proof fn lemma_notif_new_level(&self, s1: &Internal, notifications: Seq<Notification>)
        requires
            asg_wf(&self.assignment),
            self.notif_inv(notifications),
            !self.notifications_pending_spec(),
            self.incremental.notified_level == level_start_view(&self.assignment).len(),
            trail_view(&s1.assignment) == trail_view(&self.assignment),
            level_start_view(&s1.assignment)
                == level_start_view(&self.assignment).push(trail_view(&self.assignment).len() as int),
            s1.incremental == (IncrementalState {
                notified_level: s1.incremental.notified_level,
                ..self.incremental
            }),
            s1.incremental.notified_level == self.incremental.notified_level + 1,
        ensures
            s1.notif_inv(notifications.push(Notification::NewLevel)),
    {
        let t = trail_view(&self.assignment);
        let ls = level_start_view(&self.assignment);
        let ls2 = level_start_view(&s1.assignment);
        let c = ls.len() as int;
        let vl = view_levels(notifications);
        lemma_asg_facts(&self.assignment);
        lemma_view_push(notifications, Notification::NewLevel);
        let vl2 = view_levels(notifications.push(Notification::NewLevel));
        assert(vl2 == vl.push(Seq::<i32>::empty()));
        assert forall|p: int, k: int| 0 <= p < t.len() && #[trigger] in_level(ls, p, k) implies in_level(ls2, p, k) by {
            if k < c {
                assert(ls2[k] == ls[k]);
            }
            if k >= 1 {
                assert(ls2[k - 1] == ls[k - 1]);
            }
        }
        assert forall|k: int, i: int| 0 <= k <= c + 1 && 0 <= i < vl2[k].len() implies s1.view_lit_ok(#[trigger] vl2[k][i], k) by {
            assert(vl2[k] == vl[k]);
            assert(self.view_lit_ok(vl[k][i], k));
            let p = choose|p: int| 0 <= p < self.incremental.notified && #[trigger] t[p] == vl[k][i] as int
                && in_level(ls, p, k) && self.observed_lit(vl[k][i] as int);
            assert(in_level(ls2, p, k));
        }
        assert forall|p: int| 0 <= p < t.len() && s1.observed_lit(#[trigger] t[p]) implies s1.position_notified(vl2, p) by {
            assert(self.position_notified(vl, p));
            let l = t[p] as i32;
            let k = choose|k: int| in_level(ls, p, k) && #[trigger] vl[k].contains(l);
            assert(in_level(ls2, p, k));
            assert(vl2[k] == vl[k]);
        }
    }

    /// At the root, with nothing notified, the invariant holds for a propagator told nothing.
    pub(crate) proof fn lemma_notif_fresh(&self)
        requires
            asg_wf(&self.assignment),
            cur_level_view(&self.assignment) == 0,
            self.incremental.notified == 0,
            self.incremental.notified_level == 0,
            self.incremental.assigned_at_root_but_not_yet_notified@.len() == 0,
        ensures
            self.notif_inv(Seq::<Notification>::empty()),
    {
        lemma_asg_facts(&self.assignment);
        assert(view_levels(Seq::<Notification>::empty()) == seq![Seq::<i32>::empty()]);
    }

    /// Looking at the observed variable `v`: its true literal, if any, is appended.
    pub(crate) proof fn lemma_observed_model_step(&self, m0: Seq<i32>, m1: Seq<i32>, v: int)
        requires
            self.parts_ok(),
            self.observed_model_inv(m0, v),
            v <= self.num_vars,
            v < 0x8000_0000,
            self.incremental.observed@[v],
            trail_view(&self.assignment).contains(v) ==> m1 == m0.push(v as i32),
            trail_view(&self.assignment).contains(-v) ==> m1 == m0.push(-v as i32),
            !trail_view(&self.assignment).contains(v) && !trail_view(&self.assignment).contains(-v) ==> m1 == m0,
        ensures
            self.observed_model_inv(m1, v + 1),
    {
        let t = trail_view(&self.assignment);
        lemma_asg_facts(&self.assignment);
        if t.contains(v) && t.contains(-v) {
            let i = choose|i: int| 0 <= i < t.len() && t[i] == v;
            let j = choose|j: int| 0 <= j < t.len() && t[j] == -v;
            assert(abs_lit(t[i]) == abs_lit(t[j]));
        }
        assert forall|l: i32| #[trigger] m1.contains(l) <==> (self.observed_true(l) && abs_i32(l) < v + 1) by {
            if abs_i32(l) == v {
                assert(l as int == v || l as int == -v);
                if m0.contains(l) {
                    let i = choose|i: int| 0 <= i < m0.len() && m0[i] == l;
                }
                if m1.contains(l) && !m0.contains(l) {
                    let i = choose|i: int| 0 <= i < m1.len() && m1[i] == l;
                    assert(i == m0.len());
                }
                if self.observed_true(l) {
                    assert(m1[m0.len() as int] == l);
                }
            } else {
                if m1.contains(l) {
                    let i = choose|i: int| 0 <= i < m1.len() && m1[i] == l;
                    if i < m0.len() {
                        assert(m0[i] == l);
                    }
                }
                if m0.contains(l) {
                    let i = choose|i: int| 0 <= i < m0.len() && m0[i] == l;
                    assert(m1[i] == l);
                }
            }
        }
    }

    /// Skipping the unobserved variable `v` keeps the model.
    pub(crate) proof fn lemma_observed_model_skip(&self, m: Seq<i32>, v: int)
        requires
            self.observed_model_inv(m, v),
            v <= self.num_vars,
            0 <= v < self.incremental.observed@.len(),
            !self.incremental.observed@[v],
        ensures
            self.observed_model_inv(m, v + 1),
    {
        assert forall|l: i32| #[trigger] m.contains(l) <==> (self.observed_true(l) && abs_i32(l) < v + 1) by {
            if abs_i32(l) == v {
                assert(abs_lit(l as int) == v);
                if m.contains(l) {
                    let i = choose|i: int| 0 <= i < m.len() && m[i] == l;
                }
            }
        }
    }

    /// Past the last variable, the model holds every true observed literal.
    pub(crate) proof fn lemma_observed_model_done(&self, m: Seq<i32>)
        requires
            self.parts_ok(),
            self.observed_model_inv(m, self.num_vars + 1),
        ensures
            forall|l: i32| #[trigger] m.contains(l) <==> self.observed_true(l),
    {
        let t = trail_view(&self.assignment);
        lemma_asg_facts(&self.assignment);
        assert forall|l: i32| #[trigger] self.observed_true(l) implies abs_i32(l) < self.num_vars + 1 by {
            let p = choose|p: int| 0 <= p < t.len() && t[p] == l as int;
            assert(abs_lit(t[p]) < num_vars_view(&self.assignment));
        }
    }

    /// With nothing left to notify, the true observed literals are exactly the notified ones.
    pub(crate) proof fn lemma_model_view(&self, notifications: Seq<Notification>)
        requires
            asg_wf(&self.assignment),
            self.notif_inv(notifications),
            !self.notifications_pending_spec(),
        ensures
            forall|l: i32| #[trigger] self.observed_true(l) <==> lit_notified(notifications, l),
    {
        let t = trail_view(&self.assignment);
        let ls = level_start_view(&self.assignment);
        let vl = view_levels(notifications);
        lemma_asg_facts(&self.assignment);
        assert forall|l: i32| #[trigger] self.observed_true(l) <==> lit_notified(notifications, l) by {
            if self.observed_true(l) {
                let p = choose|p: int| 0 <= p < t.len() && t[p] == l as int;
                assert(self.observed_lit(t[p]));
                assert(self.position_notified(vl, p));
                assert(t[p] as i32 == l);
                let k = choose|k: int| in_level(ls, p, k) && #[trigger] vl[k].contains(l);
            }
            if lit_notified(notifications, l) {
                let k = choose|k: int| 0 <= k < vl.len() && #[trigger] vl[k].contains(l);
                let m = choose|m: int| 0 <= m < vl[k].len() && vl[k][m] == l;
                assert(self.view_lit_ok(vl[k][m], k));
                let p = choose|p: int| 0 <= p < self.incremental.notified && #[trigger] t[p] == l as int
                    && in_level(ls, p, k) && self.observed_lit(l as int);
            }
        }
    }

    pub(crate) proof fn lemma_notif_vars(&self, s1: &Internal)
        requires
            self.parts_ok(),
            trail_view(&s1.assignment) == trail_view(&self.assignment),
            level_start_view(&s1.assignment) == level_start_view(&self.assignment),
            s1.incremental.notified == self.incremental.notified,
            s1.incremental.notified_level == self.incremental.notified_level,
            s1.incremental.assigned_at_root_but_not_yet_notified == self.incremental.assigned_at_root_but_not_yet_notified,
            s1.incremental.observed@.len() >= self.incremental.observed@.len(),
            forall|v: int| 0 <= v < self.incremental.observed@.len() ==>
                #[trigger] s1.incremental.observed@[v] == self.incremental.observed@[v],
            forall|v: int| #[trigger] self.used_set().contains(v) ==> s1.used_set().contains(v),
            self.observed_grew(s1),
        ensures
            s1.notif_kept(self),
    {
        let t = trail_view(&self.assignment);
        lemma_asg_facts(&self.assignment);
        assert forall|notifications: Seq<Notification>| #[trigger] self.notif_inv(notifications) implies s1.notif_inv(notifications) by {
            let vl = view_levels(notifications);
            let ls = level_start_view(&s1.assignment);
            assert forall|k: int, i: int| 0 <= k <= ls.len() && 0 <= i < vl[k].len()
                implies s1.view_lit_ok(#[trigger] vl[k][i], k) by {
                assert(self.view_lit_ok(vl[k][i], k));
                let p = choose|p: int| 0 <= p < self.incremental.notified && #[trigger] t[p] == vl[k][i] as int
                    && in_level(ls, p, k) && self.observed_lit(vl[k][i] as int);
                assert(abs_lit(t[p]) < num_vars_view(&self.assignment));
            }
            assert forall|p: int| 0 <= p < s1.incremental.notified && s1.observed_lit(#[trigger] t[p])
                implies s1.position_notified(vl, p) by {
                assert(abs_lit(t[p]) < num_vars_view(&self.assignment));
                assert(self.observed_lit(t[p]));
                assert(self.position_notified(vl, p));
            }
            let q = s1.incremental.assigned_at_root_but_not_yet_notified@;
            assert forall|i: int| 0 <= i < q.len() implies s1.queued_ok(vl, #[trigger] q[i]) by {
                assert(self.queued_ok(vl, q[i]));
                let p = choose|p: int| 0 <= p < self.incremental.notified && #[trigger] t[p] == q[i] as int;
                assert(abs_lit(t[p]) < num_vars_view(&self.assignment));
            }
        }
    }

    /// `init_variables(var)` (`s_init`, from `self`) then `mark_used(var)` (`s1`) start
    /// `add_observed_var(var)`.
    pub(crate) proof fn lemma_observe_prepared(&self, s_init: &Internal, s1: &Internal, var: int)
        requires
            self.cdcl_invariant(),
            1 <= var < 0x8000_0000,
            s_init.init_variables_post(self, var),
            s_init.incremental.assumptions == self.incremental.assumptions,
            self.watches_complete() ==> s_init.watches_complete(),
            s_init.notif_grown(self),
            s_init.observed_set() == self.observed_set(),
            s1.cdcl_invariant(),
            *s1 == (Internal { used: s1.used, order: s1.order, ..*s_init }),
            s1.used_set() == s_init.used_set().insert(var),
            s1.preserved_from(s_init),
            s_init.watches_complete() ==> s1.watches_complete(),
        ensures
            s1.observe_started(self, var),
    {
        self.lemma_init_kept(s_init, var);
        assert forall|v: int| #[trigger] on_trail(&s_init.assignment, v) implies on_trail(&self.assignment, v) by {
            crate::internal::assignment::lemma_on_trail_same(&self.assignment, &s_init.assignment, v);
        }
        crate::internal::search::lemma_preserved_trans(self, s_init, s1);
        assert forall|n: Seq<Notification>| #[trigger] s_init.notif_inv(n) implies s1.notif_inv(n) by {}
    }

    /// `var` was already observed: `add_observed_var(var)` is done.
    pub(crate) proof fn lemma_observe_already(&self, s0: &Internal, var: int)
        requires
            self.observe_started(s0, var),
            self.incremental.observed@[var],
        ensures
            self.observe_post(s0, var),
    {
        assert(self.observed_set() =~= s0.observed_set().insert(var));
    }

    /// Observing the unassigned variable `var` (`s1`, from `self`) finishes `add_observed_var`.
    pub(crate) proof fn lemma_observe_unassigned(&self, s1: &Internal, s0: &Internal, var: int)
        requires
            self.observe_started(s0, var),
            !self.incremental.observed@[var],
            !on_trail(&self.assignment, var),
            *s1 == (Internal { incremental: IncrementalState { observed: s1.incremental.observed, ..self.incremental }, ..*self }),
            s1.incremental.observed@ == self.incremental.observed@.update(var, true),
        ensures
            s1.observe_post(s0, var),
    {
        assert forall|v: int| #[trigger] s0.observed_set().contains(v) implies s1.observed_set().contains(v) by {
            assert(self.observed_set().contains(v));
        }
        self.lemma_observe_marked(s1);
        crate::internal::search::lemma_preserved_trans(s0, self, s1);
        lemma_asg_facts(&self.assignment);
        assert(self.used_set().contains(var));
        assert(s1.is_used(var));
        self.lemma_notif_observe(s1, var, false, 0);
        lemma_notif_grown_trans(s0, self, s1);
        assert(s1.observed_set() =~= s0.observed_set().insert(var));
        assert(s1.preserved_from(s0));
        assert(s1.notif_grown(s0));
        assert(s1.assigned_shrank(s0));
        assert(s0.watches_complete() ==> s1.watches_complete());
        assert(s1.same_trail_unless_backjumped(s0));
        assert(s1.observed_grew(s0));
        assert(s1.observed_set().contains(var));
        assert(s1.used_set() == s0.used_set().insert(var));
        assert(s1.incremental.assumptions == s0.incremental.assumptions);
    }

    /// An assigned variable is at a level up to the current one.
    pub(crate) proof fn lemma_assigned_level_open(&self, var: int)
        requires
            self.cdcl_invariant(),
            1 <= var <= self.num_vars,
            on_trail(&self.assignment, var),
        ensures
            level_view(&self.assignment, var) <= cur_level_view(&self.assignment),
    {
        lemma_asg_facts(&self.assignment);
        lemma_on_trail_contains(&self.assignment, var);
        if trail_view(&self.assignment).contains(var) {
            self.lemma_false_level_open(-var);
        } else {
            self.lemma_false_level_open(var);
        }
    }

    /// Observing `var`, assigned at `level > 0`, by backjumping below that level (`s1`) and then
    /// marking it (`s2`) finishes `add_observed_var`.
    pub(crate) proof fn lemma_observe_above_root(&self, s1: &Internal, s2: &Internal, s0: &Internal, var: int, level: int)
        requires
            self.observe_started(s0, var),
            !self.incremental.observed@[var],
            on_trail(&self.assignment, var),
            level == level_view(&self.assignment, var),
            0 < level <= cur_level_view(&self.assignment),
            s1.backjumped_from(self, level - 1),
            s1.incremental.assumptions == self.incremental.assumptions,
            self.watches_complete() ==> s1.watches_complete(),
            s1.assumptions_placed_kept(self),
            s1.incremental.observed == self.incremental.observed,
            s1.notif_grown(self),
            *s2 == (Internal { incremental: IncrementalState { observed: s2.incremental.observed, ..s1.incremental }, ..*s1 }),
            s2.incremental.observed@ == s1.incremental.observed@.update(var, true),
        ensures
            s2.observe_post(s0, var),
    {
        assert forall|v: int| #[trigger] on_trail(&s2.assignment, v) implies on_trail(&s0.assignment, v) by {
            crate::internal::assignment::lemma_backjump_shrank(&self.assignment, &s1.assignment, level - 1, v);
        }
        assert forall|v: int| #[trigger] s0.observed_set().contains(v) implies s2.observed_set().contains(v) by {
            assert(self.observed_set().contains(v));
        }
        self.lemma_backjump_kept(s1, level - 1);
        s1.lemma_observe_marked(s2);
        crate::internal::search::lemma_preserved_trans(self, s1, s2);
        crate::internal::search::lemma_preserved_trans(s0, self, s2);
        lemma_asg_facts(&self.assignment);
        lemma_asg_facts(&s1.assignment);
        lemma_on_trail_contains(&self.assignment, var);
        lemma_unassigned_after_backjump(&self.assignment, &s1.assignment, var, level - 1);
        s1.lemma_notif_observe(s2, var, false, 0);
        lemma_notif_grown_trans(self, s1, s2);
        lemma_notif_grown_trans(s0, self, s2);
        assert(s1.observed_set() == self.observed_set());
        assert(s2.observed_set() =~= s0.observed_set().insert(var));
        assert(s2.preserved_from(s0));
        assert(s2.notif_grown(s0));
        assert(s2.assigned_shrank(s0));
        assert(s0.watches_complete() ==> s2.watches_complete());
        assert(s2.same_trail_unless_backjumped(s0));
        assert(s2.observed_grew(s0));
        assert(s2.used_set() == s0.used_set().insert(var));
    }

    /// Observing `var`, fixed at the root, after backjumping to the root (`s1`) and marking it,
    /// queueing its literal `lit` when the notifications already passed it (`queue`, `s2`),
    /// finishes `add_observed_var`.
    pub(crate) proof fn lemma_observe_at_root(&self, s1: &Internal, s2: &Internal, s0: &Internal, var: int, lit: i32, queue: bool)
        requires
            self.observe_started(s0, var),
            !self.incremental.observed@[var],
            on_trail(&self.assignment, var),
            level_view(&self.assignment, var) == 0,
            cur_level_view(&self.assignment) > 0 ==> {
                &&& s1.backjumped_from(self, 0)
                &&& s1.incremental.assumptions == self.incremental.assumptions
                &&& (self.watches_complete() ==> s1.watches_complete())
                &&& s1.assumptions_placed_kept(self)
                &&& s1.incremental.observed == self.incremental.observed
                &&& s1.notif_grown(self)
            },
            cur_level_view(&self.assignment) <= 0 ==> *s1 == *self,
            lit as int == (if trail_view(&s1.assignment).contains(var) { var } else { -var }),
            queue <==> exists|j: int| 0 <= j < s1.incremental.notified && j < trail_view(&s1.assignment).len()
                && #[trigger] trail_view(&s1.assignment)[j] == lit as int,
            s2.assignment == s1.assignment,
            s2.incremental.observed@ == s1.incremental.observed@.update(var, true),
            s2.incremental.assigned_at_root_but_not_yet_notified@ == if queue {
                s1.incremental.assigned_at_root_but_not_yet_notified@.push(lit)
            } else {
                s1.incremental.assigned_at_root_but_not_yet_notified@
            },
            *s2 == (Internal { incremental: IncrementalState {
                observed: s2.incremental.observed,
                assigned_at_root_but_not_yet_notified: s2.incremental.assigned_at_root_but_not_yet_notified,
                ..s1.incremental
            }, ..*s1 }),
        ensures
            s2.observe_post(s0, var),
    {
        lemma_asg_facts(&self.assignment);
        lemma_asg_facts(&s1.assignment);
        assert forall|v: int| #[trigger] on_trail(&s1.assignment, v) implies on_trail(&self.assignment, v) by {
            if cur_level_view(&self.assignment) > 0 {
                crate::internal::assignment::lemma_backjump_shrank(&self.assignment, &s1.assignment, 0, v);
            } else {
                assert(s1.assignment == self.assignment);
            }
        }
        assert(s1.observed_set() =~= self.observed_set()) by {
            if cur_level_view(&self.assignment) <= 0 {
                assert(s1.incremental == self.incremental);
            }
        }
        if cur_level_view(&self.assignment) > 0 {
            self.lemma_backjump_kept(s1, 0);
            lemma_asg_facts(&self.assignment);
            lemma_root_kept(&self.assignment, &s1.assignment, var);
        } else {
            self.lemma_preserved_refl();
            lemma_notif_refl(self);
        }
        assert forall|v: int| #[trigger] on_trail(&s2.assignment, v) implies on_trail(&s0.assignment, v) by {
            assert(on_trail(&s1.assignment, v));
            assert(on_trail(&self.assignment, v));
        }
        assert forall|v: int| #[trigger] s0.observed_set().contains(v) implies s2.observed_set().contains(v) by {
            assert(self.observed_set().contains(v));
        }
        s1.lemma_observe_marked(s2);
        crate::internal::search::lemma_preserved_trans(self, s1, s2);
        crate::internal::search::lemma_preserved_trans(s0, self, s2);
        lemma_on_trail_contains(&s1.assignment, var);
        assert(trail_view(&s1.assignment).contains(lit as int));
        s1.lemma_root_observe(s2, var, lit, queue);
        lemma_notif_grown_trans(self, s1, s2);
        lemma_notif_grown_trans(s0, self, s2);
        assert(s1.observed_set() == self.observed_set());
        assert(s2.observed_set() =~= s0.observed_set().insert(var));
        assert(s2.preserved_from(s0));
        assert(s2.notif_grown(s0));
        assert(s2.assigned_shrank(s0));
        assert(s0.watches_complete() ==> s2.watches_complete());
        assert(s2.same_trail_unless_backjumped(s0));
        assert(s2.observed_grew(s0));
        assert(s2.used_set() == s0.used_set().insert(var));
    }

    /// What `react_to_external` starts from (`self`, with clause `ci` and its literals `clause`):
    /// the literals are known literals of the solver's variables and are the clause's literals,
    /// and nothing changed yet.
    pub(crate) proof fn lemma_react_start(&self, ci: int, clause: Seq<i32>)
        requires
            self.react_pre(ci, clause),
        ensures
            forall|k: int| 0 <= k < clause.len() ==> lit_ok(#[trigger] clause[k] as int, self.num_vars as int),
            forall|k: int| 0 <= k < clause.len() ==> self.assignment.known_lit(#[trigger] clause[k] as int),
            forall|k: int| 0 <= k < clause.len() ==> #[trigger] db_view(&self.clauses)[ci].lits[k] == clause[k] as int,
            self.notif_kept(self),
            trail_extended(&self.assignment, &self.assignment),
    {
        self.lemma_react_lits(ci, clause);
        lemma_notif_refl(self);
        lemma_extended_refl(&self.assignment);
        let lits = db_view(&self.clauses)[ci].lits;
        assert forall|k: int| 0 <= k < clause.len() implies #[trigger] lits[k] == clause[k] as int by {}
    }

    /// Moving the true literal of the unit external clause `ci` (`clause`) to level 0 (`s1`, from
    /// `self`) keeps the invariant and the notifications, and extends the trail.
    pub(crate) proof fn lemma_unit_moved(&self, s1: &Internal, ci: usize, clause: Seq<i32>)
        requires
            self.react_pre(ci as int, clause),
            clause.len() == 1,
            trail_view(&self.assignment).contains(clause[0] as int),
            *s1 == (Internal { assignment: s1.assignment, ..*self }),
            s1.assignment.moved_to_root(&self.assignment, abs_lit(clause[0] as int), Reason::Clause(ci)),
        ensures
            s1.react_post(self, ExternalPropOutcome::Ok),
            s1.notif_kept(self),
            trail_extended(&self.assignment, &s1.assignment),
    {
        let lit = clause[0];
        assert(view_clause(clause) =~= seq![lit as int]);
        self.lemma_moved_inv(s1, lit as int, ci);
        self.lemma_notif_frame(s1);
        lemma_moved_extended(&self.assignment, &s1.assignment, lit as int);
    }

    /// Assigning the literal of the unit external clause `ci` (`clause`) at level 0 (`s1`, from
    /// `self`) keeps the notifications, extends the trail, and makes the clause meet the watch
    /// invariant.
    pub(crate) proof fn lemma_unit_assigned(&self, s1: &Internal, ci: usize, clause: Seq<i32>)
        requires
            self.react_pre(ci as int, clause),
            clause.len() == 1,
            s1.assigned_from(self, clause[0] as int),
            trail_levels(&s1.assignment).last() == 0 || exists|m: int|
                #[trigger] db_view(&self.clauses)[ci as int].lits.contains(m) && m != clause[0]
                && level_view(&self.assignment, abs_lit(m)) == trail_levels(&s1.assignment).last(),
        ensures
            s1.notif_kept(self),
            trail_extended(&self.assignment, &s1.assignment),
            clause_watch_complete(
                trail_view(&s1.assignment),
                trail_levels(&s1.assignment),
                level_start_view(&s1.assignment),
                s1.propagated as int,
                db_view(&s1.clauses)[ci as int].lits,
            ),
    {
        let lit = clause[0];
        let lits = db_view(&self.clauses)[ci as int].lits;
        self.lemma_notif_frame(s1);
        lemma_pushed_extended(&self.assignment, &s1.assignment);
        assert(lits =~= seq![lit as int]);
        lemma_asg_facts(&s1.assignment);
        assert(trail_levels(&s1.assignment).last() == 0) by {
            if trail_levels(&s1.assignment).last() != 0 {
                let m = choose|m: int| #[trigger] db_view(&self.clauses)[ci as int].lits.contains(m) && m != lit
                    && level_view(&self.assignment, abs_lit(m)) == trail_levels(&s1.assignment).last();
                let k = choose|k: int| 0 <= k < lits.len() && lits[k] == m;
            }
        }
        let n = trail_view(&s1.assignment).len() - 1;
        assert(trail_view(&s1.assignment)[n] == lit as int);
        assert(trail_levels(&s1.assignment)[n] == level_view(&s1.assignment, abs_lit(trail_view(&s1.assignment)[n])));
        assert(trail_view(&s1.assignment).contains(lit as int));
        s1.lemma_unit_true_at_root(ci as int, lit as int);
    }

    /// Assigning the first literal of the external clause `ci` (`clause`), implied by it (`s1`,
    /// from `self`), keeps the notifications, extends the trail, and makes the clause meet the
    /// watch invariant.
    pub(crate) proof fn lemma_first_assigned(&self, s1: &Internal, ci: usize, clause: Seq<i32>)
        requires
            self.react_pre(ci as int, clause),
            clause.len() >= 2,
            s1.assigned_from(self, clause[0] as int),
        ensures
            s1.notif_kept(self),
            trail_extended(&self.assignment, &s1.assignment),
            self.propagated as int <= trail_view(&self.assignment).len() ==> clause_watch_complete(
                trail_view(&s1.assignment),
                trail_levels(&s1.assignment),
                level_start_view(&s1.assignment),
                s1.propagated as int,
                db_view(&s1.clauses)[ci as int].lits,
            ),
    {
        let lits = db_view(&self.clauses)[ci as int].lits;
        self.lemma_notif_frame(s1);
        lemma_pushed_extended(&self.assignment, &s1.assignment);
        let n = trail_view(&s1.assignment).len() - 1;
        assert(trail_view(&s1.assignment)[n] == clause[0] as int);
        assert(lits[0] == clause[0] as int);
        assert(trail_view(&s1.assignment).contains(lits[0]));
        if self.propagated as int <= trail_view(&self.assignment).len() {
            s1.lemma_first_true_complete(lits);
        }
    }

    /// Marking the variable of `lits[i]` used (`s1`, from `self`) in `add_external_clause`'s loop,
    /// started at `s_init`, keeps the loop going.
    pub(crate) proof fn lemma_clause_var_marked(&self, s1: &Internal, s_init: &Internal, lits: Seq<i32>, i: int)
        requires
            0 <= i < lits.len(),
            self.preserved_from(s_init),
            forall|v: int| #[trigger] s_init.is_used(v) ==> self.is_used(v),
            forall|k: int| 0 <= k < i ==> self.is_used(abs_lit(#[trigger] lits[k] as int)),
            s1.used_set() == self.used_set().insert(abs_lit(lits[i] as int)),
            forall|v: int| #[trigger] self.is_used(v) ==> s1.is_used(v),
            s1.preserved_from(self),
        ensures
            s1.preserved_from(s_init),
            forall|v: int| #[trigger] s_init.is_used(v) ==> s1.is_used(v),
            forall|k: int| 0 <= k < i + 1 ==> s1.is_used(abs_lit(#[trigger] lits[k] as int)),
    {
        crate::internal::search::lemma_preserved_trans(s_init, self, s1);
        assert(s1.used_set().contains(abs_lit(lits[i] as int)));
        assert forall|k: int| 0 <= k < i + 1 implies s1.is_used(abs_lit(#[trigger] lits[k] as int)) by {
            if k < i {
                assert(self.is_used(abs_lit(lits[k] as int)));
            } else {
                assert(s1.used_set().contains(abs_lit(lits[k] as int)));
            }
        }
    }

    /// `init_variables` (`s_init`, from `self`) and then marking the clause's variables used
    /// (`s1`) keep the search state, the placed assumptions and the notifications.
    pub(crate) proof fn lemma_clause_vars_marked(&self, s_init: &Internal, s1: &Internal)
        requires
            self.cdcl_invariant(),
            s_init.preserved_from(self),
            s_init.notif_kept(self),
            *s1 == (Internal { used: s1.used, order: s1.order, ..*s_init }),
            s1.preserved_from(s_init),
            forall|v: int| #[trigger] s_init.used_set().contains(v) ==> s1.used_set().contains(v),
        ensures
            s1.preserved_from(self),
            s1.assumptions_placed_kept(self),
            s1.notif_kept(self),
    {
        crate::internal::search::lemma_preserved_trans(self, s_init, s1);
        lemma_placed_frame(s_init, s1);
        lemma_placed_trans(self, s_init, s1);
        assert forall|n: Seq<Notification>| #[trigger] s_init.notif_inv(n) implies s1.notif_inv(n) by {}
        lemma_notif_trans(self, s_init, s1);
    }

    /// The steps of `add_external_clause` after the variables are marked (`si`, from `self`):
    /// preparing (`s1`), recording and watching (`s3`), reacting (`s4`) and counting (`s5`) keep
    /// the placed assumptions and the notifications, and keep the watches complete unless the
    /// clause refutes the formula.
    pub(crate) proof fn lemma_external_clause_added(
        &self,
        si: &Internal,
        s1: &Internal,
        s3: &Internal,
        s4: &Internal,
        s5: &Internal,
        ci: int,
        outcome: ExternalPropOutcome,
    )
        requires
            si.assumptions_placed_kept(self),
            si.notif_kept(self),
            s1.assumptions_placed_kept(si),
            s1.notif_kept(si),
            s1.cdcl_invariant(),
            self.root_conflict is None ==> s1.watches_complete(),
            s3.assignment == s1.assignment,
            s3.incremental == s1.incremental,
            s3.propagated == s1.propagated,
            s3.cdcl_invariant(),
            ci == db_view(&s1.clauses).len(),
            db_view(&s3.clauses).len() == ci + 1,
            forall|c: int| 0 <= c < ci ==> #[trigger] db_view(&s3.clauses)[c] == db_view(&s1.clauses)[c],
            s3.watches@.len() == s1.watches@.len(),
            forall|x: int, c: int| 2 <= x < s3.watches@.len() ==>
                #[trigger] watch_count(watch_lists(s3.watches@)[x], c)
                    == watch_count(watch_lists(s1.watches@)[x], c)
                    + if c == ci && db_view(&s3.clauses)[ci].lits.len() >= 2 {
                        occ2(db_view(&s3.clauses)[ci].lits, lit_of_index(x))
                    } else { 0 },
            s4.react_post(s3, outcome),
            s4.notif_kept(s3),
            s4.watches == s3.watches,
            s4.propagated == s3.propagated,
            level_start_view(&s4.assignment) == level_start_view(&s3.assignment),
            trail_extended(&s3.assignment, &s4.assignment),
            s4.incremental.next_assumption == s3.incremental.next_assumption,
            s3.propagated as int <= trail_view(&s3.assignment).len() ==> s4.external_clause_complete(ci, outcome),
            *s5 == (Internal { stats: s5.stats, ..*s4 }),
            forall|v: int| #[trigger] s1.used_set().contains(v) ==> s3.used_set().contains(v),
        ensures
            s5.assumptions_placed_kept(self),
            s5.notif_kept(self),
            self.root_conflict is None && !(outcome is FalsifiedClause && cur_level_view(&s4.assignment) == 0)
                ==> s4.watches_complete(),
    {
        lemma_placed_trans(self, si, s1);
        lemma_placed_frame(s1, s3);
        lemma_placed_trans(self, s1, s3);
        lemma_asg_facts(&s3.assignment);
        lemma_asg_facts(&s4.assignment);
        lemma_placed_after_push(s3, s4);
        lemma_placed_trans(self, s3, s4);
        lemma_placed_frame(s4, s5);
        lemma_placed_trans(self, s4, s5);
        lemma_notif_trans(self, si, s1);
        s1.lemma_notif_frame(s3);
        lemma_notif_trans(self, s1, s3);
        lemma_notif_trans(self, s3, s4);
        s4.lemma_notif_frame(s5);
        lemma_notif_trans(self, s4, s5);
        if self.root_conflict is None && !(outcome is FalsifiedClause && cur_level_view(&s4.assignment) == 0) {
            reveal(watch_complete);
            s1.lemma_external_complete(s3, s4, ci, outcome);
        }
    }

    /// Observing `vars[i]` (`s1`, from `self`) in `add_new_observed_vars`, started at `s0`, keeps
    /// the loop going.
    pub(crate) proof fn lemma_queued_var_observed(&self, s1: &Internal, s0: &Internal, vars: Seq<usize>, i: int)
        requires
            0 <= i < vars.len(),
            self.preserved_from(s0),
            self.notif_grown(s0),
            self.observed_grew(s0),
            self.assigned_shrank(s0),
            self.same_trail_unless_backjumped(s0),
            forall|j: int| 0 <= j < i ==> self.observed_set().contains(#[trigger] vars[j] as int),
            s1.observe_post(self, vars[i] as int),
        ensures
            s1.preserved_from(s0),
            s1.notif_grown(s0),
            s1.observed_grew(s0),
            s1.assigned_shrank(s0),
            s1.same_trail_unless_backjumped(s0),
            forall|j: int| 0 <= j < i + 1 ==> s1.observed_set().contains(#[trigger] vars[j] as int),
    {
        if cur_level_view(&s1.assignment) == cur_level_view(&s0.assignment) {
            assert(cur_level_view(&s1.assignment) <= cur_level_view(&self.assignment));
            assert(cur_level_view(&self.assignment) <= cur_level_view(&s0.assignment));
        }
        crate::internal::search::lemma_preserved_trans(s0, self, s1);
        lemma_notif_grown_trans(s0, self, s1);
        assert forall|v: int| #[trigger] s0.observed_set().contains(v) implies s1.observed_set().contains(v) by {
            assert(self.observed_set().contains(v));
        }
        assert forall|v: int| #[trigger] on_trail(&s1.assignment, v) implies on_trail(&s0.assignment, v) by {
            assert(on_trail(&self.assignment, v));
        }
        assert forall|j: int| 0 <= j < i + 1 implies s1.observed_set().contains(#[trigger] vars[j] as int) by {
            if j < i {
                assert(self.observed_set().contains(vars[j] as int));
            }
        }
    }

    /// Once every variable of `vars` is observed, so is every variable of the queue they came from.
    pub(crate) proof fn lemma_queue_observed(&self, queued: Seq<int>, vars: Seq<usize>)
        requires
            vars.map_values(|v: usize| v as int) == queued,
            forall|j: int| 0 <= j < vars.len() ==> self.observed_set().contains(#[trigger] vars[j] as int),
        ensures
            forall|v: int| #[trigger] queued.contains(v) ==> self.observed_set().contains(v),
    {
        assert forall|v: int| #[trigger] queued.contains(v) implies self.observed_set().contains(v) by {
            let j = choose|j: int| 0 <= j < queued.len() && queued[j] == v;
            assert(vars.map_values(|v: usize| v as int)[j] == vars[j] as int);
        }
    }

    /// Every literal waiting in the root queue is distinct and lies before the notified position.
    pub(crate) proof fn lemma_root_queue_notified(&self, notifications: Seq<Notification>)
        requires
            self.notif_inv(notifications),
        ensures
            self.incremental.assigned_at_root_but_not_yet_notified@.no_duplicates(),
            self.notif_inv_q(),
    {
        let q = self.incremental.assigned_at_root_but_not_yet_notified@;
        assert forall|j: int| 0 <= j < q.len() implies self.before_notified(#[trigger] q[j]) by {
            assert(self.queued_ok(view_levels(notifications), q[j]));
        }
    }

    /// Every literal of `assigned`, the root queue followed by observed trail literals, is of a
    /// variable the solver observes.
    pub(crate) proof fn lemma_assigned_observed(&self, notifications: Seq<Notification>, assigned: Seq<i32>)
        requires
            asg_wf(&self.assignment),
            self.incremental.observed@.len() == num_vars_view(&self.assignment),
            self.notif_inv(notifications),
            self.assigned_ok(assigned, trail_view(&self.assignment).len() as int),
        ensures
            forall|i: int| 0 <= i < assigned.len() ==> self.observed_set().contains(var_of(#[trigger] assigned[i] as int)),
    {
        let t = trail_view(&self.assignment);
        let q = self.incremental.assigned_at_root_but_not_yet_notified@;
        lemma_asg_facts(&self.assignment);
        assert forall|i: int| 0 <= i < assigned.len() implies self.observed_set().contains(var_of(#[trigger] assigned[i] as int)) by {
            let l = assigned[i];
            if i < q.len() {
                assert(self.queued_ok(view_levels(notifications), q[i]));
                let p = choose|p: int| 0 <= p < self.incremental.notified && #[trigger] t[p] == q[i] as int;
                assert(abs_lit(t[p]) < num_vars_view(&self.assignment));
            } else {
                assert(self.observed_in(l, self.incremental.notified as int, t.len() as int));
                let p = choose|p: int| self.incremental.notified <= p < t.len() && #[trigger] t[p] == l as int && self.observed_lit(l as int);
                assert(abs_lit(t[p]) < num_vars_view(&self.assignment));
            }
        }
    }

    /// Telling the propagator `assigned`, the root queue and the observed literals from the
    /// notified position to the end of the trail (`s1`, from `self`), keeps the notification
    /// invariant, whether or not `assigned` is empty.
    pub(crate) proof fn lemma_all_notified(&self, s1: &Internal, notifications: Seq<Notification>, assigned: Seq<i32>)
        requires
            asg_wf(&self.assignment),
            self.notif_inv(notifications),
            self.incremental.notified_level == level_start_view(&self.assignment).len(),
            self.assigned_ok(assigned, trail_view(&self.assignment).len() as int),
            s1.assignment == self.assignment,
            s1.incremental.notified == trail_view(&self.assignment).len(),
            s1.incremental.notified_level == self.incremental.notified_level,
            s1.incremental.observed == self.incremental.observed,
            s1.incremental.assigned_at_root_but_not_yet_notified@.len() == 0,
        ensures
            lits_unassigned(notifications, assigned),
            s1.notif_inv(notifications.push(Notification::Assigned { lits: assigned })),
            assigned.len() == 0 ==> s1.notif_inv(notifications),
    {
        let c = level_start_view(&self.assignment).len() as int;
        let vl = view_levels(notifications);
        lemma_view_push(notifications, Notification::Assigned { lits: assigned });
        self.lemma_assignment_ok(notifications, assigned);
        self.lemma_notif_assigned(s1, notifications, assigned);
        if assigned.len() == 0 {
            assert(vl[c] + assigned =~= vl[c]);
            assert(vl.update(c, vl[c] + assigned) =~= vl);
        }
    }

    /// A clause in watching order whose first literal is false has every literal false.
    pub(crate) proof fn lemma_sorted_all_false(&self, clause: Seq<i32>)
        requires
            self.parts_ok(),
            clause.len() > 0,
            clause[0] != 0,
            watch_sorted(&self.assignment, clause),
            trail_view(&self.assignment).contains(-(clause[0] as int)),
        ensures
            forall|k: int| 0 <= k < clause.len() ==> trail_view(&self.assignment).contains(-(#[trigger] clause[k] as int)),
    {
        let first = clause[0];
        lemma_asg_facts(&self.assignment);
        self.lemma_false_key(first as int);
        assert forall|k: int| 0 <= k < clause.len() implies
            trail_view(&self.assignment).contains(-(#[trigger] clause[k] as int)) by {
            if k > 0 {
                assert(watch_key_spec(&self.assignment, first as int) >= watch_key_spec(&self.assignment, clause[k] as int));
            }
            lemma_low_key_false(&self.assignment, clause[k] as int);
        }
    }

    /// Moving the propagation cursor to the start of the current level (`s1`, from `self`) keeps
    /// the invariant, the placed assumptions and the notifications since `s0`.
    pub(crate) proof fn lemma_cursor_at_level_start(&self, s1: &Internal, s0: &Internal)
        requires
            self.cdcl_invariant(),
            cur_level_view(&self.assignment) > 0,
            *s1 == (Internal { propagated: s1.propagated, ..*self }),
            s1.propagated as int == level_start_view(&self.assignment).last(),
            self.assumptions_placed_kept(s0),
            self.notif_kept(s0),
        ensures
            s1.cdcl_invariant(),
            self.watches_complete() ==> s1.watches_complete(),
            s1.assumptions_placed_kept(s0),
            s1.notif_kept(s0),
    {
        self.lemma_cursor_to_level_start(s1);
        lemma_placed_frame(self, s1);
        lemma_placed_trans(s0, self, s1);
        self.lemma_notif_frame(s1);
        lemma_notif_trans(s0, self, s1);
    }

    /// A change (`s1`, from `self`) that only extends the trail at the current level, keeping the
    /// notification cursors, keeps the notifications and the propagator's view.
    pub(crate) proof fn lemma_frame_prop_kept<P: ExternalPropagator>(&self, s1: &Internal, p: Option<Connected<P>>)
        requires
            s1.notif_frame(self),
            self.prop_ok(p),
        ensures
            s1.notif_kept(self),
            s1.prop_ok(p),
    {
        self.lemma_notif_frame(s1);
        lemma_prop_kept(self, s1, p);
    }

    /// A change (`s2`, from `self`) that only extends the trail at the current level keeps the
    /// notifications kept since `s0`.
    pub(crate) proof fn lemma_frame_trans(&self, s0: &Internal, s2: &Internal)
        requires
            self.notif_kept(s0),
            s2.notif_frame(self),
        ensures
            s2.notif_kept(s0),
    {
        self.lemma_notif_frame(s2);
        lemma_notif_trans(s0, self, s2);
    }

    /// Resetting the notification cursors at the root (`s1`, from `self`, a backjump from `s0`)
    /// preserves the state since `s0` and leaves nothing notified.
    pub(crate) proof fn lemma_notifications_reset(&self, s0: &Internal, s1: &Internal)
        requires
            s0.cdcl_invariant(),
            self.preserved_from(s0),
            self.cdcl_invariant(),
            self.backjumped_from(s0, 0),
            self.incremental.observed == s0.incremental.observed,
            self.used == s0.used,
            *s1 == (Internal { incremental: s1.incremental, ..*self }),
            s1.incremental == (IncrementalState {
                notified: 0,
                notified_level: 0,
                assigned_at_root_but_not_yet_notified: s1.incremental.assigned_at_root_but_not_yet_notified,
                ..self.incremental
            }),
            s1.incremental.assigned_at_root_but_not_yet_notified@.len() == 0,
        ensures
            s1.preserved_from(s0),
            cur_level_view(&s1.assignment) == 0,
            s1.notif_inv(Seq::<Notification>::empty()),
            s1.observed_set() == s0.observed_set(),
            s1.used_set() == s0.used_set(),
    {
        self.lemma_observe_marked(s1);
        crate::internal::search::lemma_preserved_trans(s0, self, s1);
        lemma_asg_facts(&s0.assignment);
        lemma_asg_facts(&self.assignment);
        lemma_asg_facts(&s1.assignment);
        s1.lemma_notif_fresh();
        assert(s1.observed_set() =~= s0.observed_set());
        assert(s1.used_set() =~= s0.used_set());
    }

    /// Recording external clause `clause`, the literals `lits` sorted for watching, (`s1`, from
    /// `self`) keeps the invariant: every literal's variable was used in `s0`, and still is.
    pub(crate) proof fn lemma_external_recorded(&self, s1: &Internal, s0: &Internal, lits: Seq<i32>, clause: Seq<i32>)
        requires
            self.cdcl_invariant(),
            forall|k: int| 0 <= k < lits.len() ==> s0.is_used(abs_lit(#[trigger] lits[k] as int)),
            forall|v: int| #[trigger] s0.is_used(v) ==> self.is_used(v),
            same_lits(view_clause(clause), view_clause(lits)),
            forall|k: int| 0 <= k < lits.len() ==> lit_ok(#[trigger] view_clause(lits)[k], self.num_vars as int),
            *s1 == (Internal { clauses: s1.clauses, next_clause_id: s1.next_clause_id, ..*self }),
            db_wf(&s1.clauses),
            db_view(&s1.clauses) == db_view(&self.clauses).push(db_view(&s1.clauses).last()),
            db_view(&s1.clauses).last().lits == view_clause(clause),
        ensures
            s1.cdcl_invariant(),
            forall|x: int, p: int| 0 <= x < s1.watches@.len() && 0 <= p < s1.watches@[x]@.len()
                ==> (#[trigger] s1.watches@[x]@[p]).spec_clause() < db_view(&self.clauses).len(),
    {
        assert forall|k: int| 0 <= k < view_clause(lits).len() implies
            self.is_used(abs_lit(#[trigger] view_clause(lits)[k])) by {
            assert(view_clause(lits)[k] == lits[k] as int);
            assert(s0.is_used(abs_lit(lits[k] as int)));
        }
        self.lemma_record_inv(s1, view_clause(clause), view_clause(lits));
    }
}

/// A prefix of a prefix is a prefix.
pub(crate) proof fn lemma_prefix_trans(a: Seq<Clause>, b: Seq<Clause>, c: Seq<Clause>)
    requires
        a.is_prefix_of(b),
        b.is_prefix_of(c),
    ensures
        a.is_prefix_of(c),
{
    assert(c.subrange(0, a.len() as int) =~= b.subrange(0, a.len() as int));
}

/// Recording no input and adding no clause keeps `inputs_added`.
pub(crate) proof fn lemma_inputs_added_none(rec: &ProofRecorder<'_>, rec0: &ProofRecorder<'_>, cr: PropagatorProgress)
    requires
        originals(rec.steps()) == originals(rec0.steps()),
    ensures
        inputs_added(rec, rec0, cr, cr),
{
    assert(cr.added_to_solver.subrange(0, cr.added_to_solver.len() as int) =~= cr.added_to_solver);
    assert(originals(rec0.steps()) + cr.added_to_solver.subrange(cr.added_to_solver.len() as int, cr.added_to_solver.len() as int) =~= originals(rec0.steps()));
}

/// Recording no input keeps `inputs_added`.
pub(crate) proof fn lemma_inputs_added_same(
    rec: &ProofRecorder<'_>,
    rec1: &ProofRecorder<'_>,
    rec0: &ProofRecorder<'_>,
    cr: PropagatorProgress,
    cr0: PropagatorProgress,
)
    requires
        inputs_added(rec1, rec0, cr, cr0),
        originals(rec.steps()) == originals(rec1.steps()),
    ensures
        inputs_added(rec, rec0, cr, cr0),
{
}

/// Recording the clause just added to the solver as an input keeps `inputs_added`.
pub(crate) proof fn lemma_inputs_added_push(
    rec: &ProofRecorder<'_>,
    rec1: &ProofRecorder<'_>,
    rec0: &ProofRecorder<'_>,
    cr: PropagatorProgress,
    cr1: PropagatorProgress,
    cr0: PropagatorProgress,
    c: Clause,
)
    requires
        inputs_added(rec1, rec0, cr1, cr0),
        originals(rec.steps()) == originals(rec1.steps()).push(c),
        cr == (PropagatorProgress { added_to_solver: cr1.added_to_solver.push(c), ..cr1 }),
    ensures
        inputs_added(rec, rec0, cr, cr0),
{
    assert(cr.added_to_solver.subrange(0, cr0.added_to_solver.len() as int) =~= cr1.added_to_solver.subrange(0, cr0.added_to_solver.len() as int));
    assert(cr.added_to_solver.subrange(cr0.added_to_solver.len() as int, cr.added_to_solver.len() as int)
        =~= cr1.added_to_solver.subrange(cr0.added_to_solver.len() as int, cr1.added_to_solver.len() as int).push(c));
}

/// `inputs_added` is transitive.
pub(crate) proof fn lemma_inputs_added_trans(
    rec2: &ProofRecorder<'_>,
    rec1: &ProofRecorder<'_>,
    rec0: &ProofRecorder<'_>,
    cr2: PropagatorProgress,
    cr1: PropagatorProgress,
    cr0: PropagatorProgress,
)
    requires
        inputs_added(rec1, rec0, cr1, cr0),
        inputs_added(rec2, rec1, cr2, cr1),
    ensures
        inputs_added(rec2, rec0, cr2, cr0),
{
    assert(cr2.added_to_solver.subrange(0, cr0.added_to_solver.len() as int) =~= cr1.added_to_solver.subrange(0, cr0.added_to_solver.len() as int));
    assert(cr2.added_to_solver.subrange(0, cr0.added_to_solver.len() as int) =~= cr0.added_to_solver);
    let a1 = cr1.added_to_solver.subrange(cr0.added_to_solver.len() as int, cr1.added_to_solver.len() as int);
    let a2 = cr2.added_to_solver.subrange(cr1.added_to_solver.len() as int, cr2.added_to_solver.len() as int);
    assert(cr2.added_to_solver.subrange(cr0.added_to_solver.len() as int, cr2.added_to_solver.len() as int) =~= a1 + a2);
    assert(originals(rec0.steps()) + a1 + a2 =~= originals(rec0.steps()) + (a1 + a2));
}

impl Internal {
    /// A propagator `c` that received the notifications `sent`, with the solver's notification
    /// invariant against them and its observed variables those the solver observes or has
    /// queued, starts a solve.
    pub(crate) proof fn lemma_connected_start<P: ExternalPropagator>(&self, c: Connected<P>, sent: Seq<Notification>)
        requires
            self.notif_inv(sent),
            c.notifications_received() == sent,
            c.wf(),
            forall|v: int| #[trigger] c.observed().contains(v) ==> self.observed_set().contains(v) || c.queued().contains(v),
            forall|v: int| #[trigger] self.observed_set().contains(v) ==> c.observed().contains(v),
        ensures
            self.prop_ok(Some(c)),
    {
    }
}

} // verus!
