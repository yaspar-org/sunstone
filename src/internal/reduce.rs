// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Learned-clause database reduction.

use super::clausedb::ClauseDb;
use super::{Internal, Reason, Watch};

use super::msort::sort_by_key_desc;
use crate::tracer::ProofRecorder;
use std::time::Instant;

verus! {
impl Internal {
    /// Delete low-activity learned clauses to bound memory. Clauses are removed
    /// from watch lists and marked deleted, but kept in `clauses` so DB indices
    /// stay stable for already-emitted proof chains. Reason clauses and binary
    /// clauses are never deleted.
    pub(crate) fn reduce_db(&mut self, emitter: &mut ProofRecorder<'_>)
        requires
            old(self).cdcl_invariant(),
            old(self).proof_consistent(old(emitter)),
        ensures
            final(self).used == old(self).used,
            final(self).reduce_db_post(old(self), final(emitter), old(emitter)),
    {
        // A clause is protected if it is some variable's current reason.
        let reasons = self.reason_marks();
        // Candidate learned clauses (live, len > 2, not reason, not a glue clause).
        // Glue clauses (LBD <= 2) are kept permanently.
        let mut cands: Vec<usize> = Vec::new();
        for &ci in it: &self.learned
            invariant
                self.candidates_inv(cands@, reasons@),
        {
            proof { assert(ci == self.learned@[it.index()]); }
            if !self.clauses.deleted(ci) && !reasons[ci] && self.clauses.clause_len(ci) > 2 && self.clauses.lbd(ci) > 2 {
                cands.push(ci);
            }
        }
        // Delete the worst half: highest LBD first, then least active.
        let ghost before_sort = cands@;
        let cands = sort_for_deletion(&self.clauses, &cands);
        let half = cands.len() / 2;
        let doomed = &cands[..half];
        let doomed_marks = mark_doomed(doomed, self.clauses.len());
        proof { self.lemma_doomed_chosen(before_sort, cands@, half as int, doomed@, reasons@, doomed_marks@); }
        // Stop watching the doomed clauses, so deleting them changes no watch.
        let ghost pre_unwatch = *self;
        let n = self.watches.len();
        // Clippy complains about this: "the loop variable `x` is only used to index `self.watches`"
        // and suggests "for <item> in self.watches.iter_mut().take(n)" but this doesn't work with
        // the Verus "proof" blocks.
        #[allow(clippy::needless_range_loop)]
        for x in 0..n
            invariant
                self.rebuild_watches_inv(&pre_unwatch, n as int, doomed_marks@, x as int),
                self.used == old(self).used,
        {
            let ghost (pre_retain_lists, pre_retain_watches) = (watch_lists(self.watches@), self.watches@);
            proof { assert(pre_retain_lists[x as int] == pre_retain_watches[x as int]@); }
            retain_unmarked_watches(&mut self.watches[x], &doomed_marks);
            proof { lemma_watch_list_retained(pre_retain_watches, self.watches@, db_view(&self.clauses), x as int); }
        }
        let ghost pre_deletes = *self;
        for &ci in it: doomed
            invariant
                self.delete_loop_inv(&pre_deletes, emitter, old(emitter), doomed@, doomed_marks@, it.index() as int),
                self.used == old(self).used,
        {
            proof { assert(ci == doomed@[it.index()]); }
            if !self.clauses.deleted(ci) && self.clauses.learned(ci) {
                let ghost pre_delete = *self;
                self.record_delete(ci, emitter);
                proof { pre_delete.lemma_delete_inv(self, ci as int, doomed_marks@); }
            }
        }
        proof {
            if pre_unwatch.watches_complete() {
                lemma_reduce_complete(&pre_unwatch, self, doomed@, doomed_marks@);
            }
        }
        retain_live_learned(&mut self.learned, &self.clauses);
        let started = Instant::now();
        self.clauses.collect_garbage();
        self.stats.add_collect(started);
    }

    /// One mark per clause: a clause is marked when it is the reason of a trail position.
    fn reason_marks(&self) -> (marks: Vec<bool>)
        requires
            self.cdcl_invariant(),
        ensures
            self.reasons_marked(marks@),
    {
        let n = self.clauses.len();
        let mut marks = vec![false; n];
        let trail = self.assignment.trail();
        proof { lemma_asg_facts(&self.assignment); }
        for &lit in it: trail
            invariant
                self.reason_marks_inv(trail@, marks@, it.index() as int),
        {
            proof { self.lemma_reason_mark_lit(trail@, it.index() as int, lit); }
            if let Reason::Clause(rc) = self.assignment.reason_of(lit.unsigned_abs() as usize) {
                marks[rc] = true;
            }
        }
        marks
    }

    /// Record the deletion of clause `ci` in the proof and mark it deleted in the clause DB.
    pub(crate) fn record_delete(&mut self, ci: usize, emitter: &mut ProofRecorder<'_>)
        requires
            old(self).proof_consistent(old(emitter)),
            ci < db_view(&old(self).clauses).len(),
            !db_view(&old(self).clauses)[ci as int].deleted,
            db_view(&old(self).clauses)[ci as int].learned,
        ensures
            final(self).record_delete_post(old(self), final(emitter), old(emitter), ci as int),
    {
        let ghost (pre_record_db, pre_record_steps) = (db_view(&self.clauses), emitter.steps());
        let id = self.clauses.id(ci);
        let lits = self.clauses.lits(ci);
        emitter.delete(id, true, &lits);
        self.clauses.mark_deleted(ci);
        proof {
            lemma_delete_clause(pre_record_db, pre_record_steps, ci as int, id);
            lemma_push_step(pre_record_steps, ProofStep::Delete { id });
        }
    }
}

fn retain_live_learned(learned: &mut Vec<usize>, clauses: &ClauseDb)
    requires
        db_wf(clauses),
        all_learned_clause_indices(old(learned)@, db_view(clauses)),
    ensures
        all_learned_clause_indices(final(learned)@, db_view(clauses)),
{
    let mut kept = 0usize;
    let n = learned.len();
    for k in 0..n
        invariant
            retain_learned_inv(learned@, old(learned)@, clauses, n as int, kept as int, k as int),
    {
        let ci = learned[k];
        if !clauses.deleted(ci) {
            learned[kept] = ci;
            kept += 1;
        }
    }
    learned.truncate(kept);
}

/// The candidates `cands` in deletion order: highest LBD first, then least active.
fn sort_for_deletion(clauses: &ClauseDb, cands: &[usize]) -> (sorted: Vec<usize>)
    requires
        db_wf(clauses),
        indices_below(cands@, db_view(clauses).len() as int),
        all_live_clause_indices(cands@, db_view(clauses)),
    ensures
        reordered_from(sorted@, cands@),
{
    let mut deletion_keys: Vec<u64> = Vec::new();
    for &ci in it: cands
        invariant
            deletion_keys_inv(clauses, cands@, deletion_keys@, it.index() as int),
    {
        proof { assert(ci == cands@[it.index() as int]); }
        deletion_keys.push(deletion_key(clauses.lbd(ci), clauses.act_bits(ci)));
    }
    let order = sort_by_key_desc(&deletion_keys);
    let mut sorted: Vec<usize> = Vec::new();
    for k in 0..order.len()
        invariant
            gather_inv(order@, cands@, sorted@, k as int),
    {
        sorted.push(cands[order[k]]);
    }
    sorted
}

/// The key that puts the clause to delete first: the LBD, then the activity bits flipped, so a
/// less used clause gets a higher key.
fn deletion_key(lbd: u32, act_bits: u32) -> u64 {
    ((lbd as u64) << 32u64) | ((!act_bits) as u64)
}

/// One mark per clause, `n` of them: the clauses in `doomed` are marked.
fn mark_doomed(doomed: &[usize], n: usize) -> (marks: Vec<bool>)
    requires
        indices_below(doomed@, n as int),
    ensures
        marks_exactly(marks@, doomed@, n as int),
{
    let mut marks = vec![false; n];
    for &ci in it: doomed
        invariant
            mark_doomed_inv(marks@, doomed@, n as int, it.index() as int),
    {
        proof { assert(ci == doomed@[it.index()]); }
        let ghost marks0 = marks@;
        marks[ci] = true;
        proof { lemma_marked_doomed(marks0, marks@, doomed@, n as int, it.index() as int); }
    }
    marks
}

fn retain_unmarked_watches(wl: &mut Vec<Watch>, marks: &[bool])
    requires
        watched_below(old(wl)@, marks@.len() as int),
    ensures
        retain_watches_post(final(wl)@, old(wl)@),
        forall|p: int| 0 <= p < final(wl)@.len() ==> !marks@[(#[trigger] final(wl)@[p]).spec_clause() as int],
        forall|c: int| 0 <= c < marks@.len() && !marks@[c] ==> #[trigger] watch_count(final(wl)@, c) == watch_count(old(wl)@, c),
{
    let mut kept = 0usize;
    let n = wl.len();
    for k in 0..n
        invariant
            retain_watches_inv(wl@, old(wl)@, marks@, n as int, kept as int, k as int),
    {
        let w = wl[k];
        let ghost before = wl@;
        proof {
            assert(old(wl)@[k as int] == w);
            assert(old(wl)@.subrange(0, k + 1) =~= old(wl)@.subrange(0, k as int).push(w));
        }
        if !marks[w.clause()] {
            wl[kept] = w;
            kept += 1;
            proof { lemma_retain_watch(before, wl@, old(wl)@, w, k as int, (kept - 1) as int, marks@); }
        } else {
            proof { lemma_drop_watch(wl@, old(wl)@, w, k as int, kept as int, marks@); }
        }
    }
    let ghost before_trunc = wl@;
    wl.truncate(kept);
    proof {
        assert(wl@ =~= before_trunc.subrange(0, kept as int));
        assert(old(wl)@.subrange(0, n as int) =~= old(wl)@);
    }
}
} // verus!

use vstd::prelude::*;

verus! {
#[allow(unused_imports)]
use crate::proof::consistency::*;
#[allow(unused_imports)]
use crate::proof::equisat::*;
#[allow(unused_imports)]
use crate::specs::proof_semantics::*;
#[allow(unused_imports)]
use crate::proof::trail::*;
#[allow(unused_imports)]
use crate::specs::satisfiability::*;
#[allow(unused_imports)]
use super::clausedb::*;
#[allow(unused_imports)]
use super::assignment::*;
#[allow(unused_imports)]
use super::watch::*;
#[allow(unused_imports)]
use super::*;
#[allow(unused_imports)]
use crate::proof_log::ProofStep;
#[allow(unused_imports)]
use crate::tracer::*;

/// Every index in `s` is below `n`.
pub(crate) open spec fn indices_below(s: Seq<usize>, n: int) -> bool {
    forall|k: int| 0 <= k < s.len() ==> #[trigger] s[k] < n
}

/// Every watch in `wl` names a clause below `n`.
pub(crate) open spec fn watched_below(wl: Seq<Watch>, n: int) -> bool {
    forall|p: int| 0 <= p < wl.len() ==> (#[trigger] wl[p]).spec_clause() < n
}

/// What `retain_live_watches` guarantees: every watch of `wl` was in `wl0`, and no clause has
/// more non-binary watches than before.
pub(crate) open spec fn retain_watches_post(wl: Seq<Watch>, wl0: Seq<Watch>) -> bool {
    &&& forall|p: int| 0 <= p < wl.len() ==> wl0.contains(#[trigger] wl[p])
    &&& forall|c: int| #[trigger] nb_count(wl, c) <= nb_count(wl0, c)
}

/// Compacting the learned list `learned0` (of length `n`) in place, at `k` with `kept` kept: the
/// kept indices are clauses of the DB, and the entries from `k` on are untouched.
#[verifier::inline]
pub(crate) open spec fn retain_learned_inv(
    learned: Seq<usize>,
    learned0: Seq<usize>,
    clauses: &ClauseDb,
    n: int,
    kept: int,
    k: int,
) -> bool {
    &&& n == learned.len()
    &&& n == learned0.len()
    &&& kept <= k
    &&& forall|t: int| 0 <= t < kept ==>
        #[trigger] learned[t] < db_view(clauses).len() && db_view(clauses)[learned[t] as int].learned
    &&& forall|t: int| k <= t < n ==> #[trigger] learned[t] == learned0[t]
    &&& db_wf(clauses)
    &&& all_learned_clause_indices(learned0, db_view(clauses))
}

/// Compacting the watch list `wl0` (of length `n`) in place, at `k` with `kept` kept: the kept
/// watches come from the first `k`, are on unmarked clauses and have no more non-binary watches
/// on any clause, and the entries from `k` on are untouched.
#[verifier::inline]
pub(crate) open spec fn retain_watches_inv(
    wl: Seq<Watch>,
    wl0: Seq<Watch>,
    marks: Seq<bool>,
    n: int,
    kept: int,
    k: int,
) -> bool {
    &&& n == wl.len()
    &&& n == wl0.len()
    &&& kept <= k
    &&& forall|t: int| k <= t < n ==> #[trigger] wl[t] == wl0[t]
    &&& forall|t: int| 0 <= t < kept ==> wl0.contains(#[trigger] wl[t])
    &&& forall|t: int| 0 <= t < kept ==> !marks[(#[trigger] wl[t]).spec_clause() as int]
    &&& forall|c: int| #[trigger] nb_count(wl.subrange(0, kept), c) <= nb_count(wl0.subrange(0, k), c)
    &&& forall|c: int| 0 <= c < marks.len() && !marks[c] ==>
        #[trigger] watch_count(wl.subrange(0, kept), c) == watch_count(wl0.subrange(0, k), c)
    &&& watched_below(wl0, marks.len() as int)
}

/// `marks` has `n` entries, and marks exactly the clauses in `doomed`.
pub(crate) open spec fn marks_exactly(marks: Seq<bool>, doomed: Seq<usize>, n: int) -> bool {
    &&& marks.len() == n
    &&& forall|k: int| 0 <= k < doomed.len() ==> marks[#[trigger] doomed[k] as int]
    &&& forall|c: int| 0 <= c < n && #[trigger] marks[c] ==> exists|k: int| 0 <= k < doomed.len() && doomed[k] as int == c
}

/// Marking the first `i` doomed clauses.
#[verifier::inline]
pub(crate) open spec fn mark_doomed_inv(marks: Seq<bool>, doomed: Seq<usize>, n: int, i: int) -> bool {
    &&& marks.len() == n
    &&& indices_below(doomed, n)
    &&& forall|k: int| 0 <= k < i ==> marks[#[trigger] doomed[k] as int]
    &&& forall|c: int| 0 <= c < n && #[trigger] marks[c] ==> exists|k: int| 0 <= k < i && doomed[k] as int == c
}

impl Internal {
    /// What `reduce_db` guarantees, from `old`: the invariant and a consistent proof, with the
    /// inputs, the assignment, the variables, the clause ID counter and the root conflict
    /// unchanged.
    pub(crate) open spec fn reduce_db_post(&self, old: &Internal, rec: &ProofRecorder<'_>, rec0: &ProofRecorder<'_>) -> bool {
        &&& self.cdcl_invariant()
        &&& old.watches_complete() ==> self.watches_complete()
        &&& self.proof_consistent(rec)
        &&& inputs_kept_from(rec, rec0)
        &&& self.assignment == old.assignment
        &&& self.incremental == old.incremental
        &&& self.search_state == old.search_state
        &&& self.num_vars == old.num_vars
        &&& self.next_clause_id == old.next_clause_id
        &&& self.root_conflict == old.root_conflict
    }

    /// `marks` has one entry per clause, and the reason of every trail position is marked.
    pub(crate) open spec fn reasons_marked(&self, marks: Seq<bool>) -> bool {
        let reasons = trail_reasons(&self.assignment);
        &&& marks.len() == db_view(&self.clauses).len()
        &&& forall|i: int| 0 <= i < reasons.len() && 0 <= #[trigger] reasons[i] < marks.len() ==> marks[reasons[i]]
    }

    /// `marks` has one entry per clause, and no marked clause is watched or the reason of a trail
    /// position.
    pub(crate) open spec fn marks_unused(&self, marks: Seq<bool>) -> bool {
        let reasons = trail_reasons(&self.assignment);
        &&& marks.len() == db_view(&self.clauses).len()
        &&& forall|x: int, p: int| 0 <= x < self.watches@.len() && 0 <= p < self.watches@[x]@.len()
            ==> !marks[(#[trigger] self.watches@[x]@[p]).spec_clause() as int]
        &&& forall|i: int| 0 <= i < reasons.len() && 0 <= #[trigger] reasons[i] < marks.len() ==> !marks[reasons[i]]
    }

    /// Marking reasons, after the first `i` positions of the trail (`trail`).
    #[verifier::inline]
    pub(crate) open spec fn reason_marks_inv(&self, trail: Seq<i32>, marks: Seq<bool>, i: int) -> bool {
        let reasons = trail_reasons(&self.assignment);
        &&& self.cdcl_invariant()
        &&& marks.len() == db_view(&self.clauses).len()
        &&& view_clause(trail) == trail_view(&self.assignment)
        &&& forall|j: int| 0 <= j < i && 0 <= #[trigger] reasons[j] < marks.len() ==> marks[reasons[j]]
    }

    /// Collecting deletion candidates: the invariant holds, the reasons are marked in `marks`, and
    /// every candidate is an unmarked clause of the DB.
    #[verifier::inline]
    pub(crate) open spec fn candidates_inv(&self, cands: Seq<usize>, marks: Seq<bool>) -> bool {
        &&& self.cdcl_invariant()
        &&& self.reasons_marked(marks)
        &&& all_learned_clause_indices(cands, db_view(&self.clauses))
        &&& all_live_clause_indices(cands, db_view(&self.clauses))
        &&& forall|k: int| 0 <= k < cands.len() ==> !marks[#[trigger] cands[k] as int]
    }

    /// Deleting the `doomed` clauses (marked in `dm`), from `s0`: the invariant and a consistent
    /// proof, with the inputs, the assignment, the variables, the clause ID counter, the root
    /// conflict and the number of clauses unchanged, and no marked clause used.
    #[verifier::inline]
    pub(crate) open spec fn delete_loop_inv(
        &self,
        s0: &Internal,
        rec: &ProofRecorder<'_>,
        rec0: &ProofRecorder<'_>,
        doomed: Seq<usize>,
        dm: Seq<bool>,
        i: int,
    ) -> bool {
        let db = db_view(&self.clauses);
        let db0 = db_view(&s0.clauses);
        &&& self.cdcl_invariant()
        &&& self.proof_consistent(rec)
        &&& inputs_kept_from(rec, rec0)
        &&& self.watches == s0.watches
        &&& self.propagated == s0.propagated
        &&& forall|c: int| 0 <= c < db0.len() ==> #[trigger] db[c].lits == db0[c].lits
            && db[c].learned == db0[c].learned && (db0[c].deleted ==> db[c].deleted)
        &&& forall|k: int| 0 <= k < doomed.len() ==> db0[#[trigger] doomed[k] as int].learned
        &&& forall|k: int| 0 <= k < i ==> db[#[trigger] doomed[k] as int].deleted
        &&& self.assignment == s0.assignment
        &&& self.incremental == s0.incremental
        &&& self.search_state == s0.search_state
        &&& self.num_vars == s0.num_vars
        &&& self.next_clause_id == s0.next_clause_id
        &&& self.root_conflict == s0.root_conflict
        &&& db_view(&self.clauses).len() == db_view(&s0.clauses).len()
        &&& indices_below(doomed, db_view(&s0.clauses).len() as int)
        &&& marks_exactly(dm, doomed, db_view(&s0.clauses).len() as int)
        &&& self.marks_unused(dm)
    }

    /// Rebuilding the `n` watch lists, from `s2`, at list `x`: only the watches changed, `s2` has
    /// the invariant, the watch lists fit the clause DB, no reason is marked in `dm`, and the
    /// lists before `x` watch no marked clause.
    #[verifier::inline]
    pub(crate) open spec fn rebuild_watches_inv(&self, s2: &Internal, n: int, dm: Seq<bool>, x: int) -> bool {
        let reasons = trail_reasons(&self.assignment);
        &&& n == self.watches@.len()
        &&& *self == (Internal { watches: self.watches, ..*s2 })
        &&& s2.cdcl_invariant()
        &&& watches_ok(watch_lists(self.watches@), db_view(&self.clauses))
        &&& dm.len() == db_view(&self.clauses).len()
        &&& forall|i: int| 0 <= i < reasons.len() && 0 <= #[trigger] reasons[i] < dm.len() ==> !dm[reasons[i]]
        &&& forall|y: int, p: int| 0 <= y < x && 0 <= p < self.watches@[y]@.len()
            ==> !dm[(#[trigger] self.watches@[y]@[p]).spec_clause() as int]
        &&& forall|y: int, c: int| 0 <= y < n && 0 <= c < dm.len() && !dm[c] ==>
            #[trigger] watch_count(watch_lists(self.watches@)[y], c) == watch_count(watch_lists(s2.watches@)[y], c)
    }

    /// What `record_delete` guarantees, from `old`: the proof stays consistent, the inputs are
    /// unchanged, and only clause `ci` changed, now marked deleted.
    pub(crate) open spec fn record_delete_post(&self, old: &Internal, rec: &ProofRecorder<'_>, rec0: &ProofRecorder<'_>, ci: int) -> bool {
        &&& self.proof_consistent(rec)
        &&& inputs_kept_from(rec, rec0)
        &&& *self == (Internal { clauses: self.clauses, ..*old })
        &&& db_wf(&self.clauses)
        &&& db_view(&self.clauses) == with_deleted(db_view(&old.clauses), ci)
    }
}
} // verus!

verus! {
/// Every index in `s` names a clause of `db` that is not deleted.
pub(crate) open spec fn all_live_clause_indices(s: Seq<usize>, db: Seq<ClauseEntry>) -> bool {
    forall|k: int| 0 <= k < s.len() ==> !db[#[trigger] s[k] as int].deleted
}

/// Every index in `s` names a learned clause of `db`.
pub(crate) open spec fn all_learned_clause_indices(s: Seq<usize>, db: Seq<ClauseEntry>) -> bool {
    forall|k: int| 0 <= k < s.len() ==> #[trigger] s[k] < db.len() && db[s[k] as int].learned
}
} // verus!

// The lemmas for this file are in `src/proof/internal/reduce.rs`.
#[allow(unused_imports)]
pub(crate) use crate::proof::internal::reduce::*;
