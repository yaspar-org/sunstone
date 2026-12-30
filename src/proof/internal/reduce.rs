// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Lemmas for `src/internal/reduce.rs`.

use vstd::prelude::*;

verus! {

#[allow(unused_imports)]
use crate::internal::*;
#[allow(unused_imports)]
use crate::internal::incremental::IncrementalState;
#[allow(unused_imports)]
use crate::internal::reduce::*;
#[allow(unused_imports)]
use crate::internal::clausedb::ClauseDb;
#[allow(unused_imports)]
use crate::internal::{Internal, Reason, Watch};
#[allow(unused_imports)]
use crate::tracer::ProofRecorder;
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
use crate::internal::clausedb::*;
#[allow(unused_imports)]
use crate::internal::assignment::*;
#[allow(unused_imports)]
use crate::internal::watch::*;
#[allow(unused_imports)]
use crate::proof_log::ProofStep;
#[allow(unused_imports)]
use crate::tracer::*;

/// `sorted` holds as many entries as `cands`, each one of the `cands`.
pub(crate) open spec fn reordered_from(sorted: Seq<usize>, cands: Seq<usize>) -> bool {
    &&& sorted.len() == cands.len()
    &&& forall|k: int| 0 <= k < sorted.len() ==> cands.contains(#[trigger] sorted[k])
}

/// Computing the deletion keys of the first `i` candidates, all clauses of `clauses`.
#[verifier::inline]
pub(crate) open spec fn deletion_keys_inv(clauses: &ClauseDb, cands: Seq<usize>, deletion_keys: Seq<u64>, i: int) -> bool {
    &&& db_wf(clauses)
    &&& indices_below(cands, db_view(clauses).len() as int)
    &&& all_live_clause_indices(cands, db_view(clauses))
    &&& deletion_keys.len() == i
}

/// Copying the first `k` candidates in the sorted `order`.
#[verifier::inline]
pub(crate) open spec fn gather_inv(order: Seq<usize>, cands: Seq<usize>, sorted: Seq<usize>, k: int) -> bool {
    &&& order.len() == cands.len()
    &&& crate::internal::msort::in_range(order, cands.len() as int)
    &&& sorted.len() == k
    &&& forall|i: int| 0 <= i < k ==> cands.contains(#[trigger] sorted[i])
}

/// Keeping watch `w` (entry `k` of `wl0`) by writing it at `kept` keeps the kept watches from
/// `wl0`, with no more non-binary watches on any clause than the first `k + 1` entries.
pub(crate) proof fn lemma_retain_watch(before: Seq<Watch>, after: Seq<Watch>, wl0: Seq<Watch>, w: Watch, k: int, kept: int, marks: Seq<bool>)
    requires
        0 <= kept <= k < wl0.len(),
        before.len() == wl0.len(),
        after == before.update(kept, w),
        wl0[k] == w,
        wl0.subrange(0, k + 1) == wl0.subrange(0, k).push(w),
        forall|t: int| 0 <= t < kept ==> wl0.contains(#[trigger] before[t]),
        forall|c: int| #[trigger] nb_count(before.subrange(0, kept), c) <= nb_count(wl0.subrange(0, k), c),
        forall|c: int| 0 <= c < marks.len() && !marks[c] ==>
            #[trigger] watch_count(before.subrange(0, kept), c) == watch_count(wl0.subrange(0, k), c),
    ensures
        forall|t: int| 0 <= t < kept + 1 ==> wl0.contains(#[trigger] after[t]),
        forall|c: int| #[trigger] nb_count(after.subrange(0, kept + 1), c) <= nb_count(wl0.subrange(0, k + 1), c),
        forall|c: int| 0 <= c < marks.len() && !marks[c] ==>
            #[trigger] watch_count(after.subrange(0, kept + 1), c) == watch_count(wl0.subrange(0, k + 1), c),
{
    assert(after.subrange(0, kept + 1) =~= before.subrange(0, kept).push(w));
    assert forall|c: int| 0 <= c < marks.len() && !marks[c] implies
        #[trigger] watch_count(after.subrange(0, kept + 1), c) == watch_count(wl0.subrange(0, k + 1), c) by {
        lemma_watch_count_push(before.subrange(0, kept), w, c);
        lemma_watch_count_push(wl0.subrange(0, k), w, c);
    }
    assert forall|c: int| #[trigger] nb_count(after.subrange(0, kept + 1), c)
        <= nb_count(wl0.subrange(0, k + 1), c) by {
        lemma_nb_count_push(before.subrange(0, kept), w, c);
        lemma_nb_count_push(wl0.subrange(0, k), w, c);
    }
    assert forall|t: int| 0 <= t < kept + 1 implies wl0.contains(#[trigger] after[t]) by {
        if t == kept {
            assert(wl0[k] == after[t]);
        } else {
            assert(after[t] == before[t]);
        }
    }
}

/// Dropping watch `w` (entry `k` of `wl0`) keeps the kept watches within the non-binary counts of
/// the first `k + 1` entries.
pub(crate) proof fn lemma_drop_watch(wl: Seq<Watch>, wl0: Seq<Watch>, w: Watch, k: int, kept: int, marks: Seq<bool>)
    requires
        0 <= kept <= k < wl0.len(),
        wl0.subrange(0, k + 1) == wl0.subrange(0, k).push(w),
        forall|c: int| #[trigger] nb_count(wl.subrange(0, kept), c) <= nb_count(wl0.subrange(0, k), c),
        0 <= w.spec_clause() < marks.len(),
        marks[w.spec_clause() as int],
        forall|c: int| 0 <= c < marks.len() && !marks[c] ==>
            #[trigger] watch_count(wl.subrange(0, kept), c) == watch_count(wl0.subrange(0, k), c),
    ensures
        forall|c: int| #[trigger] nb_count(wl.subrange(0, kept), c) <= nb_count(wl0.subrange(0, k + 1), c),
        forall|c: int| 0 <= c < marks.len() && !marks[c] ==>
            #[trigger] watch_count(wl.subrange(0, kept), c) == watch_count(wl0.subrange(0, k + 1), c),
{
    assert forall|c: int| 0 <= c < marks.len() && !marks[c] implies
        #[trigger] watch_count(wl.subrange(0, kept), c) == watch_count(wl0.subrange(0, k + 1), c) by {
        lemma_watch_count_push(wl0.subrange(0, k), w, c);
    }
    assert forall|c: int| #[trigger] nb_count(wl.subrange(0, kept), c) <= nb_count(wl0.subrange(0, k + 1), c) by {
        lemma_nb_count_push(wl0.subrange(0, k), w, c);
    }
}

/// Deleting the marked clauses (`s1`, all marked clauses deleted, every other clause keeping its
/// literals) after dropping only watches on marked clauses keeps the watches complete.
pub(crate) proof fn lemma_reduce_complete(s0: &Internal, s1: &Internal, doomed: Seq<usize>, dm: Seq<bool>)
    requires
        s0.watches_complete(),
        s1.watches@.len() == s0.watches@.len(),
        forall|y: int, c: int| 0 <= y < s0.watches@.len() && 0 <= c < dm.len() && !dm[c] ==>
            #[trigger] watch_count(watch_lists(s1.watches@)[y], c) == watch_count(watch_lists(s0.watches@)[y], c),
        marks_exactly(dm, doomed, db_view(&s0.clauses).len() as int),
        db_view(&s1.clauses).len() == db_view(&s0.clauses).len(),
        forall|c: int| 0 <= c < db_view(&s0.clauses).len() ==> #[trigger] db_view(&s1.clauses)[c].lits == db_view(&s0.clauses)[c].lits
            && (db_view(&s0.clauses)[c].deleted ==> db_view(&s1.clauses)[c].deleted),
        forall|k: int| 0 <= k < doomed.len() ==> db_view(&s1.clauses)[#[trigger] doomed[k] as int].deleted,
        s1.assignment == s0.assignment,
        s1.propagated == s0.propagated,
    ensures
        s1.watches_complete(),
{
    reveal(watch_complete);
    let db0 = db_view(&s0.clauses);
    let db1 = db_view(&s1.clauses);
    let ws0 = watch_lists(s0.watches@);
    let ws1 = watch_lists(s1.watches@);
    let a = &s0.assignment;
    assert forall|c: int| 0 <= c < db1.len() && !(#[trigger] db1[c]).deleted implies !dm[c] && !db0[c].deleted by {
        assert(db1[c].lits == db0[c].lits);
        if dm[c] {
            let k = choose|k: int| 0 <= k < doomed.len() && doomed[k] as int == c;
            assert(db1[doomed[k] as int].deleted);
        }
    }
    assert forall|x: int, c: int| 2 <= x < ws1.len() && 0 <= c < db1.len() && !(#[trigger] db1[c]).deleted
        && db1[c].lits.len() >= 2 implies occ2(db1[c].lits, lit_of_index(x)) <= #[trigger] watch_count(ws1[x], c) by {
        assert(db1[c].lits == db0[c].lits);
        assert(!db0[c].deleted);
        assert(occ2(db0[c].lits, lit_of_index(x)) <= watch_count(ws0[x], c));
    }
    assert forall|c: int| 0 <= c < db1.len() && !(#[trigger] db1[c]).deleted implies
        clause_watch_complete(trail_view(a), trail_levels(a), level_start_view(a), s0.propagated as int, db1[c].lits) by {
        assert(db1[c].lits == db0[c].lits);
        assert(!db0[c].deleted);
    }
}

/// Replacing list `x` by one holding only some of its watches, with no more non-binary watches
/// on any clause, keeps the watch lists fitting the clause DB.
pub(crate) proof fn lemma_watches_sublist(ws0: Seq<Seq<Watch>>, ws1: Seq<Seq<Watch>>, db: Seq<ClauseEntry>, x: int)
    requires
        watches_ok(ws0, db),
        0 <= x < ws0.len(),
        ws1 == ws0.update(x, ws1[x]),
        forall|p: int| 0 <= p < ws1[x].len() ==> ws0[x].contains(#[trigger] ws1[x][p]),
        forall|c: int| #[trigger] nb_count(ws1[x], c) <= nb_count(ws0[x], c),
    ensures
        watches_ok(ws1, db),
{
    assert forall|z: int, p: int| #![trigger ws1[z][p]] 0 <= z < ws1.len() && 0 <= p < ws1[z].len() implies
        exists|q: int| 0 <= q < ws0[z].len() && #[trigger] ws0[z][q] == ws1[z][p] by {
        if z == x {
            assert(ws0[x].contains(ws1[x][p]));
        } else {
            assert(ws0[z][p] == ws1[z][p]);
        }
    }
    assert forall|z: int, p: int| 0 <= z < ws1.len() && 0 <= p < ws1[z].len() implies {
        &&& (#[trigger] ws1[z][p]).spec_clause() < db.len()
        &&& db[ws1[z][p].spec_clause() as int].lits.contains(ws1[z][p].spec_blocking_lit() as int)
    } by {
        let q = choose|q: int| 0 <= q < ws0[z].len() && #[trigger] ws0[z][q] == ws1[z][p];
    }
    assert forall|z: int, p: int| 2 <= z < ws1.len() && 0 <= p < ws1[z].len()
        && (#[trigger] ws1[z][p]).spec_binary() implies
        binary_ok(db[ws1[z][p].spec_clause() as int].lits, lit_of_index(z), ws1[z][p].spec_blocking_lit() as int) by {
        let q = choose|q: int| 0 <= q < ws0[z].len() && #[trigger] ws0[z][q] == ws1[z][p];
        assert(ws0[z][q].spec_binary());
    }
    assert forall|z: int, c: int| 2 <= z < ws1.len() && 0 <= c < db.len() implies
        #[trigger] nb_count(ws1[z], c) <= occ2(#[trigger] db[c].lits, lit_of_index(z)) by {
        assert(nb_count(ws0[z], c) <= occ2(db[c].lits, lit_of_index(z)));
    }
}

/// Retaining some watches of list `x` (`vs1`, from `vs0`) keeps the watches well formed.
pub(crate) proof fn lemma_watch_list_retained(vs0: Seq<Vec<Watch>>, vs1: Seq<Vec<Watch>>, db: Seq<ClauseEntry>, x: int)
    requires
        watches_ok(watch_lists(vs0), db),
        0 <= x < vs0.len(),
        vs1.len() == vs0.len(),
        forall|y: int| 0 <= y < vs0.len() && y != x ==> vs1[y] == #[trigger] vs0[y],
        retain_watches_post(vs1[x]@, vs0[x]@),
    ensures
        watches_ok(watch_lists(vs1), db),
        watch_lists(vs1) == watch_lists(vs0).update(x, vs1[x]@),
        forall|y: int| 0 <= y < vs0.len() && y != x ==> vs1[y] == #[trigger] vs0[y],
{
    let ws0 = watch_lists(vs0);
    assert(ws0[x] == vs0[x]@);
    assert(watch_lists(vs1) =~= ws0.update(x, watch_lists(vs1)[x]));
    lemma_watches_sublist(ws0, watch_lists(vs1), db, x);
}

/// Marking doomed clause `doomed[i]` (`marks1`, from `marks0`) keeps every mark on a doomed clause
/// among the first `i + 1`.
pub(crate) proof fn lemma_marked_doomed(marks0: Seq<bool>, marks1: Seq<bool>, doomed: Seq<usize>, n: int, i: int)
    requires
        mark_doomed_inv(marks0, doomed, n, i),
        0 <= i < doomed.len(),
        marks1 == marks0.update(doomed[i] as int, true),
    ensures
        forall|c: int| 0 <= c < n && #[trigger] marks1[c] ==> exists|k: int| 0 <= k < i + 1 && doomed[k] as int == c,
{
    assert forall|c: int| 0 <= c < n && #[trigger] marks1[c] implies
        exists|k: int| 0 <= k < i + 1 && doomed[k] as int == c by {
        if c != doomed[i] as int {
            assert(marks0[c]);
            let k = choose|k: int| 0 <= k < i && doomed[k] as int == c;
        }
    }
}

impl Internal {
    /// Trail position `i` holds `lit`, a literal of a variable of the assignment, and its reason, if
    /// a clause, is the clause the trail reasons name.
    pub(crate) proof fn lemma_reason_mark_lit(&self, trail: Seq<i32>, i: int, lit: i32)
        requires
            self.cdcl_invariant(),
            view_clause(trail) == trail_view(&self.assignment),
            0 <= i < trail.len(),
            lit == trail[i],
        ensures
            abs_lit(lit as int) < num_vars_view(&self.assignment),
            reason_view(&self.assignment, abs_lit(lit as int)) matches Reason::Clause(rc)
                ==> rc as int == trail_reasons(&self.assignment)[i] && rc < db_view(&self.clauses).len(),
    {
        lemma_asg_facts(&self.assignment);
        let t = trail_view(&self.assignment);
        assert(t[i] == lit as int);
        let reasons = trail_reasons(&self.assignment);
        if reasons[i] != -1 {
            assert(prop_ok(t, reasons, trail_levels(&self.assignment), db_view(&self.clauses), i));
        }
    }

    /// The doomed clauses (the first ones of the sorted candidates `cands`, from `before`) are not
    /// reasons: each was an unmarked candidate.
    pub(crate) proof fn lemma_doomed_unused(&self, before: Seq<usize>, cands: Seq<usize>, half: int, doomed: Seq<usize>, marks: Seq<bool>, dm: Seq<bool>)
        requires
            self.reasons_marked(marks),
            indices_below(before, marks.len() as int),
            forall|k: int| 0 <= k < before.len() ==> !marks[#[trigger] before[k] as int],
            forall|k: int| 0 <= k < cands.len() ==> before.contains(#[trigger] cands[k]),
            0 <= half <= cands.len(),
            doomed == cands.subrange(0, half),
            marks_exactly(dm, doomed, marks.len() as int),
        ensures
            indices_below(doomed, marks.len() as int),
            forall|i: int| 0 <= i < trail_reasons(&self.assignment).len()
                && 0 <= #[trigger] trail_reasons(&self.assignment)[i] < dm.len()
                ==> !dm[trail_reasons(&self.assignment)[i]],
    {
        assert forall|k: int| 0 <= k < doomed.len() implies #[trigger] doomed[k] < marks.len() && !marks[doomed[k] as int] by {
            assert(doomed[k] == cands[k]);
            assert(before.contains(cands[k]));
            let j = choose|j: int| 0 <= j < before.len() && before[j] == cands[k];
        }
        let reasons = trail_reasons(&self.assignment);
        assert forall|i: int| 0 <= i < reasons.len() && 0 <= #[trigger] reasons[i] < dm.len() implies !dm[reasons[i]] by {
            if dm[reasons[i]] {
                let k = choose|k: int| 0 <= k < doomed.len() && doomed[k] as int == reasons[i];
                assert(!marks[doomed[k] as int]);
            }
        }
    }

    /// Marking clause `ci` (marked in `dm`, so unused) deleted keeps the invariant: the clause keeps
    /// its literals, and nothing the search uses reads its deleted flag.
    pub(crate) proof fn lemma_delete_inv(&self, s1: &Internal, ci: int, dm: Seq<bool>)
        requires
            self.cdcl_invariant(),
            self.marks_unused(dm),
            0 <= ci < db_view(&self.clauses).len(),
            dm[ci],
            *s1 == (Internal { clauses: s1.clauses, ..*self }),
            db_wf(&s1.clauses),
            db_view(&s1.clauses) == with_deleted(db_view(&self.clauses), ci),
        ensures
            s1.cdcl_invariant(),
            s1.marks_unused(dm),
    {
        let ws = watch_lists(self.watches@);
        assert forall|x: int, p: int| 0 <= x < ws.len() && 0 <= p < ws[x].len() implies
            (#[trigger] ws[x][p]).spec_clause() != ci by {
            assert(ws[x][p] == self.watches@[x]@[p]);
        }
        let reasons = trail_reasons(&self.assignment);
        assert forall|i: int| 0 <= i < reasons.len() implies #[trigger] reasons[i] != ci by {
            if reasons[i] == ci {
                assert(!dm[reasons[i]]);
            }
        }
        assert(self.unused(ci));
        lemma_lits_kept_inv(self, s1);
    }

    /// The doomed clauses, the first `half` of the sorted candidates `cands` (from `before`), are
    /// learned clauses below the DB length that are not the reason of any trail position.
    pub(crate) proof fn lemma_doomed_chosen(&self, before: Seq<usize>, cands: Seq<usize>, half: int, doomed: Seq<usize>, marks: Seq<bool>, dm: Seq<bool>)
        requires
            self.reasons_marked(marks),
            indices_below(before, marks.len() as int),
            forall|k: int| 0 <= k < before.len() ==> !marks[#[trigger] before[k] as int],
            forall|k: int| 0 <= k < before.len() ==> db_view(&self.clauses)[#[trigger] before[k] as int].learned,
            forall|k: int| 0 <= k < cands.len() ==> before.contains(#[trigger] cands[k]),
            0 <= half <= cands.len(),
            doomed == cands.subrange(0, half),
            marks_exactly(dm, doomed, marks.len() as int),
        ensures
            indices_below(doomed, marks.len() as int),
            forall|i: int| 0 <= i < trail_reasons(&self.assignment).len()
                && 0 <= #[trigger] trail_reasons(&self.assignment)[i] < dm.len()
                ==> !dm[trail_reasons(&self.assignment)[i]],
            forall|k: int| 0 <= k < doomed.len() ==> db_view(&self.clauses)[#[trigger] doomed[k] as int].learned,
    {
        self.lemma_doomed_unused(before, cands, half, doomed, marks, dm);
        assert forall|k: int| 0 <= k < doomed.len() implies
            db_view(&self.clauses)[#[trigger] doomed[k] as int].learned by {
            assert(doomed[k] == cands[k]);
            let j = choose|j: int| 0 <= j < before.len() && before[j] == cands[k];
        }
    }
}

} // verus!
