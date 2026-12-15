// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Lemmas for `src/internal/add_clause.rs`.

use vstd::prelude::*;

verus! {

#[allow(unused_imports)]
use crate::internal::*;
#[allow(unused_imports)]
use crate::internal::incremental::IncrementalState;
#[allow(unused_imports)]
use crate::internal::add_clause::*;
#[allow(unused_imports)]
use crate::internal::{Internal, Reason, Watch, lit_index};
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
use crate::internal::watch::*;
#[allow(unused_imports)]
use crate::tracer::*;
#[allow(unused_imports)]
use crate::proof::refutation::*;
#[allow(unused_imports)]
use crate::proof::trail::*;

/// Literals that are neither `0` nor `i32::MIN` are literals of the clause they view as.
pub(crate) proof fn lemma_lits_wf_literals(lits: Seq<i32>)
    requires
        lits_wf(lits),
    ensures
        literals_only(view_clause(lits)),
{
    assert forall|k: int| 0 <= k < view_clause(lits).len() implies
        #[trigger] view_clause(lits)[k] != 0 && view_clause(lits)[k] != i32::MIN by {
        assert(view_clause(lits)[k] == lits[k] as int);
    }
}

impl Internal {
    /// Appending a clause keeps the root and its conflict.
    pub(crate) proof fn lemma_root_after_push(&self, s1: &Internal)
        requires
            self.at_root(),
            s1.assignment == self.assignment,
            s1.root_conflict == self.root_conflict,
            db_view(&s1.clauses) == db_view(&self.clauses).push(db_view(&s1.clauses).last()),
        ensures
            s1.at_root(),
    {
        if let Some(c) = self.root_conflict {
            assert(db_view(&s1.clauses)[c as int] == db_view(&self.clauses)[c as int]);
        }
    }

    /// Swapping two literals of the unwatched clause `ci` keeps it only reordered.
    pub(crate) proof fn lemma_swap_unwatched(&self, s1: &Internal, s2: &Internal, ci: int, a: int, b: int)
        requires
            self.unwatched_reorder(s2, ci),
            0 <= a < db_view(&self.clauses)[ci].lits.len(),
            0 <= b < db_view(&self.clauses)[ci].lits.len(),
            *s1 == (Internal { clauses: s1.clauses, ..*self }),
            db_wf(&s1.clauses),
            db_view(&s1.clauses) == with_swapped(db_view(&self.clauses), ci, a, b),
        ensures
            s1.unwatched_reorder(s2, ci),
    {
        lemma_swap_reordered(db_view(&self.clauses), ci, a, b);
        lemma_reordered_trans(db_view(&s2.clauses), db_view(&self.clauses), db_view(&s1.clauses));
    }

    /// Reordering the unwatched clause `ci` keeps the invariant, and no watch names it.
    pub(crate) proof fn lemma_unwatched_inv(&self, s2: &Internal, ci: int)
        requires
            self.unwatched_reorder(s2, ci),
        ensures
            self.cdcl_invariant(),
            forall|x: int, p: int| 0 <= x < self.watches@.len() && 0 <= p < self.watches@[x]@.len()
                ==> (#[trigger] self.watches@[x]@[p]).spec_clause() < ci,
    {
        let db = db_view(&self.clauses);
        let db2 = db_view(&s2.clauses);
        s2.lemma_reordered_parts(self);
        let ws = watch_lists(self.watches@);
        assert forall|x: int, p: int| 0 <= x < ws.len() && 0 <= p < ws[x].len() implies
            (#[trigger] ws[x][p]).spec_clause() < ci by {
            assert(ws[x][p] == s2.watches@[x]@[p]);
        }
        assert forall|x: int, c: int| 2 <= x < ws.len() && 0 <= c < db.len() implies
            #[trigger] nb_count(ws[x], c) <= occ2(#[trigger] db[c].lits, lit_of_index(x)) by {
            if c == ci {
                lemma_nb_count_zero(ws[x], ci);
            } else {
                assert(db[c] == db2[c]);
                assert(nb_count(ws[x], c) <= occ2(db2[c].lits, lit_of_index(x)));
            }
        }
        assert forall|x: int, p: int| 0 <= x < ws.len() && 0 <= p < ws[x].len() implies {
            &&& (#[trigger] ws[x][p]).spec_clause() < db.len()
            &&& db[ws[x][p].spec_clause() as int].lits.contains(ws[x][p].spec_blocking_lit() as int)
        } by {
            let c = ws[x][p].spec_clause() as int;
            assert(c != ci);
            assert(db[c] == db2[c]);
        }
        assert forall|x: int, p: int| 2 <= x < ws.len() && 0 <= p < ws[x].len()
            && (#[trigger] ws[x][p]).spec_binary() implies
            binary_ok(db[ws[x][p].spec_clause() as int].lits, lit_of_index(x), ws[x][p].spec_blocking_lit() as int) by {
            let c = ws[x][p].spec_clause() as int;
            assert(c != ci);
            assert(db[c] == db2[c]);
        }
    }

    /// `self` is the state before clause `ci` is added at the root, and `s1` the state after it is
    /// added and watched on its first two literals. The watches stay complete when its first two
    /// literals are not false (`nf == 2`), or when its first literal is true and the rest are
    /// false (`nf == 1`).
    pub(crate) proof fn lemma_added_complete(&self, s1: &Internal, ci: int, nf: int)
        requires
            self.cdcl_invariant(),
            self.watches_complete(),
            cur_level_view(&self.assignment) == 0,
            s1.parts_ok(),
            s1.trail_inv_with(level_start_view(&s1.assignment)),
            ci == db_view(&self.clauses).len(),
            db_view(&s1.clauses).len() == ci + 1,
            forall|c: int| 0 <= c < ci ==> #[trigger] db_view(&s1.clauses)[c] == db_view(&self.clauses)[c],
            s1.propagated == self.propagated,
            level_start_view(&s1.assignment) == level_start_view(&self.assignment),
            trail_view(&self.assignment).len() <= trail_view(&s1.assignment).len(),
            forall|k: int| 0 <= k < trail_view(&self.assignment).len() ==>
                #[trigger] trail_view(&s1.assignment)[k] == trail_view(&self.assignment)[k]
                && trail_levels(&s1.assignment)[k] == trail_levels(&self.assignment)[k],
            s1.watches@.len() == self.watches@.len(),
            forall|x: int, c: int| 2 <= x < s1.watches@.len() ==>
                #[trigger] watch_count(watch_lists(s1.watches@)[x], c)
                    == watch_count(watch_lists(self.watches@)[x], c)
                    + if c == ci && db_view(&s1.clauses)[ci].lits.len() >= 2 {
                        occ2(db_view(&s1.clauses)[ci].lits, lit_of_index(x))
                    } else { 0 },
            ({
                let lits = db_view(&s1.clauses)[ci].lits;
                let t = trail_view(&self.assignment);
                &&& 1 <= nf <= 2
                &&& nf <= lits.len()
                &&& forall|k: int| 0 <= k < nf ==> !t.contains(-(#[trigger] lits[k]))
                &&& nf == 1 ==> trail_view(&s1.assignment).contains(lits[0])
            }),
        ensures
            s1.watches_complete(),
    {
        reveal(watch_complete);
        let a = &self.assignment;
        let a1 = &s1.assignment;
        let t = trail_view(a);
        let t1 = trail_view(a1);
        let lv1 = trail_levels(a1);
        let ls = level_start_view(a);
        let p = self.propagated as int;
        let db = db_view(&self.clauses);
        let db1 = db_view(&s1.clauses);
        let lits = db1[ci].lits;
        lemma_asg_facts(a);
        lemma_asg_facts(a1);
        assert(ls.len() == 0);
        assert(forall|k: int| 0 <= k < t.len() ==> 0 <= #[trigger] trail_levels(a)[k] <= ls.len());
        assert forall|c: int| 0 <= c < db.len() && !(#[trigger] db[c]).deleted implies
            clause_watch_complete(t1, lv1, ls, p, db[c].lits) by {
            assert(clause_watch_complete(t, trail_levels(a), ls, p, db[c].lits));
            let lits_c = db[c].lits;
            if lits_c.len() < 2 {
                let k = choose|k: int| 0 <= k < t.len() && #[trigger] lits_c.contains(t[k]) && trail_levels(a)[k] == 0;
                assert(t1[k] == t[k]);
            } else {
                assert forall|j0: int, j1: int| #![trigger t1[j0], t1[j1]]
                    0 <= j0 < p && 0 <= j1 < p && t1[j0] == -lits_c[0] && t1[j1] == -lits_c[1]
                    implies clause_true_by_position(t1, lv1, ls, lits_c, later_position(j0, j1)) by {
                    let j = later_position(j0, j1);
                    assert(t1[j0] == t[j0] && t1[j1] == t[j1]);
                    assert(clause_true_by_position(t, trail_levels(a), ls, lits_c, j));
                    let k = choose|k: int| 0 <= k < t.len() && #[trigger] lits_c.contains(t[k]);
                    assert(t1[k] == t[k]);
                    assert(0 <= lv1[k] <= ls.len());
                }
            }
        }
        let ws = watch_lists(self.watches@);
        let ws1 = watch_lists(s1.watches@);
        assert forall|x: int, c: int| 2 <= x < ws1.len() && 0 <= c < db1.len() && !(#[trigger] db1[c]).deleted
            && db1[c].lits.len() >= 2 implies occ2(db1[c].lits, lit_of_index(x)) <= #[trigger] watch_count(ws1[x], c) by {
            if c < ci {
                assert(db1[c] == db[c]);
                assert(occ2(db[c].lits, lit_of_index(x)) <= watch_count(ws[x], c));
            }
        }
        assert forall|c: int| 0 <= c < db1.len() && !(#[trigger] db1[c]).deleted implies
            clause_watch_complete(t1, lv1, ls, p, db1[c].lits) by {
            if c < ci {
                assert(db1[c] == db[c]);
            } else if lits.len() < 2 {
                let k = choose|k: int| 0 <= k < t1.len() && t1[k] == lits[0];
                assert(lits.contains(t1[k]));
                assert(0 <= lv1[k] <= ls.len());
            } else {
                assert forall|j0: int, j1: int| #![trigger t1[j0], t1[j1]]
                    0 <= j0 < p && 0 <= j1 < p && t1[j0] == -lits[0] && t1[j1] == -lits[1]
                    implies clause_true_by_position(t1, lv1, ls, lits, later_position(j0, j1)) by {
                    assert(t1[j0] == t[j0] && t1[j1] == t[j1]);
                    if 0 < nf {
                        assert(t.contains(-lits[0]));
                    }
                    if 1 < nf {
                        assert(t.contains(-lits[1]));
                    }
                    let k = choose|k: int| 0 <= k < t1.len() && t1[k] == lits[0];
                    assert(lits.contains(t1[k]));
                    assert(0 <= lv1[k] <= ls.len());
                }
            }
        }
    }

    /// A clause whose every literal is false is a conflict.
    pub(crate) proof fn lemma_all_false(&self, ci: int)
        requires
            0 <= ci < db_view(&self.clauses).len(),
            !db_view(&self.clauses)[ci].deleted,
            forall|t: int| 0 <= t < db_view(&self.clauses)[ci].lits.len() ==>
                trail_view(&self.assignment).contains(-(#[trigger] db_view(&self.clauses)[ci].lits[t])),
        ensures
            conflict_wf(trail_view(&self.assignment), db_view(&self.clauses), ci),
    {
        let lits = db_view(&self.clauses)[ci].lits;
        let t = trail_view(&self.assignment);
        assert forall|m: int| lits.contains(m) implies exists|j: int| 0 <= j < t.len() && #[trigger] t[j] == -m by {
            let k = choose|k: int| 0 <= k < lits.len() && lits[k] == m;
            assert(t.contains(-lits[k]));
        }
    }

    /// A clause whose first literal is unassigned and whose others are false implies it.
    pub(crate) proof fn lemma_root_unit(&self, ci: int)
        requires
            0 <= ci < db_view(&self.clauses).len(),
            !db_view(&self.clauses)[ci].deleted,
            db_view(&self.clauses)[ci].lits.len() >= 1,
            !trail_view(&self.assignment).contains(db_view(&self.clauses)[ci].lits[0]),
            !trail_view(&self.assignment).contains(-db_view(&self.clauses)[ci].lits[0]),
            forall|t: int| 1 <= t < db_view(&self.clauses)[ci].lits.len() ==>
                trail_view(&self.assignment).contains(-(#[trigger] db_view(&self.clauses)[ci].lits[t])),
        ensures
            self.implied_by(db_view(&self.clauses)[ci].lits[0], ci),
    {
        let lits = db_view(&self.clauses)[ci].lits;
        let t = trail_view(&self.assignment);
        assert(lits.contains(lits[0]));
        assert forall|m: int| #[trigger] lits.contains(m) && m != lits[0] implies t.contains(-m) by {
            let k = choose|k: int| 0 <= k < lits.len() && lits[k] == m;
            assert(k != 0);
        }
    }

    /// Marking the variable of `lits[i]` used (`s1`, from `self`) keeps every variable used in
    /// `s0`, and makes the used variables those of `s0` and of the first `i + 1` literals.
    pub(crate) proof fn lemma_clause_var_used(&self, s1: &Internal, s0: &Internal, lits: Seq<i32>, i: int)
        requires
            0 <= i < lits.len(),
            self.used_set() == s0.used_set().union(lit_vars(lits.subrange(0, i))),
            forall|v: int| #[trigger] s0.is_used(v) ==> self.is_used(v),
            forall|k: int| 0 <= k < i ==> self.is_used(abs_lit(#[trigger] lits[k] as int)),
            s1.used_set() == self.used_set().insert(abs_lit(lits[i] as int)),
            forall|v: int| #[trigger] self.is_used(v) ==> s1.is_used(v),
        ensures
            s1.used_set() == s0.used_set().union(lit_vars(lits.subrange(0, i + 1))),
            forall|v: int| #[trigger] s0.is_used(v) ==> s1.is_used(v),
            forall|k: int| 0 <= k < i + 1 ==> s1.is_used(abs_lit(#[trigger] lits[k] as int)),
    {
        lemma_lit_vars_push(lits, i);
        assert(s1.used_set() =~= s0.used_set().union(lit_vars(lits.subrange(0, i + 1))));
        assert(s1.used_set().contains(abs_lit(lits[i] as int)));
        assert forall|k: int| 0 <= k < i + 1 implies s1.is_used(abs_lit(#[trigger] lits[k] as int)) by {
            if k < i {
                assert(self.is_used(abs_lit(lits[k] as int)));
            }
        }
        assert forall|v: int| #[trigger] s0.is_used(v) implies s1.is_used(v) by {
            assert(self.is_used(v));
        }
    }
}

} // verus!
