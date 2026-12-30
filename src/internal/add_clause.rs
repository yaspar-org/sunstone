// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Incremental clause addition: store verbatim, watch, root-propagate units.
//! Literals may be reordered within a clause; the clause as a set is what the
//! checker sees, and only that must stay fixed.

use super::{Internal, Reason, Watch, lit_index};
use crate::tracer::ProofRecorder;

verus! {
impl Internal {
    /// Add one clause at the next stable index. When the formula becomes inconsistent at level 0,
    /// we assign a value to root_conflict. Clauses are still stored for faithful indices.
    /// TODO : allow clause simplification and prove it is satisfiability preserving.
    pub(crate) fn add_clause(&mut self, lits: &[i32], tracer: &mut ProofRecorder<'_>)
        requires
            old(self).add_clause_pre(old(tracer), lits@),
        ensures
            final(self).add_clause_post(final(tracer), old(tracer), lits@),
            final(self).incremental.assumptions == old(self).incremental.assumptions,
            final(self).used_set() == old(self).used_set().union(lit_vars(lits@)),
            final(self).incremental.failed_core == old(self).incremental.failed_core,
            final(self).num_vars >= old(self).num_vars,
            final(self).notif_kept(old(self)),
    {
        let mut max_var = 0usize;
        for &lit in it: lits
            invariant
                max_var_inv(lits@, it.index() as int, max_var as int),
        {
            proof { assert(lit == lits@[it.index()]); }
            max_var = max_var.max(lit.unsigned_abs() as usize);
        }
        self.init_variables(max_var);
        proof {
            lemma_asg_facts(&old(self).assignment);
            lemma_asg_facts(&self.assignment);
        }
        let ghost after_init = *self;
        for &lit in it: lits
            invariant
                max_var_inv(lits@, lits@.len() as int, max_var as int),
                max_var as int <= self.num_vars,
                self.cdcl_invariant(),
                *self == (Internal { used: self.used, order: self.order, ..after_init }),
                after_init.watches_complete() ==> self.watches_complete(),
                self.used_set() == after_init.used_set().union(lit_vars(lits@.subrange(0, it.index() as int))),
                forall|v: int| #[trigger] after_init.is_used(v) ==> self.is_used(v),
                forall|k: int| 0 <= k < it.index() ==> self.is_used(abs_lit(#[trigger] lits@[k] as int)),
        {
            proof {
                assert(lit == lits@[it.index()]);
                assert(abs_lit(lit as int) <= max_var);
            }
            let ghost pre_mark = *self;
            self.mark_used(lit.unsigned_abs() as usize);
            proof { pre_mark.lemma_clause_var_used(self, &after_init, lits@, it.index() as int); }
        }
        proof {
            assert(lits@.subrange(0, lits@.len() as int) =~= lits@);
            assert(self.at_root());
            assert(self.proof_consistent(tracer));
        }
        let ghost pre_record = *self;
        proof { lemma_lits_wf_literals(lits@); }
        let ci = self.record_input(lits, lits, tracer); // record in the proof and add to clause DB
        proof {
            pre_record.lemma_record_inv(self, view_clause(lits@), view_clause(lits@));
            pre_record.lemma_root_after_push(self);
        }

        if self.root_conflict.is_some() {
            proof { pre_record.lemma_frame_trans(old(self), self); }
            return;
        }

        // Earlier clauses may already have assigned some of these literals at
        // the root, and propagation has moved past them, so a clause that
        // watched two false literals would never be visited again. Move up to
        // two non-false literals to the front and watch those. With one, the
        // clause is a root unit; with none, a root conflict.
        let ghost pre_reorder = *self;
        proof { lemma_reordered_refl(db_view(&self.clauses)); }
        let mut non_false = 0;
        for k in 0..lits.len()
            invariant_except_break
                non_false < 2,
            invariant
                self.non_false_inv(&pre_reorder, ci as int, lits@.len() as int, non_false as int, k as int),
            ensures
                self.non_false_done(&pre_reorder, ci as int, lits@.len() as int, non_false as int),
        {
            proof { self.lemma_clause_lit(ci as int, k as int); }
            if self.assignment.value(self.clauses.lit(ci, k)) >= 0 {
                let ghost pre_swap = *self;
                self.clauses.swap(ci, non_false, k);
                proof { pre_swap.lemma_swap_unwatched(self, &pre_reorder, ci as int, non_false as int, k as int); }
                non_false += 1;
                if non_false == 2 {
                    break;
                }
            }
        }
        proof {
            self.lemma_unwatched_inv(&pre_reorder, ci as int);
            lemma_reordered_consistent(db_view(&pre_reorder.clauses), db_view(&self.clauses), tracer.steps());
        }
        if lits.len() >= 2 {
            proof {
                self.lemma_clause_lit(ci as int, 0);
                self.lemma_clause_lit(ci as int, 1);
                lemma_db_len_bound(&self.clauses);
            }
            let l0 = self.clauses.lit(ci, 0);
            let l1 = self.clauses.lit(ci, 1);
            let binary = lits.len() == 2;
            proof {
                lemma_lit_index_range(l0 as int, self.num_vars as int);
                lemma_lit_index_range(l1 as int, self.num_vars as int);
            }
            let ghost (pre_push_lists, pre_push_watches) = (watch_lists(self.watches@), self.watches@);
            let w0 = Watch::new(l1, ci, binary);
            let w1 = Watch::new(l0, ci, binary);
            self.watches[lit_index(l0)].push(w0);
            let ghost (after_first_push_lists, after_first_push_watches) = (watch_lists(self.watches@), self.watches@);
            self.watches[lit_index(l1)].push(w1);
            proof {
                let x0 = lit_index_spec(l0 as int);
                let x1 = lit_index_spec(l1 as int);
                assert(after_first_push_lists =~= pre_push_lists.update(x0, pre_push_lists[x0].push(w0)));
                assert(watch_lists(self.watches@) =~= after_first_push_lists.update(x1, after_first_push_lists[x1].push(w1)));
                lemma_watch_new_clause(pre_push_lists, db_view(&self.clauses), ci as int, l0 as int, l1 as int, w0, w1);
                lemma_watched_counts(pre_push_watches, after_first_push_watches, self.watches@, ci as int, db_view(&self.clauses)[ci as int].lits, w0, w1);
            }
        }
        let ghost after_watch = *self;
        proof {
            let lits1 = db_view(&self.clauses)[ci as int].lits;
            if old(self).root_conflict is None
                && (non_false == 2 || (non_false == 1 && trail_view(&self.assignment).contains(lits1[0]))) {
                pre_record.lemma_added_complete(self, ci as int, non_false as int);
            }
        }

        match non_false {
            // every literal is false (or the clause is empty)
            0 => {
                proof { self.lemma_all_false(ci as int); }
                self.root_conflict = Some(ci)
            },
            1 => {
                proof { self.lemma_clause_lit(ci as int, 0); }
                let l = self.clauses.lit(ci, 0);
                // unit under the root assignment (otherwise the one non-false
                // literal is true and the clause is satisfied)
                if self.assignment.value(l) == 0 {
                    proof {
                        lemma_unset(&self.assignment, l as int);
                        self.lemma_root_unit(ci as int);
                    }
                    self.assign(l, Reason::Clause(ci));
                    proof {
                        assert(trail_view(&self.assignment).contains(l as int)) by {
                            assert(trail_view(&self.assignment).last() == l as int);
                        }
                        pre_record.lemma_added_complete(self, ci as int, non_false as int);
                    }
                    let ghost (pre_propagate_assignment, pre_propagate_db) = (self.assignment, db_view(&self.clauses));
                    self.root_conflict = self.propagate();
                    proof {
                        lemma_asg_facts(&pre_propagate_assignment);
                        lemma_asg_facts(&self.assignment);
                        lemma_reordered_consistent(pre_propagate_db, db_view(&self.clauses), tracer.steps());
                    }
                }
            }
            _ => {}
        }
        proof { pre_record.lemma_frame_trans(old(self), self); }
    }
}
} // verus!

verus! {
impl Internal {
    /// Record an input clause `lits` in the proof and add it to the clause DB under the same ID,
    /// with its literals in the order of `stored`.
    pub(crate) fn record_input(&mut self, lits: &[i32], stored: &[i32], tracer: &mut ProofRecorder<'_>) -> (ci: usize)
        requires
            old(self).proof_consistent(old(tracer)),
            literals_only(view_clause(lits@)),
            same_lits(view_clause(stored@), view_clause(lits@)),
        ensures
            final(self).record_input_post(old(self), final(tracer), old(tracer), lits@, stored@, ci as int),
    {
        let ghost (pre_record_db, pre_record_steps) = (db_view(&self.clauses), tracer.steps());
        let id = self.fresh_clause_id();
        tracer.add_original(id, lits);
        let ci = self.clauses.push(stored, false, 0, id);
        proof {
            lemma_record_clause(pre_record_db, pre_record_steps, tracer.steps().last(), view_clause(stored@), false);
            lemma_push_step(pre_record_steps, tracer.steps().last());
        }
        ci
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
use crate::tracer::*;
#[allow(unused_imports)]
use crate::proof::refutation::*;
#[allow(unused_imports)]
use crate::proof::trail::*;

/// No literal of `lits` is `0` or `i32::MIN`.
pub(crate) open spec fn lits_wf(lits: Seq<i32>) -> bool {
    forall|k: int| 0 <= k < lits.len() ==> #[trigger] lits[k] != 0 && lits[k] != i32::MIN
}

/// The input clause `c` is recorded since `rec0`: it is the next original clause and the next
/// clause of the proof, and the late-input flag is unchanged when no derived clause came before.
pub(crate) open spec fn input_recorded_from(rec: &ProofRecorder<'_>, rec0: &ProofRecorder<'_>, c: Clause) -> bool {
    &&& originals(rec.steps()) == originals(rec0.steps()).push(c)
    &&& proof_clauses(rec.steps()) == proof_clauses(rec0.steps()).push(c)
    &&& proof_clauses(rec0.steps()).len() == originals(rec0.steps()).len()
        ==> rec.late_inputs() == rec0.late_inputs()
}

/// The scan of `lits` for the largest variable, at `i`: `max` is the largest variable of the
/// first `i` literals, and fits a solver variable.
#[verifier::inline]
pub(crate) open spec fn max_var_inv(lits: Seq<i32>, i: int, max: int) -> bool {
    &&& max < 0x8000_0000
    &&& lits_wf(lits)
    &&& forall|k: int| 0 <= k < i ==> abs_lit(#[trigger] lits[k] as int) <= max
}

impl Internal {
    /// What `add_clause` needs: the invariant and a consistent proof, at the root, and literals
    /// that are not `0` or `i32::MIN`.
    pub(crate) open spec fn add_clause_pre(&self, rec: &ProofRecorder<'_>, lits: Seq<i32>) -> bool {
        &&& self.cdcl_invariant()
        &&& self.watches_complete_unless_refuted()
        &&& self.proof_consistent(rec)
        &&& self.at_root()
        &&& lits_wf(lits)
    }

    /// What `add_clause` guarantees: the invariant and a consistent proof, still at the root, with
    /// `lits` recorded as the next input clause.
    pub(crate) open spec fn add_clause_post(&self, rec: &ProofRecorder<'_>, rec0: &ProofRecorder<'_>, lits: Seq<i32>) -> bool {
        &&& self.cdcl_invariant()
        &&& self.watches_complete_unless_refuted()
        &&& self.proof_consistent(rec)
        &&& self.at_root()
        &&& input_recorded_from(rec, rec0, view_clause(lits))
    }

    /// What `record_input` guarantees, from `old`: the proof stays consistent with `lits` recorded
    /// as the next input clause, and only the clause DB (with `stored` appended as clause `ci`) and
    /// the clause ID counter changed.
    pub(crate) open spec fn record_input_post(
        &self,
        old: &Internal,
        rec: &ProofRecorder<'_>,
        rec0: &ProofRecorder<'_>,
        lits: Seq<i32>,
        stored: Seq<i32>,
        ci: int,
    ) -> bool {
        &&& self.proof_consistent(rec)
        &&& ci == db_view(&old.clauses).len()
        &&& input_recorded_from(rec, rec0, view_clause(lits))
        &&& *self == (Internal { clauses: self.clauses, next_clause_id: self.next_clause_id, ..*old })
        &&& db_wf(&self.clauses)
        &&& db_view(&self.clauses) == db_view(&old.clauses).push(db_view(&self.clauses).last())
        &&& db_view(&self.clauses).last().lits == view_clause(stored)
        &&& !db_view(&self.clauses).last().deleted
    }

    /// Literals `lo..hi` of clause `c` are not false.
    pub(crate) open spec fn lits_not_false(&self, c: int, lo: int, hi: int) -> bool {
        forall|t: int| lo <= t < hi ==>
            !trail_view(&self.assignment).contains(-(#[trigger] db_view(&self.clauses)[c].lits[t]))
    }

    /// The scan of the new clause `ci` (of `len` literals) for non-false literals, at `k`: only
    /// `ci` is reordered since `s2`, the first `nf` literals are not false, and while fewer than
    /// two are found, the literals from `nf` to `k` are false.
    #[verifier::inline]
    pub(crate) open spec fn non_false_inv(&self, s2: &Internal, ci: int, len: int, nf: int, k: int) -> bool {
        &&& nf <= k <= len
        &&& self.unwatched_reorder(s2, ci)
        &&& ci == db_view(&s2.clauses).len() - 1
        &&& !db_view(&self.clauses)[ci].deleted
        &&& len == db_view(&self.clauses)[ci].lits.len()
        &&& self.lits_not_false(ci, 0, nf)
        &&& nf < 2 ==> self.lits_false(ci, nf, k)
    }

    /// The scan ends with at most two non-false literals in front, and when fewer than two, all
    /// the others false.
    #[verifier::inline]
    pub(crate) open spec fn non_false_done(&self, s2: &Internal, ci: int, len: int, nf: int) -> bool {
        &&& nf <= 2
        &&& nf <= len
        &&& self.unwatched_reorder(s2, ci)
        &&& self.lits_not_false(ci, 0, nf)
        &&& nf < 2 ==> self.lits_false(ci, nf, len)
    }

    /// At the root, with any root conflict false.
    pub(crate) open spec fn at_root(&self) -> bool {
        &&& cur_level_view(&self.assignment) == 0
        &&& self.root_conflict matches Some(c) ==> conflict_wf(
            trail_view(&self.assignment),
            db_view(&self.clauses),
            c as int,
        )
    }

    /// Only the literals of clause `ci` (the newest, which no watch names) are reordered since
    /// `s2`.
    pub(crate) open spec fn unwatched_reorder(&self, s2: &Internal, ci: int) -> bool {
        &&& *self == (Internal { clauses: self.clauses, ..*s2 })
        &&& db_wf(&self.clauses)
        &&& s2.cdcl_invariant()
        &&& 0 <= ci < db_view(&s2.clauses).len()
        &&& forall|x: int, p: int| 0 <= x < s2.watches@.len() && 0 <= p < s2.watches@[x]@.len()
            ==> (#[trigger] s2.watches@[x]@[p]).spec_clause() < ci
        &&& db_reordered(db_view(&s2.clauses), db_view(&self.clauses))
        &&& db_view(&self.clauses)[ci].lits.len() == db_view(&s2.clauses)[ci].lits.len()
        &&& forall|cj: int| 0 <= cj < db_view(&s2.clauses).len() && cj != ci ==>
            #[trigger] db_view(&self.clauses)[cj] == db_view(&s2.clauses)[cj]
    }
}
} // verus!

// The lemmas for this file are in `src/proof/internal/add_clause.rs`.
#[allow(unused_imports)]
pub(crate) use crate::proof::internal::add_clause::*;
