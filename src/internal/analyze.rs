// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! 1-UIP conflict analysis and proof emission.

use super::{Internal, Reason};

impl Internal {
    /// LBD (glue): number of distinct decision levels among the literals.
    pub(crate) fn lbd_of(&self, lits: &[i32]) -> u32 {
        let mut levels: Vec<u32> = lits
            .iter()
            .map(|&l| self.assignment.level_of(l.unsigned_abs() as usize))
            .collect();
        levels.sort_unstable();
        levels.dedup();
        levels.len() as u32
    }
}

use vstd::prelude::*;

verus! {
#[allow(unused_imports)]
use super::assignment::*;
#[allow(unused_imports)]
use super::clausedb::*;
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
use super::heap::*;
#[allow(unused_imports)]
use super::*;

/// What conflict analysis learned from one conflict.
pub(crate) struct Learned {
    /// The learned clause. The asserting literal (a unique implication point at the conflict
    /// level; the code stops at the first one, the proof only uses that it is one) is last.
    pub clause: Vec<i32>,
    /// Highest decision level among the non-asserting literals.
    /// Backjumping to here makes the clause a unit.
    pub backjump_level: u32,
    /// LBD (distinct decision levels in the clause)
    pub lbd: u32,
    /// Proof IDs of the clauses resolved in LRUP propagation order.
    /// The conflict clause is last.
    pub antecedents: Vec<i64>,
}

impl Internal {
    pub(crate) fn analyze(&mut self, conflict: usize) -> (learned: Learned)
        requires
            old(self).cdcl_invariant(),
            analyze_pre(old(self), conflict as int),
            cur_level_view(&old(self).assignment) >= 1,
        ensures
            final(self).cdcl_invariant(),
            final(self).analyze_post(old(self), conflict as int, &learned),
    {
        let ghost start = analysis_view(self);
        proof { lemma_trail_i32(&self.assignment); }
        let level = self.assignment.cur_level();
        // increment the generation. in really long running solves we could see this overflow. if
        // this is about to happen then just start over: clear the stamps and go back to 1.
        match self.seen_gen.checked_add(1) {
            Some(g) => self.seen_gen = g,
            None => {
                self.seen_stamp = vec![0; self.seen_stamp.len()];
                self.seen_gen = 1;
            }
        }
        let g = self.seen_gen;
        let mut learned: Vec<i32> = Vec::new(); // literals below the current level
        let mut reason_ids: Vec<i64> = Vec::new();
        let head = conflict;
        let mut counter = 0u32; // seen literals at the current level, not yet resolved
        let mut ti = self.assignment.trail_len(); // trail cursor, walked backward

        let mut clause_idx = conflict;
        let mut pivot: Option<i32> = None; // literal being resolved out this round
        self.clauses.bump_act(conflict);
        let ghost mut sm: Set<int> = Set::empty();
        let ghost mut xs: Set<int> = Set::empty();
        let ghost mut ps: Set<int> = Set::empty();
        let ghost mut rp: Seq<int> = Seq::empty();
        loop
            invariant_except_break
                self.marks_inv(start, g, sm, xs, ps, counter, learned@),
                cursor_inv(start, conflict as int, sm, xs, ps, rp, ti as int, counter, clause_idx, pivot),
                citations_inv(start, sm, xs, rp, reason_ids@),
            invariant
                self.analyze_loop_inv(old(self), start, level, g, conflict as int),
            ensures
                resolve_done(start, conflict as int, learned@, rp, reason_ids@),
            decreases ti,
        {
            let clen = self.clauses.clause_len(clause_idx);
            let ghost bound: int = ti as int;
            let ghost has_piv: bool = rp.len() > 0;
            let ghost pivot_lit: int = if rp.len() > 0 { start.trail[rp.last()] } else { 0int };
            let ghost (sm0, xs0, ti_start) = (sm, xs, ti as int);
            proof { lemma_round_reason(start, xs, rp); }
            // Resolve: fold in the current clause's literals (skip the pivot).
            // Index by position so no borrow of `self.clauses` is held across
            // the `bump_var` mutation (avoids cloning the clause each round).
            for k in 0..clen
                invariant
                    self.analyze_loop_inv(old(self), start, level, g, conflict as int),
                    self.marks_inv(start, g, sm, xs, ps, counter, learned@),
                    cursor_inv(start, conflict as int, sm, xs, ps, rp, ti as int, counter, clause_idx, pivot),
                    fold_inv(start, rp, sm0, xs0, sm, xs, clause_idx, clen, bound, ti as int, has_piv, pivot_lit, k as int),
            {
                let l = self.clauses.lit(clause_idx, k);
                let v = l.unsigned_abs() as usize;
                let ghost (lit_i, seen_before) = (l as int, (self.seen_stamp@[v as int] == g));
                let ghost (is_pivot, sm_iter) = ((pivot == Some(l)), sm);
                proof {
                    assert(start.db[clause_idx as int].lits[k as int] == lit_i);
                    assert(start.db[clause_idx as int].lits.contains(lit_i));
                    lemma_fold_lit_var(start, xs, rp, clause_idx as int, bound, has_piv, pivot_lit, lit_i, self.seen_stamp.len() as int);
                }
                if self.seen_stamp[v] != g && Some(l) != pivot {
                    proof {
                        assert(!(has_piv && lit_i == pivot_lit)) by {
                            if has_piv {
                                assert(l != start.trail[rp.last()] as i32);
                            }
                        }
                    }
                    let ghost jp = choose|j: int| 0 <= j < bound && start.trail[j] == -lit_i;
                    let ghost (sm_in, xs_in) = (sm, xs);
                    let ghost stamps_in = self.seen_stamp@;
                    proof { lemma_fresh_position(start, sm, xs, rp, self.seen_stamp@, g, bound, jp, v as int); }
                    self.seen_stamp[v] = g;
                    self.bump_var(v);
                    proof {
                        sm = sm.insert(jp);
                        xs = xs.insert(jp);
                        lemma_mark_position(start, conflict as int, sm_in, xs_in, rp, jp, stamps_in, self.seen_stamp@, v as int, g);
                    }
                    let ghost (ps_in, learned_in) = (ps, learned@);
                    proof { assert(start.levels[jp] == level_view(&self.assignment, abs_lit(start.trail[jp]))); }
                    if self.assignment.level_of(v) == level {
                        proof {
                            assert(start.levels[jp] == start.cur);
                            ps = ps.insert(jp);
                            lemma_pending_insert(start, sm_in, xs, ps_in, jp, learned@);
                        }
                        counter += 1;
                    } else {
                        learned.push(l);
                        proof { lemma_learned_push(start, sm_in, ps, jp, learned_in, l); }
                    }
                }
                proof { lemma_lit_folded(&self.assignment, start, rp, sm_iter, sm, bound, has_piv, pivot_lit, pivot, l, start.db[clause_idx as int].lits, k as int, seen_before); }
            }
            let ghost (smf, psf, rpf) = (sm, ps, rp);
            proof {
                assert(trail_sound(start.trail, start.reasons, start.db));
                lemma_fold_done(
                    start.trail, start.reasons, start.db, start.levels, start.cur, conflict as int, clause_idx as int, rp,
                    smf, psf, xs, bound, has_piv, pivot_lit,
                );
                assert(psf.len() > 0);
                vstd::set::lemma_set_choose_len(psf);
                assert(psf.contains(psf.choose()));
                assert(psf.choose() < ti_start);
            }
            // Walk back to the most recent seen literal at the current level.
            loop
                invariant_except_break
                    walk_back_inv(psf, ti as int, ti_start),
                invariant
                    self.analyze_loop_inv(old(self), start, level, g, conflict as int),
                    self.marks_inv(start, g, smf, xs, psf, counter, learned@),
                    ti_start <= start.trail.len(),
                    forall|j: int| #[trigger] psf.contains(j) ==> j < ti_start,
                ensures
                    walk_back_done(psf, ti as int, ti_start),
                decreases ti,
            {
                proof {
                    let j0 = choose|j: int| psf.contains(j) && j < ti;
                    assert(smf.contains(j0));
                    assert(xs.contains(j0));
                }
                ti -= 1;
                let cand = self.assignment.trail()[ti];
                let v = cand.unsigned_abs() as usize;
                proof {
                    assert(cand as int == start.trail[ti as int]);
                    assert(abs_lit(start.trail[ti as int]) < self.seen_stamp.len());
                    assert(v as int == abs_lit(start.trail[ti as int]));
                    assert(start.levels[ti as int] == level_view(&self.assignment, v as int));
                }
                if self.seen_stamp[v] == g && self.assignment.level_of(v) == level {
                    proof {
                        assert(marked(start.trail, smf, v as int));
                        let j = choose|j: int| #[trigger] smf.contains(j) && 0 <= j < start.trail.len() && abs_lit(start.trail[j]) == v as int;
                        lemma_pos_unique(start.trail, j, ti as int);
                        assert(smf.contains(ti as int));
                        assert(start.levels[ti as int] == start.cur);
                    }
                    break;
                }
                proof {
                    // not pending: a pending position is marked and at the current level
                    if psf.contains(ti as int) {
                        assert(smf.contains(ti as int));
                        assert(marked(start.trail, smf, v as int));
                        assert(start.levels[ti as int] == start.cur);
                    }
                }
            }
            let p = self.assignment.trail()[ti];
            let pv = p.unsigned_abs() as usize;
            let ghost stamps_before = self.seen_stamp@;
            proof {
                assert(p as int == start.trail[ti as int]);
                assert(pv as int == abs_lit(start.trail[ti as int]));
                assert(pv < self.seen_stamp.len());
                assert(p > i32::MIN);
                assert(smf.contains(ti as int));
                assert(trail_sound(start.trail, start.reasons, start.db));
            }
            self.seen_stamp[pv] = g.wrapping_sub(1); // unmark the pivot
            proof {
                assert(self.seen_stamp@ == stamps_before.update(pv as int, (g - 1) as u32));
                lemma_unmark_stamps(start.trail, smf, ti as int, stamps_before, self.seen_stamp@, pv as int, g);
                sm = smf.remove(ti as int);
                ps = psf.remove(ti as int);
                vstd::set::lemma_set_remove_len(psf, ti as int);
                vstd::set::lemma_set_contains_len(psf, ti as int);
            }
            counter -= 1;
            if counter == 0 {
                let ghost learned_in = learned@;
                learned.push(-p); // 1-UIP: assert the negation of the UIP literal
                proof {
                    assert(learned@.last() == -p);
                    assert(start.trail[ti as int] == -(learned@.last() as int));
                    assert forall|t: int| 0 <= t < learned@.len() - 1 implies
                        false_below(start.trail, start.levels, start.cur, #[trigger] learned@[t] as int) by {
                        assert(learned@[t] == learned_in[t]);
                    }
                    vstd::set::lemma_set_remove_len(psf, ti as int);
                    lemma_uip_done(start.trail, smf, psf, xs, ti as int, learned_in, learned@);
                    assert(closed(start.trail, start.reasons, start.db, conflict as int, smf, xs));
                }
                break;
            }
            // Resolve on p against its reason clause (which contains p). The
            // running clause contains -p, so the checker pivot is -p.
            match self.assignment.reason_of(pv) {
                Reason::Clause(rc) => {
                    proof {
                        assert(start.reasons[ti as int] == reason_index(reason_view(&self.assignment, abs_lit(start.trail[ti as int]))));
                        assert(start.reasons[ti as int] == rc as int);
                        assert(start.reasons[ti as int] != -1);
                        assert(reason_ok(start.trail, start.reasons, start.db, ti as int));
                    }
                    reason_ids.push(self.clauses.id(rc));
                    self.clauses.bump_act(rc);
                    clause_idx = rc;
                    pivot = Some(p);
                    proof {
                        lemma_resolve_rp(start.trail, start.reasons, start.db, rpf, smf, psf, xs, ti as int, ti_start);
                        rp = rpf.push(ti as int);
                    }
                }
                Reason::Decision => {
                    proof {
                        // Unreachable: another literal of the current level is still pending, at
                        // a position below the pivot, but a decision comes first in its level.
                        assert(start.reasons[ti as int] == -1);
                        lemma_pivot_not_decision(start, smf, xs, psf, ti as int, ti_start);
                    }
                    unreachable!("UIP not reached before a decision")
                }
            }
        }

        // Backjump level: highest level among the non-asserting literals.
        let mut backjump_level = 0u32;
        let n = learned.len();
        proof { lemma_learned_vars(start, learned@, num_vars_view(&self.assignment)); }
        let prefix = &learned[..n - 1];
        proof {
            lemma_asg_facts(&self.assignment);
            assert forall|t: int| 0 <= t < prefix@.len() implies
                false_below(start.trail, start.levels, start.cur, #[trigger] prefix@[t] as int) by {
                assert(prefix@[t] == learned@[t]);
            }
        }
        for &lit in it: prefix
            invariant
                self.analyze_loop_inv(old(self), start, level, g, conflict as int),
                self.backjump_inv(start, prefix@, it.index() as int, backjump_level as int),
        {
            proof {
                assert(lit == prefix@[it.index()]);
                lemma_asg_facts(&self.assignment);
            }
            let lvl = self.assignment.level_of(lit.unsigned_abs() as usize);
            let ghost bj_before = backjump_level;
            proof {
                let j = choose|j: int| 0 <= j < start.trail.len() && start.trail[j] == -(lit as int) && start.levels[j] != start.cur;
                assert(abs_lit(start.trail[j]) == abs_lit(lit as int));
                assert(start.levels[j] == lvl as int);
            }
            if lvl > backjump_level {
                backjump_level = lvl;
            }
            proof {
                let jl = choose|j: int| 0 <= j < start.trail.len() && start.trail[j] == -(lit as int) && start.levels[j] != start.cur;
                assert(start.levels[jl] <= backjump_level);
                lemma_raise_backjump(start, prefix@, it.index() as int, bj_before as int, backjump_level as int);
            }
        }
        proof {
            assert forall|k: int| 0 <= k < learned@.len() - 1 implies
                false_upto(start.trail, start.levels, #[trigger] learned@[k] as int, backjump_level as int) by {
                assert(learned@[k] == prefix@[k]);
            }
        }

        let lbd = self.lbd_of(&learned);

        // Reasons were visited from the conflict toward the UIP. LRUP checks
        // unit propagation in the opposite order, followed by the conflict.
        let ghost ids_before = reason_ids@;
        reason_ids.reverse();
        reason_ids.push(self.clauses.id(head));
        proof {
            lemma_done_justified(start.trail, start.reasons, start.db, conflict as int, view_clause(learned@), rp, ids_before);
            assert(reason_ids@ == ids_before.reverse().push(start.db[conflict as int].id as i64));
            lemma_analyze_inv(old(self), self);
        }

        Learned {
            clause: learned,
            backjump_level,
            lbd,
            antecedents: reason_ids,
        }
    }
}

/// `lbd_of` only computes a heuristic number.
#[allow(unsafe_code)]
pub(crate) assume_specification[ Internal::lbd_of ](s: &Internal, lits: &[i32]) -> (lbd: u32);

/// `m` is false by a trail position not at the current level.
pub(crate) open spec fn false_below(trail: Seq<int>, levels: Seq<int>, cur: int, m: int) -> bool {
    exists|j: int| 0 <= j < trail.len() && trail[j] == -m && levels[j] != cur
}

/// After backjumping to `bj`, the clause `c` asserts its last literal: the last literal is false at
/// the current level, every other literal is false at a level up to `bj`, and `bj` is below the
/// current level.
pub(crate) open spec fn asserts_after_backjump(trail: Seq<int>, levels: Seq<int>, cur: int, c: Seq<i32>, bj: int) -> bool {
    &&& c.len() >= 1
    &&& bj < cur
    &&& exists|j: int| 0 <= j < trail.len() && trail[j] == -(c.last() as int) && levels[j] == cur
    &&& forall|k: int| 0 <= k < c.len() - 1 ==> false_upto(trail, levels, #[trigger] c[k] as int, bj)
}

/// `m` is false by a trail position at a level up to `l`.
pub(crate) open spec fn false_upto(trail: Seq<int>, levels: Seq<int>, m: int, l: int) -> bool {
    exists|j: int| 0 <= j < trail.len() && #[trigger] trail[j] == -m && levels[j] <= l
}

impl Internal {
    /// What conflict analysis leaves alone: the watches, the variables and learned clauses, the
    /// phases, the root conflict and the incremental state; the activities keep their size and the
    /// decision heap stays well formed.
    pub(crate) open spec fn analyze_frame(&self, old: &Internal) -> bool {
        &&& self.watches == old.watches
        &&& self.num_vars == old.num_vars
        &&& self.learned == old.learned
        &&& self.phase == old.phase
        &&& self.used == old.used
        &&& self.root_conflict == old.root_conflict
        &&& self.propagated == old.propagated
        &&& self.activity@.len() == old.activity@.len()
        &&& decision_heap_wf(&self.order, old.num_vars + 1)
        &&& same_vars_in_heap(&self.order, &old.order)
        &&& self.incremental == old.incremental
        &&& self.search_state == old.search_state
    }
}

/// What `analyze` needs: the trail is sound, the conflict clause is false under it and has a
/// literal at the current decision level, and the per-variable arrays cover every variable.
pub(crate) open spec fn analyze_pre(s: &Internal, k: int) -> bool {
    let trail = trail_view(&s.assignment);
    let db = db_view(&s.clauses);
    &&& s.trail_ok()
    &&& db_wf(&s.clauses)
    &&& 0 <= k < db.len()
    &&& !db[k].deleted
    &&& forall|m: int| #[trigger] db[k].lits.contains(m) ==>
        exists|j: int| 0 <= j < trail.len() && #[trigger] trail[j] == -m
    &&& exists|j: int| 0 <= j < trail.len() && #[trigger] db[k].lits.contains(-trail[j])
        && trail_levels(&s.assignment)[j] == cur_level_view(&s.assignment)
    &&& s.seen_stamp.len() == s.activity.len()
    &&& forall|j: int| 0 <= j < trail.len() ==> abs_lit(#[trigger] trail[j]) < s.seen_stamp.len()
    &&& forall|v: int| 0 <= v < s.seen_stamp.len() ==> s.seen_stamp@[v] <= s.seen_gen
}

// The loop invariants and loop exits below are `#[verifier::inline]`: the solver sees their
// conjuncts as if written in the loop. As separate spec functions they made `analyze` take about
// 70% more solver work to verify.

/// The trail, its reasons and levels, the clause DB and the current decision level, as conflict
/// analysis found them. Analysis changes none of them.
#[allow(dead_code)]
pub(crate) ghost struct AnalysisView {
    pub trail: Seq<int>,
    pub reasons: Seq<int>,
    pub levels: Seq<int>,
    pub db: Seq<ClauseEntry>,
    pub cur: int,
}

/// The `AnalysisView` of a search state.
pub(crate) open spec fn analysis_view(s: &Internal) -> AnalysisView {
    AnalysisView {
        trail: trail_view(&s.assignment),
        reasons: trail_reasons(&s.assignment),
        levels: trail_levels(&s.assignment),
        db: db_view(&s.clauses),
        cur: cur_level_view(&s.assignment),
    }
}

impl Internal {
    /// What `analyze` guarantees, starting from `old` with conflict clause `conflict`:
    /// - the trail, clauses and the rest of the frame are unchanged;
    /// - the learned clause is nonempty, names only known variables, and asserts its last literal
    ///   after backjumping to `learned.backjump_level`;
    /// - the clause and its citations are justified by the trail (`learn_justified`);
    /// - the seen stamps keep their size and stay at most the generation.
    pub(crate) open spec fn analyze_post(&self, old: &Internal, conflict: int, learned: &Learned) -> bool {
        let trail = trail_view(&old.assignment);
        &&& self.analyze_frame(old)
        &&& asserts_after_backjump(
            trail,
            trail_levels(&old.assignment),
            cur_level_view(&old.assignment),
            learned.clause@,
            learned.backjump_level as int,
        )
        &&& self.assignment == old.assignment
        &&& db_view(&self.clauses) == db_view(&old.clauses)
        &&& self.next_clause_id == old.next_clause_id
        &&& db_wf(&self.clauses)
        &&& learned.clause@.len() >= 1
        &&& forall|k: int| 0 <= k < learned.clause@.len() ==>
            abs_lit(#[trigger] learned.clause@[k] as int) < num_vars_view(&self.assignment)
        &&& self.seen_stamp.len() == old.seen_stamp.len()
        &&& self.activity.len() == old.activity.len()
        &&& forall|v: int| 0 <= v < self.seen_stamp.len() ==> self.seen_stamp@[v] <= self.seen_gen
        &&& learn_justified(
            trail,
            trail_reasons(&old.assignment),
            db_view(&old.clauses),
            conflict,
            view_clause(learned.clause@),
            learned.antecedents@,
        )
    }

    /// What every loop of `analyze` keeps, from the start state `s0`:
    /// - `start` is the view of `s0`, at decision level `level`, and `analyze_pre` holds for `s0`;
    /// - the assignment, clauses and frame are unchanged;
    /// - the seen generation is `g`, and no stamp is above it.
    #[verifier::inline]
    pub(crate) open spec fn analyze_loop_inv(&self, s0: &Internal, start: AnalysisView, level: u32, g: u32, conflict: int) -> bool {
        &&& start == analysis_view(s0)
        &&& start.cur == level as int
        &&& g >= 1
        &&& analyze_pre(s0, conflict)
        &&& self.assignment == s0.assignment
        &&& self.analyze_frame(s0)
        &&& s0.activity@.len() == s0.num_vars + 1
        &&& db_view(&self.clauses) == start.db
        &&& start.trail == trail_view(&self.assignment)
        &&& start.reasons == trail_reasons(&self.assignment)
        &&& start.levels == trail_levels(&self.assignment)
        &&& start.cur == cur_level_view(&self.assignment)
        &&& self.seen_stamp.len() == s0.seen_stamp.len()
        &&& self.activity.len() == s0.activity.len()
        &&& self.seen_gen == g
        &&& self.next_clause_id == s0.next_clause_id
        &&& db_wf(&self.clauses)
        &&& forall|v: int| 0 <= v < self.seen_stamp.len() ==> self.seen_stamp@[v] <= g
    }

    /// The marks of conflict analysis:
    /// - a variable's stamp is `g` exactly when one of its trail positions is in `sm`;
    /// - `sm` (marked) is within `xs` (all positions seen), which are trail positions;
    /// - `ps` (pending) are the marked positions at the current level, and `counter` counts them;
    /// - `learned` holds the negations of the other marked positions, each false below the current
    ///   level.
    #[verifier::inline]
    pub(crate) open spec fn marks_inv(
        &self,
        start: AnalysisView,
        g: u32,
        sm: Set<int>,
        xs: Set<int>,
        ps: Set<int>,
        counter: u32,
        learned: Seq<i32>,
    ) -> bool {
        &&& forall|t: int| 0 <= t < learned.len() ==>
            false_below(start.trail, start.levels, start.cur, #[trigger] learned[t] as int)
        &&& forall|v: int| 0 <= v < self.seen_stamp.len() ==>
            ((self.seen_stamp@[v] == g) <==> marked(start.trail, sm, v))
        &&& sm.subset_of(xs)
        &&& forall|j: int| #[trigger] xs.contains(j) ==> 0 <= j < start.trail.len()
        &&& ps.subset_of(sm)
        &&& forall|j: int| #[trigger] sm.contains(j) ==> (ps.contains(j) <==> start.levels[j] == start.cur)
        &&& counter as int == ps.len()
        &&& forall|m: int| #[trigger] view_clause(learned).contains(m) <==>
            exists|j: int| #![trigger sm.contains(j)] #![trigger ps.contains(j)] sm.contains(j) && !ps.contains(j) && m == -start.trail[j]
    }

    /// The backjump level `bj` so far is below the current level and covers the first `i`
    /// literals of `prefix` (the learned clause without its asserting literal).
    #[verifier::inline]
    pub(crate) open spec fn backjump_inv(&self, start: AnalysisView, prefix: Seq<i32>, i: int, bj: int) -> bool {
        &&& forall|k: int| 0 <= k < prefix.len() ==>
            abs_lit(#[trigger] prefix[k] as int) < num_vars_view(&self.assignment)
        &&& start.cur >= 1
        &&& asg_wf(&self.assignment)
        &&& bj < start.cur
        &&& forall|t: int| 0 <= t < prefix.len() ==>
            false_below(start.trail, start.levels, start.cur, #[trigger] prefix[t] as int)
        &&& forall|t: int| 0 <= t < i ==>
            false_upto(start.trail, start.levels, #[trigger] prefix[t] as int, bj)
    }
}

/// The trail cursor `ti` and the resolved positions `rp`:
/// - `rp` is decreasing and holds the seen positions that are no longer marked;
/// - `ti` is the last resolved position (the trail length before the first), every pending
///   position is below it and every resolved one at or above it;
/// - every resolved position except the last one is justified by `xs`;
/// - the clause `ci` to fold next is the conflict clause or the reason of the last resolved
///   position, whose literal is the `pivot`;
/// - once something is resolved, the conflict clause is covered by `xs`, and while something is
///   resolved, some position is pending.
#[verifier::inline]
pub(crate) open spec fn cursor_inv(
    start: AnalysisView,
    conflict: int,
    sm: Set<int>,
    xs: Set<int>,
    ps: Set<int>,
    rp: Seq<int>,
    ti: int,
    counter: u32,
    ci: usize,
    pivot: Option<i32>,
) -> bool {
    &&& forall|a: int, b: int| 0 <= a < b < rp.len() ==> rp[a] > rp[b]
    &&& forall|r: int| #[trigger] rp.contains(r) <==> (xs.contains(r) && !sm.contains(r))
    &&& ti <= start.trail.len()
    &&& rp.len() > 0 ==> ti == rp.last()
    &&& rp.len() == 0 ==> ti == start.trail.len()
    &&& forall|j: int| #[trigger] ps.contains(j) ==> j < ti
    &&& forall|r: int| #[trigger] rp.contains(r) ==> r >= ti
    &&& forall|i: int| #[trigger] xs.contains(i) && !sm.contains(i)
        && (rp.len() == 0 || i != rp.last()) ==> just_ok(start.trail, start.reasons, start.db, xs, i)
    &&& rp.len() > 0 ==> {
        &&& start.reasons[rp.last()] >= 0
        &&& ci as int == start.reasons[rp.last()]
        &&& pivot == Some(start.trail[rp.last()] as i32)
    }
    &&& rp.len() == 0 ==> {
        &&& ci as int == conflict
        &&& pivot is None
    }
    &&& ci < start.db.len()
    &&& !start.db[ci as int].deleted
    &&& rp.len() > 0 ==> forall|m: int| #[trigger] start.db[conflict].lits.contains(m) ==>
        covered(start.trail, xs, start.trail.len() as int, m)
    &&& counter > 0 || rp.len() == 0
}

/// The citations `ids` are the IDs of the reasons of the resolved positions `rp`. Nothing is marked
/// or seen before the first resolution.
#[verifier::inline]
pub(crate) open spec fn citations_inv(start: AnalysisView, sm: Set<int>, xs: Set<int>, rp: Seq<int>, ids: Seq<i64>) -> bool {
    &&& ids.len() == rp.len()
    &&& forall|m: int| 0 <= m < rp.len() ==> #[trigger] ids[m] == start.db[start.reasons[rp[m]]].id as i64
    &&& rp.len() == 0 ==> {
        &&& sm == Set::<int>::empty()
        &&& xs == Set::<int>::empty()
    }
}

/// What the resolution loop ends with: the learned clause is nonempty, its last literal is false
/// at the current level and the others below it, every literal is the negation of a trail
/// literal, and the closure behind it is `analysis_done`.
#[verifier::inline]
pub(crate) open spec fn resolve_done(start: AnalysisView, conflict: int, learned: Seq<i32>, rp: Seq<int>, ids: Seq<i64>) -> bool {
    &&& learned.len() >= 1
    &&& forall|t: int| 0 <= t < learned.len() - 1 ==>
        false_below(start.trail, start.levels, start.cur, #[trigger] learned[t] as int)
    &&& exists|j: int| 0 <= j < start.trail.len() && start.trail[j] == -(learned.last() as int)
        && start.levels[j] == start.cur
    &&& forall|m: int| #[trigger] view_clause(learned).contains(m) ==>
        exists|j: int| 0 <= j < start.trail.len() && m == -start.trail[j]
    &&& analysis_done(start.trail, start.reasons, start.db, conflict, view_clause(learned), rp, ids)
}

/// Folding the first `k` literals of clause `ci` into the marks, in a round that started with
/// marks `sm0` and seen positions `xs0`:
/// - `bound` is the trail cursor `ti`, and the pivot (if any) is the last resolved position,
///   whose reason is clause `ci`;
/// - every literal of the clause is the pivot or false below `bound`;
/// - the marks only grew, and every newly seen position is marked and below `bound`;
/// - the first `k` literals are `folded`.
#[verifier::inline]
pub(crate) open spec fn fold_inv(
    start: AnalysisView,
    rp: Seq<int>,
    sm0: Set<int>,
    xs0: Set<int>,
    sm: Set<int>,
    xs: Set<int>,
    ci: usize,
    clen: usize,
    bound: int,
    ti: int,
    has_piv: bool,
    pivot_lit: int,
    k: int,
) -> bool {
    &&& clen == start.db[ci as int].lits.len()
    &&& bound == ti
    &&& rp.len() > 0 ==> reason_ok(start.trail, start.reasons, start.db, rp.last())
    &&& has_piv == (rp.len() > 0)
    &&& rp.len() > 0 ==> pivot_lit == start.trail[rp.last()]
    &&& forall|m: int| #[trigger] start.db[ci as int].lits.contains(m) ==>
        (has_piv && m == pivot_lit) || exists|j: int| 0 <= j < bound && start.trail[j] == -m
    &&& sm0.subset_of(sm)
    &&& xs0.subset_of(xs)
    &&& forall|j: int| #[trigger] xs.contains(j) && !xs0.contains(j) ==> sm.contains(j) && j < bound
    &&& forall|t: int| 0 <= t < k ==>
        #[trigger] folded(start.trail, sm, bound, has_piv, pivot_lit, start.db[ci as int].lits[t])
}

/// Walking the trail cursor `ti` back from `ti_start`: no pending position is passed, and one
/// is still below `ti`.
#[verifier::inline]
pub(crate) open spec fn walk_back_inv(ps: Set<int>, ti: int, ti_start: int) -> bool {
    &&& ti <= ti_start
    &&& forall|j: int| ti <= j < ti_start ==> !ps.contains(j)
    &&& exists|j: int| ps.contains(j) && j < ti
}

/// The walk back stops at `ti`, the highest pending position below `ti_start`.
#[verifier::inline]
pub(crate) open spec fn walk_back_done(ps: Set<int>, ti: int, ti_start: int) -> bool {
    &&& ps.contains(ti)
    &&& ti < ti_start
    &&& forall|j: int| ti < j < ti_start ==> !ps.contains(j)
}
} // verus!

// The lemmas for this file are in `src/proof/internal/analyze.rs`.
#[allow(unused_imports)]
pub(crate) use crate::proof::internal::analyze::*;
