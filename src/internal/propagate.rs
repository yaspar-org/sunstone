// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Two-watched-literal unit propagation (the hot path)

use super::{Internal, Watch, lit_index};
use std::time::Instant;

verus! {
impl Internal {
    /// Propagate the trail starting from `self.propagated`.
    /// Returns a conflicting clause index.
    #[verifier::loop_isolation(false)]
    #[verifier::allow_complex_invariants]
    #[verifier::spinoff_prover]
    #[verifier::rlimit(30)]
    pub(crate) fn propagate(&mut self) -> (conflict: Option<usize>)
        requires
            old(self).cdcl_invariant(),
            old(self).watches_complete(),
        ensures
            final(self).propagate_post(old(self), conflict),
    {
        let ghost start_cursor = self.propagated as int;
        let started = Instant::now();
        let mut num_propagated = 0u64;
        while self.propagated < self.assignment.trail_len()
            invariant
                self.propagate_round_inv(old(self), start_cursor, num_propagated),
            decreases self.num_vars + 1 - self.propagated,
        {
            proof { self.lemma_round_start(); }
            let l = self.assignment.trail()[self.propagated];
            proof { assert(trail_view(&self.assignment)[self.propagated as int] == l as int); }
            num_propagated += 1;
            let falsified = lit_index(-l);
            let ghost m = -(l as int);
            proof { self.lemma_literal_taken(l as int); }
            let ghost vs_round = self.watches@;
            let mut watchers = std::mem::take(&mut self.watches[falsified]);
            proof {
                lemma_list_taken(vs_round, self.watches@, falsified as int, watchers@);
                reveal(kept_watches_on_true_clauses);
            }
            let eow = watchers.len();
            let mut i = 0usize; // read cursor
            let mut j = 0usize; // write cursor
            let mut conflict = None;

            while i < eow
                invariant_except_break
                    conflict is None,
                    kept_watches_on_true_clauses(db_view(&self.clauses), trail_view(&self.assignment), watchers@, j as int),
                invariant
                    self.watch_loop_inv(old(self), start_cursor, num_propagated, falsified as int, watchers@, eow as int, i as int, j as int, l as int),
                ensures
                    self.watch_loop_done(conflict, watchers@, i as int, j as int, eow as int),
                decreases eow - i,
            {
                let ghost (pre_watch, step_watchers) = (*self, watchers@);
                let ghost (kept, ws) = (step_watchers.subrange(0, j as int), watch_lists(self.watches@));
                let ghost db = db_view(&self.clauses);
                proof { pre_watch.lemma_watch_taken(ws, falsified as int, step_watchers, i as int, j as int); }
                let w = watchers[i];
                i += 1;
                let ghost rest = step_watchers.subrange(i as int, eow as int);

                // Blocking literal true: clause satisfied, keep the watch.
                if self.assignment.value(w.blocking_lit()) > 0 {
                    watchers[j] = w;
                    j += 1;
                    proof {
                        lemma_keep_watch(step_watchers, watchers@, i as int, (j - 1) as int, w);
                        assert(pre_watch.clause_true(w.spec_clause() as int));
                        pre_watch.lemma_watches_in_hand_keep(falsified as int, step_watchers, watchers@, i as int, (j - 1) as int, w);
                    }
                    continue;
                }

                // Binary: the blocking literal is the other one; no arena read.
                if w.binary() {
                    watchers[j] = w;
                    j += 1;
                    proof {
                        lemma_keep_watch(step_watchers, watchers@, i as int, (j - 1) as int, w);
                        pre_watch.lemma_binary_facts(w, m, l as int);
                        pre_watch.lemma_watches_in_hand_keep(falsified as int, step_watchers, watchers@, i as int, (j - 1) as int, w);
                    }
                    match self.assignment.value(w.blocking_lit()) {
                        1 => {
                            proof { assert(pre_watch.clause_true(w.spec_clause() as int)); }
                            continue
                        },
                        0 => {
                            proof { lemma_unset(&self.assignment, w.spec_blocking_lit() as int); }
                            self.assign_lit_as_implied_by(w.blocking_lit(), w.clause());
                            proof {
                                lemma_contains_push(trail_view(&pre_watch.assignment), w.spec_blocking_lit() as int, l as int);
                                pre_watch.lemma_watches_in_hand_assigned(self, falsified as int, watchers@, i as int, j as int, (j - 1) as int, w.spec_blocking_lit() as int);
                            }
                        },
                        // Blocking literal false and only two literals: conflict.
                        _ => {
                            conflict = Some(w.clause());
                            break;
                        }
                    }
                    continue;
                }

                // Ensure the falsified watch sits in slot 1, the other in slot 0.
                let ci = w.clause();
                proof { pre_watch.lemma_nonbinary_watch(ws, falsified as int, kept, w, rest); }
                if lit_index(self.clauses.lit(ci, 0)) == falsified {
                    proof { lemma_lit_index_inj(db[ci as int].lits[0], m); }
                    self.clauses.swap(ci, 0, 1);
                    proof {
                        pre_watch.lemma_swap01(self, ws.update(falsified as int, kept + seq![w] + rest), ci as int, db_view(&old(self).clauses));
                        pre_watch.lemma_watches_in_hand_swap01(self, falsified as int, step_watchers, (i - 1) as int, j as int, ci as int);
                    }
                }
                let ghost (after_swap, after_swap_db) = (*self, db_view(&self.clauses));
                proof {
                    assert(after_swap_db[ci as int].lits[1] == m);
                    after_swap.lemma_clause_lit(ci as int, 0);
                }
                let other = self.clauses.lit(ci, 0);
                // Other watch true: clause satisfied, refresh the blocking literal.
                if self.assignment.value(other) > 0 {
                    proof { lemma_db_len_bound(&self.clauses); }
                    let w2 = Watch::new(other, ci, false);
                    watchers[j] = w2;
                    j += 1;
                    proof {
                        lemma_keep_watch(step_watchers, watchers@, i as int, (j - 1) as int, w2);
                        lemma_watch_refresh(ws, after_swap_db, falsified as int, kept + seq![w] + rest, kept.len() as int, w2);
                        assert(after_swap_db[ci as int].lits.contains(other as int));
                        assert(after_swap.clause_true(ci as int));
                        after_swap.lemma_watches_in_hand_keep(falsified as int, step_watchers, watchers@, i as int, (j - 1) as int, w2);
                    }
                    continue;
                }

                // Scan for a non-false replacement: from the saved pos, wrapping to 2.
                let clen = self.clauses.clause_len(ci);
                let start = self.clauses.pos(ci);
                let mut found = clen;
                let mut k = start;
                while k < clen
                    invariant_except_break
                        found == clen,
                    invariant
                        self.scan_inv(&after_swap, ci as int, start as int, k as int, clen as int),
                    ensures
                        self.scan_done(ci as int, start as int, clen as int, found as int, clen as int),
                    decreases clen - k,
                {
                    proof { after_swap.lemma_clause_lit(ci as int, k as int); }
                    if self.assignment.value(self.clauses.lit(ci, k)) >= 0 {
                        found = k;
                        break;
                    }
                    k += 1;
                }
                if found == clen {
                    let mut k2 = 2;
                    while k2 < start
                        invariant_except_break
                            found == clen,
                        invariant
                            self.scan_wrap_inv(&after_swap, ci as int, start as int, k2 as int, clen as int),
                        ensures
                            self.scan_done(ci as int, 2, clen as int, found as int, clen as int),
                        decreases start - k2,
                    {
                        proof { after_swap.lemma_clause_lit(ci as int, k2 as int); }
                        if self.assignment.value(self.clauses.lit(ci, k2)) >= 0 {
                            found = k2;
                            break;
                        }
                        k2 += 1;
                    }
                }

                // Found one: move the watch there and drop this entry.
                if found != clen {
                    let ghost new_watch_lit = after_swap_db[ci as int].lits[found as int];
                    proof { after_swap.lemma_clause_lit(ci as int, found as int); }
                    self.clauses.swap(ci, 1, found);
                    self.clauses.set_pos(ci, found);
                    proof { after_swap.lemma_clause_lit(ci as int, found as int); }
                    let nl = self.clauses.lit(ci, 1);
                    proof { self.lemma_new_watch_lit(nl as int, m); }
                    let w2 = Watch::new(other, ci, false);
                    let ghost pre_push = *self;
                    self.watches[lit_index(nl)].push(w2);
                    proof {
                        after_swap.lemma_move(&pre_push, self, ws, falsified as int, kept, w, rest, ci as int, found as int, w2, db_view(&old(self).clauses));
                        assert(nl as int == new_watch_lit);
                        assert(new_watch_lit != m) by {
                            if new_watch_lit == m {
                                assert(trail_view(&after_swap.assignment).contains(-m));
                            }
                        }
                        after_swap.lemma_watches_in_hand_move(&pre_push, self, falsified as int, step_watchers, i as int, j as int, ci as int, found as int, lit_index_spec(nl as int), w2);
                    }
                    continue;
                }

                // No replacement: `other` is the only hope, so unit or conflict.
                watchers[j] = w;
                j += 1;
                proof {
                    lemma_keep_watch(step_watchers, watchers@, i as int, (j - 1) as int, w);
                    after_swap.lemma_unit_facts(ci as int, other as int, l as int);
                    after_swap.lemma_watches_in_hand_keep(falsified as int, step_watchers, watchers@, i as int, (j - 1) as int, w);
                }
                match self.assignment.value(other) {
                    0 => {
                        proof { lemma_unset(&self.assignment, other as int); }
                        self.assign_lit_as_implied_by(other, ci);
                        proof {
                            lemma_contains_push(trail_view(&after_swap.assignment), other as int, l as int);
                            assert(after_swap_db[ci as int].lits.contains(other as int));
                            after_swap.lemma_watches_in_hand_assigned(self, falsified as int, watchers@, i as int, j as int, (j - 1) as int, other as int);
                        }
                    },
                    _ => {
                        conflict = Some(ci);
                        break;
                    }
                }
            }

            // Compact the unvisited tail down to the write cursor.
            let ghost visited = watchers@;
            let ghost compacted = watchers@.subrange(0, j as int) + watchers@.subrange(i as int, eow as int);
            if i < eow {
                watchers.copy_within(i..eow, j);
                watchers.truncate(j + (eow - i));
            } else {
                watchers.truncate(j);
            }
            proof { assert(watchers@ =~= compacted); }
            let ghost ws_end = watch_lists(self.watches@);
            self.watches[falsified] = watchers;
            proof { assert(watch_lists(self.watches@) =~= ws_end.update(falsified as int, compacted)); }
            if conflict.is_some() {
                self.stats.add_propagate(num_propagated, true, started);
                return conflict;
            }
            proof {
                assert(compacted =~= visited.subrange(0, j as int));
                self.lemma_round_done(falsified as int, visited, j as int);
            }
            self.propagated += 1;
        }
        self.stats.add_propagate(num_propagated, false, started);
        proof { reveal(watch_complete); }
        None
    }
}
} // verus!

use vstd::prelude::*;

verus! {
#[allow(unused_imports)]
use crate::proof::consistency::*;
#[allow(unused_imports)]
use crate::proof::refutation::*;
#[allow(unused_imports)]
use crate::proof::trail::*;
#[allow(unused_imports)]
use crate::specs::satisfiability::*;
#[allow(unused_imports)]
use super::assignment::*;
#[allow(unused_imports)]
use super::clausedb::*;
#[allow(unused_imports)]
use super::watch::*;
#[allow(unused_imports)]
use super::*;

impl Internal {
    /// What propagation changes, relative to `old`: the assignment grows at its current level, the
    /// clause DB only has literals reordered within clauses, the propagation cursor only moves
    /// forward, and everything else is untouched.
    pub(crate) open spec fn propagated_from(&self, old: &Internal) -> bool {
        &&& db_reordered(db_view(&old.clauses), db_view(&self.clauses))
        &&& self.next_clause_id == old.next_clause_id
        &&& self.num_vars == old.num_vars
        &&& self.learned == old.learned
        &&& self.seen_stamp == old.seen_stamp
        &&& self.seen_gen == old.seen_gen
        &&& self.root_conflict == old.root_conflict
        &&& self.used == old.used
        &&& self.order == old.order
        &&& self.activity == old.activity
        &&& self.incremental == old.incremental
        &&& self.search_state == old.search_state
        &&& level_start_view(&self.assignment) == level_start_view(&old.assignment)
        &&& self.propagated >= old.propagated
        &&& trail_view(&old.assignment).len() <= trail_view(&self.assignment).len()
        &&& forall|p: int| 0 <= p < trail_view(&old.assignment).len() ==>
            #[trigger] trail_view(&self.assignment)[p] == trail_view(&old.assignment)[p]
            && trail_levels(&self.assignment)[p] == trail_levels(&old.assignment)[p]
    }

    /// Whether a returned conflict clause is false under the trail.
    pub(crate) open spec fn conflict_ok(&self, conflict: Option<usize>) -> bool {
        conflict matches Some(c) ==> conflict_wf(trail_view(&self.assignment), db_view(&self.clauses), c as int)
    }

    /// `propagate`'s promise: the invariant holds, only what propagation may change has changed
    /// (`propagated_from`), and a returned conflict is false.
    pub(crate) open spec fn propagate_post(&self, old: &Internal, conflict: Option<usize>) -> bool {
        &&& self.cdcl_invariant()
        &&& self.watches_complete()
        &&& self.propagated_from(old)
        &&& self.conflict_ok(conflict)
        &&& conflict is None ==> self.propagated_to_trail_end()
    }

    /// Between rounds of `propagate` (one round per trail literal): the invariant holds, only
    /// what propagation may change has changed since `s0`, and `n` counts the rounds since the
    /// cursor was at `p0`.
    #[verifier::inline]
    pub(crate) open spec fn propagate_round_inv(&self, s0: &Internal, p0: int, n: u64) -> bool {
        &&& self.cdcl_invariant()
        &&& self.watches_complete()
        &&& self.propagated_from(s0)
        &&& n as int == self.propagated - p0
    }

    /// The watch loop of one round, visiting the watches on `-l` (list `x`, taken out into `v`, of
    /// length `eow`), reading at `i` and writing at `j`: the watch invariant holds with list `x`
    /// replaced by the watches in hand (`in_hand`), the rest of the invariant holds, `l` is still on
    /// the trail, and as between rounds.
    #[verifier::inline]
    pub(crate) open spec fn watch_loop_inv(
        &self,
        s0: &Internal,
        p0: int,
        n: u64,
        x: int,
        v: Seq<Watch>,
        eow: int,
        i: int,
        j: int,
        l: int,
    ) -> bool {
        &&& 0 <= j <= i <= eow
        &&& v.len() == eow
        &&& self.parts_ok()
        &&& self.trail_inv_with(level_start_view(&self.assignment))
        &&& watches_ok(in_hand(watch_lists(self.watches@), x, v, i, j), db_view(&self.clauses))
        &&& self.watches_in_hand_complete(x, v, i, j)
        &&& self.unassigned_in_decision_heap()
        &&& self.propagated < trail_view(&self.assignment).len()
        &&& trail_view(&self.assignment)[self.propagated as int] == l
        &&& l == -lit_of_index(x)
        &&& trail_view(&self.assignment).contains(l)
        &&& self.propagated_from(s0)
        &&& n as int == self.propagated + 1 - p0
    }

    /// The watch loop ended: every watch was visited and every kept one is on a true clause, or a
    /// false clause was found.
    #[verifier::inline]
    pub(crate) open spec fn watch_loop_done(&self, conflict: Option<usize>, v: Seq<Watch>, i: int, j: int, eow: int) -> bool {
        &&& conflict is None ==> i == eow && kept_watches_on_true_clauses(db_view(&self.clauses), trail_view(&self.assignment), v, j)
        &&& self.conflict_ok(conflict)
    }

    /// Literals `lo..hi` of clause `c` are all false.
    pub(crate) open spec fn lits_false(&self, c: int, lo: int, hi: int) -> bool {
        forall|t: int| lo <= t < hi ==>
            trail_view(&self.assignment).contains(-(#[trigger] db_view(&self.clauses)[c].lits[t]))
    }

    /// The scan for a replacement watch, from `start`, at `k`: nothing has changed since `s`, and
    /// the literals passed are false.
    #[verifier::inline]
    pub(crate) open spec fn scan_inv(&self, s: &Internal, c: int, start: int, k: int, clen: int) -> bool {
        &&& start <= k <= clen
        &&& *self == *s
        &&& self.lits_false(c, start, k)
    }

    /// The wrapped-around scan, from 2, at `k`: as `scan_inv`, and the first scan found
    /// `start..clen` false.
    #[verifier::inline]
    pub(crate) open spec fn scan_wrap_inv(&self, s: &Internal, c: int, start: int, k: int, clen: int) -> bool {
        &&& 2 <= k <= start
        &&& *self == *s
        &&& self.lits_false(c, start, clen)
        &&& self.lits_false(c, 2, k)
    }

    /// A scan of `lo..hi` ended: nothing found (`found == none`) and all of it is false, or a
    /// non-false literal at `found`.
    #[verifier::inline]
    pub(crate) open spec fn scan_done(&self, c: int, lo: int, hi: int, found: int, none: int) -> bool {
        &&& found == none ==> self.lits_false(c, lo, hi)
        &&& found != none ==> lo <= found < hi
            && !trail_view(&self.assignment).contains(-db_view(&self.clauses)[c].lits[found])
    }

    /// The watch lists, with list `x` in hand as `v` (read cursor `i`, write cursor `j`), are
    /// complete for the propagation cursor.
    pub(crate) open spec fn watches_in_hand_complete(&self, x: int, v: Seq<Watch>, i: int, j: int) -> bool {
        watch_complete(
            in_hand(watch_lists(self.watches@), x, v, i, j),
            db_view(&self.clauses),
            trail_view(&self.assignment),
            trail_levels(&self.assignment),
            level_start_view(&self.assignment),
            self.propagated as int,
        )
    }

    /// The watches kept so far, `v[0..j]`, are on clauses with a true literal.
    pub(crate) open spec fn kept_watches_on_true_clauses(&self, v: Seq<Watch>, j: int) -> bool {
        kept_watches_on_true_clauses(db_view(&self.clauses), trail_view(&self.assignment), v, j)
    }
}

/// The watch lists with list `x` replaced by the watches in hand while it is visited: `v[0..j]`
/// (kept so far) and `v[i..]` (not visited yet).
pub(crate) open spec fn in_hand(ws: Seq<Seq<Watch>>, x: int, v: Seq<Watch>, i: int, j: int) -> Seq<Seq<Watch>> {
    ws.update(x, v.subrange(0, j) + v.subrange(i, v.len() as int))
}

/// The watches kept so far, `v[0..j]`, are on clauses of the DB with a literal on the trail.
#[verifier::opaque]
pub(crate) open spec fn kept_watches_on_true_clauses(db: Seq<ClauseEntry>, t: Seq<int>, v: Seq<Watch>, j: int) -> bool {
    forall|k: int| #![trigger v[k]] 0 <= k < j ==> {
        &&& v[k].spec_clause() < db.len()
        &&& exists|l: int| #[trigger] db[v[k].spec_clause() as int].lits.contains(l) && t.contains(l)
    }
}
} // verus!

// The lemmas for this file are in `src/proof/internal/propagate.rs`.
#[allow(unused_imports)]
pub(crate) use crate::proof::internal::propagate::*;
