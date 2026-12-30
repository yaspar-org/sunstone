// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Arena clause storage: one `u32` arena, clauses named by stable index.
//!
//! Each clause is a header followed by its literals, so a clause and its
//! metadata are one object. Indices are append-only so the verified checker's
//! proof chains stay valid; swaps keep the literal set. `collect_garbage` frees
//! the arena space of deleted clauses; their indices stay, with nothing stored
//! behind them.

verus! {

/// Arena offset of a clause's header word.
pub(crate) type Cref = u32;

/// Header words before each clause's literals:
///
/// | word | contents                                                        |
/// |------|-----------------------------------------------------------------|
/// | 0    | `pos`: where the next replacement scan resumes                  |
/// | 1    | `len`: number of literals                                       |
/// | 2    | `glue`: LBD, with the learned and deleted flags in the top bits  |
/// | 3    | `act`: clause activity, as `f32` bits                           |
/// | 4, 5 | `id`: proof clause id, low word first                           |
const HDR: usize = 6;

/// Set when the clause was learned by conflict analysis.
const LEARNED: u32 = 0x8000_0000;
/// Set once the clause has been dropped by database reduction.
const DELETED: u32 = 0x4000_0000;
/// The bits of the glue word that hold the LBD.
const LBD_MASK: u32 = 0x3fff_ffff;
/// The `refs` slot of a deleted clause whose arena space was freed.
const FREED: Cref = u32::MAX;

pub(crate) struct ClauseDb {
    /// All clauses, concatenated: [header, literals] per clause.
    arena: Vec<u32>,
    /// `refs[ci]` is the arena offset of clause `ci`'s header, or `FREED`.
    refs: Vec<Cref>,
    /// The clause behind each `FREED` slot, by index.
    freed: Ghost<Seq<ClauseEntry>>,
    /// Arena entries held by deleted clauses, freed by the next `collect_garbage`.
    garbage: usize,
}

impl ClauseDb {
    pub(crate) fn with_capacity(num_clauses: usize, num_lits: usize) -> (db: ClauseDb)
        ensures
            db_wf(&db),
            db_view(&db) == Seq::<ClauseEntry>::empty(),
    {
        let db = ClauseDb {
            arena: Vec::with_capacity(num_clauses.wrapping_mul(HDR).wrapping_add(num_lits)),
            refs: Vec::with_capacity(num_clauses),
            freed: Ghost(Seq::empty()),
            garbage: 0,
        };
        proof { assert(db_view(&db) =~= Seq::<ClauseEntry>::empty()); }
        db
    }

    /// Number of clauses, i.e. the next clause id.
    #[inline]
    pub(crate) fn len(&self) -> (n: usize)
        ensures
            n == db_view(self).len(),
    {
        self.refs.len()
    }

    /// Append a clause verbatim with its metadata; returns its stable index.
    pub(crate) fn push(&mut self, lits: &[i32], learned: bool, lbd: u32, id: i64) -> (ci: usize)
        requires
            db_wf(old(self)),
        ensures
            final(self).push_post(old(self), lits@, learned, id as int, ci as int),
    {
        let ghost old_arena = self.arena@;
        let ci = self.refs.len();
        let start = self.arena.len();
        // Offsets and lengths are stored as `u32`, and indices fit a watch.
        if ci >= 0x7fff_ffff {
            crate::specs::standard_library::die("too many clauses");
        }
        if start >= u32::MAX as usize {
            crate::specs::standard_library::die("clause arena exceeds u32 offsets");
        }
        if lits.len() > u32::MAX as usize {
            crate::specs::standard_library::die("clause exceeds u32 literals");
        }
        self.refs.push(start as Cref);
        self.freed = Ghost(self.freed@.push(not_freed()));
        self.arena.push(2); // pos: scan starts past the two watched literals
        self.arena.push(lits.len() as u32);
        self.arena.push(glue_word(lbd, learned));
        self.arena.push(zero_act_bits());
        self.arena.push(id as u64 as u32);
        self.arena.push((id as u64 >> 32) as u32);
        let ghost hdr_arena = self.arena@;
        for &l in it: lits
            invariant
                self.push_inv(old(self), lits@, it.index() as int, start as int, hdr_arena, old_arena),
                header_ok(hdr_arena, start as int, lits@.len() as int, lbd, learned, id),
        {
            proof { assert(l == lits@[it.index()]); }
            self.arena.push(l as u32);
            proof { assert(self.arena@.subrange(0, start + HDR) =~= hdr_arena); }
        }
        proof { self.lemma_push_done(old(self), lits@, start as int, ci as int, lbd, learned, id, hdr_arena, old_arena); }
        ci
    }

    /// Arena offset of clause `ci`'s first literal.
    #[inline]
    fn base(&self, ci: usize) -> (b: usize)
        requires
            db_wf(self),
            ci < db_view(self).len(),
            !db_view(self)[ci as int].deleted,
        ensures
            b == self.refs@[ci as int] + HDR,
            b + db_view(self)[ci as int].lits.len() <= self.arena@.len(),
    {
        self.refs[ci] as usize + HDR
    }

    /// Owned literals; cold proof paths only (the hot path uses `lit`).
    #[inline]
    pub(crate) fn lits(&self, ci: usize) -> (lits: Vec<i32>)
        requires
            db_wf(self),
            ci < db_view(self).len(),
            !db_view(self)[ci as int].deleted,
        ensures
            view_clause(lits@) == db_view(self)[ci as int].lits,
    {
        proof { lemma_resident(self, ci as int); }
        let cref = self.refs[ci] as usize;
        let len = self.arena[cref + 1] as usize;
        let base = cref + HDR;
        let mut out: Vec<i32> = Vec::with_capacity(len);
        for k in it: 0..len
            invariant
                self.lits_inv(ci as int, base as int, len as int, out@, k as int),
        {
            let ghost before = out@;
            let w = self.arena[base + k];
            let l = w as i32;
            out.push(l);
            proof {
                assert(l == #[verifier::truncate] (w as i32));
                assert(view_clause(out@) =~= view_clause(before).push((#[verifier::truncate] (w as i32)) as int));
                assert(db_view(self)[ci as int].lits[k as int] == (#[verifier::truncate] (w as i32)) as int);
                assert(db_view(self)[ci as int].lits.subrange(0, k + 1) =~= db_view(self)[ci as int].lits.subrange(0, k as int).push((#[verifier::truncate] (w as i32)) as int));
            }
        }
        proof { assert(db_view(self)[ci as int].lits.subrange(0, len as int) =~= db_view(self)[ci as int].lits); }
        out
    }

    #[inline]
    pub(crate) fn clause_len(&self, ci: usize) -> (n: usize)
        requires
            db_wf(self),
            ci < db_view(self).len(),
            !db_view(self)[ci as int].deleted,
        ensures
            n == db_view(self)[ci as int].lits.len(),
    {
        self.arena[self.refs[ci] as usize + 1] as usize
    }

    /// Literal at position `k` of clause `ci` (the hot read).
    #[inline]
    pub(crate) fn lit(&self, ci: usize, k: usize) -> (l: i32)
        requires
            db_wf(self),
            ci < db_view(self).len(),
            !db_view(self)[ci as int].deleted,
            k < db_view(self)[ci as int].lits.len(),
        ensures
            l as int == db_view(self)[ci as int].lits[k as int],
    {
        self.arena[self.base(ci) + k] as i32
    }

    /// Saved replacement-scan position, clamped to the clause length.
    #[inline]
    pub(crate) fn pos(&self, ci: usize) -> (p: usize)
        requires
            db_wf(self),
            ci < db_view(self).len(),
            !db_view(self)[ci as int].deleted,
        ensures
            p <= db_view(self)[ci as int].lits.len(),
            db_view(self)[ci as int].lits.len() >= 2 ==> p >= 2,
    {
        let cref = self.refs[ci] as usize;
        (self.arena[cref] as usize).min(self.arena[cref + 1] as usize)
    }

    #[inline]
    pub(crate) fn set_pos(&mut self, ci: usize, p: usize)
        requires
            db_wf(old(self)),
            ci < db_view(old(self)).len(),
            !db_view(old(self))[ci as int].deleted,
            2 <= p <= db_view(old(self))[ci as int].lits.len(),
        ensures
            db_wf(final(self)),
            db_view(final(self)) == db_view(old(self)),
    {
        proof { lemma_resident(self, ci as int); }
        let cref = self.refs[ci] as usize;
        self.arena.set(cref, p as u32);
        proof { lemma_word_unchanged_view(old(self), self, cref as int); }
    }

    /// Swap two literal slots in place; the clause's literal set is unchanged.
    #[inline]
    pub(crate) fn swap(&mut self, ci: usize, a: usize, b: usize)
        requires
            db_wf(old(self)),
            ci < db_view(old(self)).len(),
            !db_view(old(self))[ci as int].deleted,
            a < db_view(old(self))[ci as int].lits.len(),
            b < db_view(old(self))[ci as int].lits.len(),
        ensures
            db_wf(final(self)),
            db_view(final(self)) == with_swapped(db_view(old(self)), ci as int, a as int, b as int),
    {
        let base = self.base(ci);
        self.arena.swap(base + a, base + b);
        proof { lemma_swap_view(old(self), self, ci as int, a as int, b as int); }
    }

    /// Stable proof id, allocated when the clause was added.
    #[inline]
    pub(crate) fn id(&self, ci: usize) -> (id: i64)
        requires
            db_wf(self),
            ci < db_view(self).len(),
            !db_view(self)[ci as int].deleted,
        ensures
            id as int == db_view(self)[ci as int].id,
    {
        let cref = self.refs[ci] as usize;
        let lo = self.arena[cref + 4] as u64;
        let hi = self.arena[cref + 5] as u64;
        ((hi << 32) | lo) as i64
    }

    /// Whether database reduction has dropped the clause.
    #[inline]
    pub(crate) fn deleted(&self, ci: usize) -> (d: bool)
        requires
            db_wf(self),
            ci < db_view(self).len(),
        ensures
            d == db_view(self)[ci as int].deleted,
    {
        self.refs[ci] == FREED || self.arena[self.refs[ci] as usize + 2] & DELETED != 0
    }

    /// Whether conflict analysis learned the clause.
    #[inline]
    pub(crate) fn learned(&self, ci: usize) -> (l: bool)
        requires
            db_wf(self),
            ci < db_view(self).len(),
            !db_view(self)[ci as int].deleted,
        ensures
            l == db_view(self)[ci as int].learned,
    {
        self.arena[self.refs[ci] as usize + 2] & LEARNED != 0
    }

    /// Drop the clause, leaving its arena space in place until `collect_garbage`.
    #[inline]
    pub(crate) fn mark_deleted(&mut self, ci: usize)
        requires
            db_wf(old(self)),
            ci < db_view(old(self)).len(),
            !db_view(old(self))[ci as int].deleted,
        ensures
            db_wf(final(self)),
            db_view(final(self)) == with_deleted(db_view(old(self)), ci as int),
    {
        proof { lemma_resident(self, ci as int); }
        let cref = self.refs[ci] as usize;
        let glue = self.arena[cref + 2];
        self.arena.set(cref + 2, glue | DELETED);
        self.garbage = self.garbage.saturating_add(HDR + self.arena[cref + 1] as usize);
        proof { lemma_mark_deleted_view(old(self), self, ci as int); }
    }

    /// Count one use of the clause in conflict analysis.
    #[inline]
    pub(crate) fn bump_act(&mut self, ci: usize)
        requires
            db_wf(old(self)),
            ci < db_view(old(self)).len(),
            !db_view(old(self))[ci as int].deleted,
        ensures
            db_wf(final(self)),
            db_view(final(self)) == db_view(old(self)),
    {
        proof { lemma_resident(self, ci as int); }
        let cref = self.refs[ci] as usize;
        let act = bumped_act_bits(self.arena[cref + 3]);
        self.arena.set(cref + 3, act);
        proof { lemma_word_unchanged_view(old(self), self, cref as int + 3); }
    }

    /// Copy the clauses that are not deleted into a new arena and drop the old one, freeing the
    /// space of deleted clauses. Every index names the same clause as before.
    ///
    /// Waits until the space to free is at least half the size of the arena and `refs` together.
    pub(crate) fn collect_garbage(&mut self)
        requires
            db_wf(old(self)),
        ensures
            db_wf(final(self)),
            db_view(final(self)) == db_view(old(self)),
    {
        if self.garbage < self.arena.len() / 2 + self.refs.len() / 2 {
            return;
        }
        let n = self.refs.len();
        let mut arena: Vec<u32> = Vec::with_capacity(self.arena.len().saturating_sub(self.garbage));
        let mut refs: Vec<Cref> = Vec::with_capacity(n);
        let ghost mut freed: Seq<ClauseEntry> = Seq::empty();
        for ci in 0..n
            invariant
                self.collect_inv(arena@, refs@, freed, n as int, ci as int),
        {
            let ghost (arena0, refs0, freed0) = (arena@, refs@, freed);
            if self.deleted(ci) {
                refs.push(FREED);
                proof { freed = freed.push(db_view(self)[ci as int]); }
            } else {
                let start = self.refs[ci] as usize;
                let end = start + HDR + self.arena[start + 1] as usize;
                refs.push(arena.len() as Cref);
                arena.extend_from_slice(&self.arena[start..end]);
                proof { freed = freed.push(not_freed()); }
            }
            proof { self.lemma_collect_step(arena0, refs0, freed0, arena@, refs@, freed, ci as int); }
        }
        self.arena = arena;
        self.refs = refs;
        self.freed = Ghost(freed);
        self.garbage = 0;
        proof { lemma_collected(old(self), self); }
    }
}

/// The glue word of a new clause: its LBD and the learned flag.
#[inline]
fn glue_word(lbd: u32, learned: bool) -> (w: u32)
    ensures
        w == ((lbd & LBD_MASK) | if learned { LEARNED } else { 0u32 }),
{
    debug_check_lbd(lbd);
    (lbd & LBD_MASK) | if learned { LEARNED } else { 0 }
}

} // verus!

verus! {

impl ClauseDb {
    /// Literal-block distance recorded when the clause was learned.
    #[inline]
    pub(crate) fn lbd(&self, ci: usize) -> u32
        requires
            db_wf(self),
            ci < db_view(self).len(),
            !db_view(self)[ci as int].deleted,
    {
        self.arena[self.refs[ci] as usize + 2] & LBD_MASK
    }

    /// How often conflict analysis has used the clause: an `f32` count stored as its bits in a
    /// `u32`. For nonnegative counts, a larger `u32` is a larger count.
    #[inline]
    pub(crate) fn act_bits(&self, ci: usize) -> u32
        requires
            db_wf(self),
            ci < db_view(self).len(),
            !db_view(self)[ci as int].deleted,
    {
        self.arena[self.refs[ci] as usize + 3]
    }
}

} // verus!

/// Debug builds check that the LBD fits its bits.
#[inline]
fn debug_check_lbd(lbd: u32) {
    debug_assert!(lbd <= LBD_MASK);
}

/// The activity word of a new clause: `0.0` as `f32` bits.
#[inline]
fn zero_act_bits() -> u32 {
    0.0f32.to_bits()
}

/// The activity word after one more use: the `f32` count plus one, as bits.
#[inline]
fn bumped_act_bits(bits: u32) -> u32 {
    let act = f32::from_bits(bits) + 1.0;
    act.to_bits()
}

use vstd::prelude::*;

verus! {

#[allow(unused_imports)]
use crate::proof::consistency::*;
#[allow(unused_imports)]
use crate::specs::satisfiability::*;

/// Clause `ci` of `db` with literals `a` and `b` swapped.
pub(crate) open spec fn with_swapped(db: Seq<ClauseEntry>, ci: int, a: int, b: int) -> Seq<ClauseEntry> {
    db.update(ci, ClauseEntry { lits: db[ci].lits.update(a, db[ci].lits[b]).update(b, db[ci].lits[a]), ..db[ci] })
}

/// Clause `ci` of `db` marked deleted.
pub(crate) open spec fn with_deleted(db: Seq<ClauseEntry>, ci: int) -> Seq<ClauseEntry> {
    db.update(ci, ClauseEntry { deleted: true, ..db[ci] })
}

/// The header of a clause of `len` literals starting at word `start` of `arena`: the scan
/// position, the length, the glue word and the two ID words.
spec fn header_ok(arena: Seq<u32>, start: int, len: int, lbd: u32, learned: bool, id: i64) -> bool {
    &&& arena[start] == 2
    &&& arena[start + 1] == len as u32
    &&& arena[start + 2] == ((lbd & LBD_MASK) | if learned { LEARNED } else { 0u32 })
    &&& arena[start + 4] == #[verifier::truncate] ((#[verifier::truncate] (id as u64)) as u32)
    &&& arena[start + 5] == #[verifier::truncate] (((#[verifier::truncate] (id as u64)) >> 32u64) as u32)
}

impl ClauseDb {
    /// What `push` guarantees, from `old`: a well-formed DB with clause `ci` (the next index)
    /// appended, holding `lits` under `id`, learned when `learned` is, not deleted.
    pub(crate) open spec fn push_post(&self, old: &ClauseDb, lits: Seq<i32>, learned: bool, id: int, ci: int) -> bool {
        &&& db_wf(self)
        &&& ci == db_view(old).len()
        &&& db_view(self) == db_view(old).push(ClauseEntry { lits: view_clause(lits), id, deleted: false, learned })
    }

    /// Once all of `lits` follow the new header at `start`, the old clauses are unchanged and
    /// clause `ci` holds `lits`, so the DB is well formed with the clause appended.
    proof fn lemma_push_done(
        &self,
        old: &ClauseDb,
        lits: Seq<i32>,
        start: int,
        ci: int,
        lbd: u32,
        learned: bool,
        id: i64,
        hdr_arena: Seq<u32>,
        old_arena: Seq<u32>,
    )
        requires
            self.push_inv(old, lits, lits.len() as int, start, hdr_arena, old_arena),
            header_ok(hdr_arena, start, lits.len() as int, lbd, learned, id),
            old_arena == old.arena@,
            ci == old.refs@.len(),
        ensures
            self.push_post(old, lits, learned, id as int, ci),
    {
        let a = self.arena@;
        let old_view = db_view(old);
        assert(a.subrange(0, start) =~= old_arena);
        lemma_glue_not_deleted(lbd, learned);
        lemma_id_words(id);
        assert forall|t: int| 0 <= t < lits.len() implies
            (#[verifier::truncate] (#[trigger] a[start + HDR + t] as i32)) as int == view_clause(lits)[t] by {
            lemma_i32_u32_roundtrip(lits[t]);
        }
        let e = entry_at(a, start);
        assert(e.lits =~= view_clause(lits));
        assert forall|cj: int| 0 <= cj < old_view.len() && old.refs@[cj] != FREED implies
            #[trigger] entry_at(a, old.refs@[cj] as int) == old_view[cj] by {
            let c = old.refs@[cj] as int;
            assert(a[c] == old_arena[c]);
            assert(a[c + 1] == old_arena[c + 1]);
            assert(a[c + 2] == old_arena[c + 2]);
            assert(a[c + 4] == old_arena[c + 4]);
            assert(a[c + 5] == old_arena[c + 5]);
            assert(entry_at(a, c).lits =~= entry_at(old_arena, c).lits);
        }
        assert(self.refs@[ci] == start as u32);
        assert(a[start] == hdr_arena[start]);
        assert(db_view(self) =~= old_view.push(e));
        assert forall|cj: int| 0 <= cj < old.refs@.len() && old.refs@[cj] != FREED implies
            end_at(a, #[trigger] old.refs@[cj] as int) == end_at(old_arena, old.refs@[cj] as int) by {
            let c = old.refs@[cj] as int;
            assert(a[c + 1] == old_arena[c + 1]);
        }
    }

    /// Writing the literals of a new clause at `start`, after `i` of them: the new header
    /// `hdr_arena` follows the old arena `old_arena` unchanged, and the first `i` literals follow
    /// the header.
    #[verifier::inline]
    spec fn push_inv(
        &self,
        old: &ClauseDb,
        lits: Seq<i32>,
        i: int,
        start: int,
        hdr_arena: Seq<u32>,
        old_arena: Seq<u32>,
    ) -> bool {
        &&& self.refs@ == old.refs@.push(start as u32)
        &&& self.freed@ == old.freed@.push(not_freed())
        &&& self.arena@.len() == start + HDR + i
        &&& self.arena@.subrange(0, start + HDR) =~= hdr_arena
        &&& hdr_arena.subrange(0, start) =~= old_arena
        &&& hdr_arena.len() == start + HDR
        &&& start == old_arena.len()
        &&& start < u32::MAX
        &&& old.refs@.len() < 0x7fff_ffff
        &&& lits.len() <= u32::MAX
        &&& db_wf(old)
        &&& forall|t: int| 0 <= t < i ==>
            #[trigger] self.arena@[start + HDR + t] == #[verifier::truncate] (lits[t] as u32)
    }

    /// Copying out clause `ci` (of `len` literals from word `base`), after `k` of them: `out`
    /// holds the first `k`.
    #[verifier::inline]
    spec fn lits_inv(&self, ci: int, base: int, len: int, out: Seq<i32>, k: int) -> bool {
        &&& db_wf(self)
        &&& ci < db_view(self).len()
        &&& self.refs@[ci] != FREED
        &&& base == self.refs@[ci] + HDR
        &&& len == db_view(self)[ci].lits.len()
        &&& base + len <= self.arena@.len()
        &&& view_clause(out) =~= db_view(self)[ci].lits.subrange(0, k)
    }
}

impl ClauseDb {
    /// Collecting garbage from `n` clauses, after the first `ci`: the new `arena`, `refs` and
    /// `freed` are well formed and name those clauses as before, and the new arena is no longer
    /// than the old one up to the next clause still to copy.
    #[verifier::inline]
    spec fn collect_inv(&self, arena: Seq<u32>, refs: Seq<u32>, freed: Seq<ClauseEntry>, n: int, ci: int) -> bool {
        &&& db_wf(self)
        &&& n == self.refs@.len()
        &&& 0 <= ci <= n
        &&& refs.len() == ci
        &&& wf_of(arena, refs, freed)
        &&& forall|i: int| 0 <= i < ci ==> #[trigger] view_of(arena, refs, freed)[i] == db_view(self)[i]
        &&& arena.len() <= self.arena@.len()
        &&& forall|cj: int| ci <= cj < self.refs@.len() && #[trigger] self.refs@[cj] != FREED ==>
            arena.len() <= self.refs@[cj]
    }

    /// Copying clause `ci`, or freeing it when it is deleted, keeps `collect_inv`.
    proof fn lemma_collect_step(
        &self,
        a0: Seq<u32>,
        r0: Seq<u32>,
        f0: Seq<ClauseEntry>,
        a1: Seq<u32>,
        r1: Seq<u32>,
        f1: Seq<ClauseEntry>,
        ci: int,
    )
        requires
            self.collect_inv(a0, r0, f0, self.refs@.len() as int, ci),
            ci < self.refs@.len(),
            db_view(self)[ci].deleted ==> {
                &&& r1 == r0.push(FREED)
                &&& f1 == f0.push(db_view(self)[ci])
                &&& a1 == a0
            },
            !db_view(self)[ci].deleted ==> {
                &&& r1 == r0.push(a0.len() as u32)
                &&& f1 == f0.push(not_freed())
                &&& a1.len() == a0.len() + (end_at(self.arena@, self.refs@[ci] as int) - self.refs@[ci])
                &&& forall|i: int| #![trigger a1[i]] 0 <= i < a1.len() ==> if i < a0.len() {
                    a1[i] == a0[i]
                } else {
                    cloned::<u32>(self.arena@[self.refs@[ci] + i - a0.len()], a1[i])
                }
            },
        ensures
            self.collect_inv(a1, r1, f1, self.refs@.len() as int, ci + 1),
    {
        let old_view = db_view(self);
        if old_view[ci].deleted {
            assert forall|i: int| 0 <= i < ci + 1 implies #[trigger] view_of(a1, r1, f1)[i] == old_view[i] by {
                if i < ci {
                    assert(view_of(a0, r0, f0)[i] == old_view[i]);
                }
            }
        } else {
            let c = self.refs@[ci] as int;
            let n0 = a0.len() as int;
            assert(c != FREED);
            assert forall|i: int| n0 <= i < a1.len() implies #[trigger] a1[i] == self.arena@[c + i - n0] by {
                assert(cloned::<u32>(self.arena@[c + i - n0], a1[i]));
            }
            assert(entry_at(a1, n0).lits =~= entry_at(self.arena@, c).lits);
            assert(entry_at(a1, n0) == entry_at(self.arena@, c));
            assert forall|i: int| 0 <= i < ci && r0[i] != FREED implies
                entry_at(a1, #[trigger] r0[i] as int) == entry_at(a0, r0[i] as int)
                && end_at(a1, r0[i] as int) == end_at(a0, r0[i] as int) by {
                let d = r0[i] as int;
                assert(entry_at(a1, d).lits =~= entry_at(a0, d).lits);
            }
            assert forall|i: int| 0 <= i < ci + 1 implies #[trigger] view_of(a1, r1, f1)[i] == old_view[i] by {
                if i < ci {
                    assert(view_of(a0, r0, f0)[i] == old_view[i]);
                }
            }
            assert forall|cj: int| ci + 1 <= cj < self.refs@.len() && #[trigger] self.refs@[cj] != FREED implies
                a1.len() <= self.refs@[cj] by {
                assert(end_at(self.arena@, c) <= self.refs@[cj]);
            }
        }
    }
}

/// The collected DB is well formed and names the same clauses.
proof fn lemma_collected(d0: &ClauseDb, d1: &ClauseDb)
    requires
        d0.collect_inv(d1.arena@, d1.refs@, d1.freed@, d0.refs@.len() as int, d0.refs@.len() as int),
    ensures
        db_wf(d1),
        db_view(d1) == db_view(d0),
{
    assert(db_view(d1) =~= db_view(d0));
}

/// The clause whose header starts at arena word `c`.
pub(crate) closed spec fn entry_at(arena: Seq<u32>, c: int) -> ClauseEntry {
    ClauseEntry {
        lits: Seq::new(arena[c + 1] as nat, |k: int| (#[verifier::truncate] (arena[c + 6 + k] as i32)) as int),
        id: id_of_words(arena[c + 4], arena[c + 5]),
        deleted: arena[c + 2] & DELETED != 0,
        learned: arena[c + 2] & LEARNED != 0,
    }
}

/// The proof ID stored in two words, low word first.
pub(crate) closed spec fn id_of_words(lo: u32, hi: u32) -> int {
    (#[verifier::truncate] ((((hi as u64) << 32u64) | (lo as u64)) as i64)) as int
}

/// One past the last arena word of the clause whose header starts at `c`.
pub(crate) closed spec fn end_at(arena: Seq<u32>, c: int) -> int {
    c + 6 + arena[c + 1]
}

/// There are fewer than 2^31 clauses, and a clause whose arena space was freed is deleted. The
/// arena holds the header and literals of every other clause, in order of index, with no two
/// clauses overlapping, and every saved scan position is at least 2.
pub(crate) closed spec fn db_wf(db: &ClauseDb) -> bool {
    wf_of(db.arena@, db.refs@, db.freed@)
}

/// `db_wf` for the arena `arena`, the slots `refs` and the freed clauses `freed`.
spec fn wf_of(arena: Seq<u32>, refs: Seq<u32>, freed: Seq<ClauseEntry>) -> bool {
    &&& refs.len() == freed.len()
    &&& refs.len() < 0x8000_0000
    &&& forall|ci: int| 0 <= ci < refs.len() ==> {
        &&& #[trigger] refs[ci] == FREED ==> freed[ci].deleted
        &&& refs[ci] != FREED ==> {
            &&& refs[ci] + 6 <= arena.len()
            &&& end_at(arena, refs[ci] as int) <= arena.len()
            &&& arena[refs[ci] as int] >= 2
        }
    }
    &&& forall|ci: int, cj: int| 0 <= ci < cj < refs.len() && refs[ci] != FREED && refs[cj] != FREED ==>
        end_at(arena, #[trigger] refs[ci] as int) <= #[trigger] refs[cj]
}

/// There are fewer than 2^31 clauses.
pub(crate) proof fn lemma_db_len_bound(db: &ClauseDb)
    requires
        db_wf(db),
    ensures
        db_view(db).len() < 0x8000_0000,
{
}

/// A clause that is not deleted is still stored in the arena.
proof fn lemma_resident(db: &ClauseDb, ci: int)
    requires
        db_wf(db),
        0 <= ci < db.refs@.len(),
        !db_view(db)[ci].deleted,
    ensures
        db.refs@[ci] != FREED,
{
}

/// The `freed` entry of a clause that is still stored in the arena; it is never read.
pub(crate) open spec fn not_freed() -> ClauseEntry {
    ClauseEntry { lits: Seq::empty(), id: 0, deleted: true, learned: false }
}

/// The clauses the arena holds, by index.
pub(crate) closed spec fn db_view(db: &ClauseDb) -> Seq<ClauseEntry> {
    view_of(db.arena@, db.refs@, db.freed@)
}

/// `db_view` for the arena `arena`, the slots `refs` and the freed clauses `freed`.
spec fn view_of(arena: Seq<u32>, refs: Seq<u32>, freed: Seq<ClauseEntry>) -> Seq<ClauseEntry> {
    Seq::new(refs.len(), |ci: int| if refs[ci] == FREED { freed[ci] } else { entry_at(arena, refs[ci] as int) })
}

// `zero_act_bits` and `bumped_act_bits` are plain Rust (float operations). These claim nothing:
// the activity word is not part of `db_view`.
#[allow(unsafe_code)]
pub(crate) assume_specification[ zero_act_bits ]() -> u32;

#[allow(unsafe_code)]
pub(crate) assume_specification[ debug_check_lbd ](lbd: u32);

#[allow(unsafe_code)]
pub(crate) assume_specification[ bumped_act_bits ](bits: u32) -> u32;

/// A new clause is not marked deleted, and is marked learned exactly when `learned` is.
proof fn lemma_glue_not_deleted(lbd: u32, learned: bool)
    ensures
        ((lbd & LBD_MASK) | if learned { LEARNED } else { 0u32 }) & DELETED == 0,
        (((lbd & LBD_MASK) | if learned { LEARNED } else { 0u32 }) & LEARNED != 0) == learned,
{
    let w: u32 = if learned { LEARNED } else { 0u32 };
    assert(w == 0x8000_0000u32 || w == 0u32);
    assert(((lbd & 0x3fff_ffffu32) | w) & 0x4000_0000u32 == 0u32) by (bit_vector)
        requires w == 0x8000_0000u32 || w == 0u32;
    if learned {
        assert(((lbd & 0x3fff_ffffu32) | 0x8000_0000u32) & 0x8000_0000u32 != 0u32) by (bit_vector);
    } else {
        assert(((lbd & 0x3fff_ffffu32) | 0u32) & 0x8000_0000u32 == 0u32) by (bit_vector);
    }
}

/// Splitting an `i64` into two words and joining them gives it back.
proof fn lemma_id_words(id: i64)
    ensures
        id_of_words(
            #[verifier::truncate] ((#[verifier::truncate] (id as u64)) as u32),
            #[verifier::truncate] (((#[verifier::truncate] (id as u64)) >> 32u64) as u32),
        ) == id as int,
{
    let u: u64 = #[verifier::truncate] (id as u64);
    let lo: u32 = #[verifier::truncate] (u as u32);
    let hi: u32 = #[verifier::truncate] ((u >> 32u64) as u32);
    assert(#[verifier::truncate] ((((hi as u64) << 32u64) | (lo as u64)) as i64) == id) by (bit_vector)
        requires
            u == #[verifier::truncate] (id as u64),
            lo == #[verifier::truncate] (u as u32),
            hi == #[verifier::truncate] ((u >> 32u64) as u32);
}

/// An `i32` stored as a `u32` word reads back as itself.
proof fn lemma_i32_u32_roundtrip(x: i32)
    ensures
        (#[verifier::truncate] ((#[verifier::truncate] (x as u32)) as i32)) == x,
{
    assert((#[verifier::truncate] ((#[verifier::truncate] (x as u32)) as i32)) == x) by (bit_vector);
}

/// Changing only the arena entries of clause `ci`, other than its length, keeps the DB well
/// formed and every other clause's entry.
proof fn lemma_others_unchanged(d0: &ClauseDb, d1: &ClauseDb, ci: int)
    requires
        db_wf(d0),
        0 <= ci < d0.refs@.len(),
        d0.refs@[ci] != FREED,
        d1.refs@ == d0.refs@,
        d1.freed@ == d0.freed@,
        d1.arena@.len() == d0.arena@.len(),
        forall|i: int| 0 <= i < d0.arena@.len()
            && !(d0.refs@[ci] <= i < end_at(d0.arena@, d0.refs@[ci] as int)) ==> d1.arena@[i] == d0.arena@[i],
        d1.arena@[d0.refs@[ci] as int + 1] == d0.arena@[d0.refs@[ci] as int + 1],
        d1.arena@[d0.refs@[ci] as int] >= 2,
    ensures
        db_wf(d1),
        forall|cj: int| 0 <= cj < d0.refs@.len() && cj != ci && d0.refs@[cj] != FREED ==>
            #[trigger] entry_at(d1.arena@, d0.refs@[cj] as int) == entry_at(d0.arena@, d0.refs@[cj] as int),
{
    assert forall|cj: int| 0 <= cj < d0.refs@.len() && d0.refs@[cj] != FREED implies
        end_at(d1.arena@, #[trigger] d0.refs@[cj] as int) == end_at(d0.arena@, d0.refs@[cj] as int) by {
        let c = d0.refs@[cj] as int;
        if cj != ci {
            if cj < ci {
                assert(end_at(d0.arena@, c) <= d0.refs@[ci]);
            } else {
                assert(end_at(d0.arena@, d0.refs@[ci] as int) <= d0.refs@[cj]);
            }
        }
        assert(d1.arena@[c + 1] == d0.arena@[c + 1]);
    }
    assert forall|cj: int| 0 <= cj < d0.refs@.len() && cj != ci && d0.refs@[cj] != FREED implies
        #[trigger] entry_at(d1.arena@, d0.refs@[cj] as int) == entry_at(d0.arena@, d0.refs@[cj] as int) by {
        let c = d0.refs@[cj] as int;
        if cj < ci {
            assert(end_at(d0.arena@, c) <= d0.refs@[ci]);
        } else {
            assert(end_at(d0.arena@, d0.refs@[ci] as int) <= d0.refs@[cj]);
        }
        assert(d1.arena@[c] == d0.arena@[c]);
        assert(d1.arena@[c + 1] == d0.arena@[c + 1]);
        assert(d1.arena@[c + 2] == d0.arena@[c + 2]);
        assert(d1.arena@[c + 4] == d0.arena@[c + 4]);
        assert(d1.arena@[c + 5] == d0.arena@[c + 5]);
        assert(entry_at(d1.arena@, c).lits =~= entry_at(d0.arena@, c).lits);
    }
    assert forall|cj: int| 0 <= cj < d1.refs@.len() && d1.refs@[cj] != FREED implies
        d1.arena@[d1.refs@[cj] as int] >= 2 by {
        if cj != ci {
            let c = d0.refs@[cj] as int;
            if cj < ci {
                assert(end_at(d0.arena@, c) <= d0.refs@[ci]);
            } else {
                assert(end_at(d0.arena@, d0.refs@[ci] as int) <= d0.refs@[cj]);
            }
            assert(d1.arena@[c] == d0.arena@[c]);
        }
    }
}

/// Overwriting a header word that `entry_at` does not read (words 0 and 3) changes no clause.
proof fn lemma_word_unchanged_view(d0: &ClauseDb, d1: &ClauseDb, w: int)
    requires
        db_wf(d0),
        d1.refs@ == d0.refs@,
        d1.freed@ == d0.freed@,
        d1.arena@.len() == d0.arena@.len(),
        0 <= w < d0.arena@.len(),
        forall|i: int| 0 <= i < d0.arena@.len() && i != w ==> d1.arena@[i] == d0.arena@[i],
        exists|ci: int| 0 <= ci < d0.refs@.len() && d0.refs@[ci] != FREED
            && (w == d0.refs@[ci] as int || w == d0.refs@[ci] as int + 3),
        forall|ci: int| 0 <= ci < d0.refs@.len() && d0.refs@[ci] != FREED && w == d0.refs@[ci] ==> d1.arena@[w] >= 2,
    ensures
        db_wf(d1),
        db_view(d1) == db_view(d0),
{
    let ci = choose|ci: int| 0 <= ci < d0.refs@.len() && d0.refs@[ci] != FREED
        && (w == d0.refs@[ci] as int || w == d0.refs@[ci] as int + 3);
    let c = d0.refs@[ci] as int;
    lemma_others_unchanged(d0, d1, ci);
    assert(entry_at(d1.arena@, c).lits =~= entry_at(d0.arena@, c).lits);
    assert(db_view(d1) =~= db_view(d0));
}

/// Setting the deleted bit of clause `ci` marks exactly that clause deleted.
proof fn lemma_mark_deleted_view(d0: &ClauseDb, d1: &ClauseDb, ci: int)
    requires
        db_wf(d0),
        0 <= ci < d0.refs@.len(),
        d0.refs@[ci] != FREED,
        d1.refs@ == d0.refs@,
        d1.freed@ == d0.freed@,
        d1.arena@ == d0.arena@.update(
            d0.refs@[ci] as int + 2,
            d0.arena@[d0.refs@[ci] as int + 2] | DELETED,
        ),
    ensures
        db_wf(d1),
        db_view(d1) == db_view(d0).update(ci, ClauseEntry { deleted: true, ..db_view(d0)[ci] }),
{
    let c = d0.refs@[ci] as int;
    let g = d0.arena@[c + 2];
    assert((g | 0x4000_0000u32) & 0x4000_0000u32 != 0u32) by (bit_vector);
    assert(((g | 0x4000_0000u32) & 0x8000_0000u32 != 0u32) == (g & 0x8000_0000u32 != 0u32)) by (bit_vector);
    lemma_others_unchanged(d0, d1, ci);
    assert(entry_at(d1.arena@, c).lits =~= entry_at(d0.arena@, c).lits);
    assert(db_view(d1) =~= db_view(d0).update(ci, ClauseEntry { deleted: true, ..db_view(d0)[ci] }));
}

/// Swapping two literal words of clause `ci` swaps those literals of that clause only.
proof fn lemma_swap_view(d0: &ClauseDb, d1: &ClauseDb, ci: int, a: int, b: int)
    requires
        db_wf(d0),
        0 <= ci < d0.refs@.len(),
        d0.refs@[ci] != FREED,
        0 <= a < db_view(d0)[ci].lits.len(),
        0 <= b < db_view(d0)[ci].lits.len(),
        d1.refs@ == d0.refs@,
        d1.freed@ == d0.freed@,
        d1.arena@ == d0.arena@
            .update(d0.refs@[ci] as int + 6 + a, d0.arena@[d0.refs@[ci] as int + 6 + b])
            .update(d0.refs@[ci] as int + 6 + b, d0.arena@[d0.refs@[ci] as int + 6 + a]),
    ensures
        db_wf(d1),
        db_view(d1) == db_view(d0).update(
            ci,
            ClauseEntry {
                lits: db_view(d0)[ci].lits.update(a, db_view(d0)[ci].lits[b]).update(b, db_view(d0)[ci].lits[a]),
                ..db_view(d0)[ci]
            },
        ),
{
    let c = d0.refs@[ci] as int;
    lemma_others_unchanged(d0, d1, ci);
    let l0 = db_view(d0)[ci].lits;
    assert(entry_at(d1.arena@, c).lits =~= l0.update(a, l0[b]).update(b, l0[a]));
    assert(db_view(d1) =~= db_view(d0).update(
        ci,
        ClauseEntry { lits: l0.update(a, l0[b]).update(b, l0[a]), ..db_view(d0)[ci] },
    ));
}

} // verus!
