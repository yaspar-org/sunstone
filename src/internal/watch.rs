// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Watch entries, and the contract of their bit-packed clause reference.

use vstd::prelude::*;

verus! {
/// Top bit of a watch's packed clause reference, marking a binary clause.
/// Clause indices must stay below it.
pub(crate) const WATCH_BINARY: u32 = 0x8000_0000;

/// Watch entry: a blocking literal plus the clause, with the binary flag in
/// the reference's top bit. A true blocking literal means the clause holds; a
/// binary clause needs no arena read.
///
/// The packing is private, so the only way to build one is [`Watch::new`],
/// which requires the clause index to fit below [`WATCH_BINARY`].
#[derive(Clone, Copy)]
pub(crate) struct Watch {
    blocking_lit: i32,
    packed: u32,
}

impl Watch {
    pub(crate) fn new(blocking_lit: i32, clause: usize, binary: bool) -> (w: Watch)
        requires
            clause < WATCH_BINARY,
        ensures
            w.spec_blocking_lit() == blocking_lit,
            w.spec_clause() == clause,
            w.spec_binary() == binary,
    {
        debug_assert!(clause < WATCH_BINARY as usize);
        let bit = if binary {
            WATCH_BINARY
        } else {
            0
        };
        let packed = (clause as u32) | bit;
        proof { lemma_pack_roundtrip(clause as u32, bit); }
        Watch { blocking_lit, packed }
    }

    #[inline]
    pub(crate) fn blocking_lit(&self) -> (r: i32)
        ensures
            r == self.spec_blocking_lit(),
    {
        self.blocking_lit
    }

    #[inline]
    pub(crate) fn clause(&self) -> (r: usize)
        ensures
            r == self.spec_clause(),
    {
        (self.packed & !WATCH_BINARY) as usize
    }

    #[inline]
    pub(crate) fn binary(&self) -> (r: bool)
        ensures
            r == self.spec_binary(),
    {
        self.packed & WATCH_BINARY != 0
    }
}

#[allow(unused_imports)]
use crate::proof::consistency::*;

/// The literal whose watch list is at index `x` of the watch lists (the inverse of
/// `lit_index_spec`).
pub(crate) open spec fn lit_of_index(x: int) -> int {
    if x % 2 == 0 { x / 2 } else { -(x / 2) }
}

/// Whether `w` is a non-binary watch on clause `c`.
pub(crate) open spec fn nb_on(w: Watch, c: int) -> bool {
    !w.spec_binary() && w.spec_clause() == c
}

/// The number of non-binary watches on clause `c` in the list `ws`.
pub(crate) open spec fn nb_count(ws: Seq<Watch>, c: int) -> nat
    decreases ws.len(),
{
    if ws.len() == 0 {
        0
    } else {
        nb_count(ws.drop_last(), c) + if nb_on(ws.last(), c) { 1nat } else { 0nat }
    }
}

/// How many of the first two literals of `lits` are `l` (none when it has fewer than two).
pub(crate) open spec fn occ2(lits: Seq<int>, l: int) -> nat {
    if lits.len() < 2 {
        0
    } else {
        (if lits[0] == l { 1nat } else { 0nat }) + (if lits[1] == l { 1nat } else { 0nat })
    }
}

/// A binary watch in `l`'s list with blocking literal `b`: the clause is exactly `l` and `b`.
pub(crate) open spec fn binary_ok(lits: Seq<int>, l: int, b: int) -> bool {
    &&& lits.len() == 2
    &&& (lits[0] == l && lits[1] == b) || (lits[0] == b && lits[1] == l)
}

/// The watch lists fit the clause DB:
/// - every watch names a live clause of the DB, and its blocking literal is a literal of that clause;
/// - a binary watch in `l`'s list is on a two-literal clause of `l` and its blocking literal;
/// - `l`'s list has no more non-binary watches on a clause than the clause has copies of `l` in
///   its first two positions (the watched positions).
///
/// Lists `0` and `1` belong to no literal and are never visited.
pub(crate) open spec fn watches_ok(ws: Seq<Seq<Watch>>, db: Seq<ClauseEntry>) -> bool {
    &&& forall|x: int, p: int| 0 <= x < ws.len() && 0 <= p < ws[x].len() ==> {
        &&& (#[trigger] ws[x][p]).spec_clause() < db.len()
        &&& !db[ws[x][p].spec_clause() as int].deleted
        &&& db[ws[x][p].spec_clause() as int].lits.contains(ws[x][p].spec_blocking_lit() as int)
    }
    &&& forall|x: int, p: int| 2 <= x < ws.len() && 0 <= p < ws[x].len()
        && (#[trigger] ws[x][p]).spec_binary() ==>
        binary_ok(db[ws[x][p].spec_clause() as int].lits, lit_of_index(x), ws[x][p].spec_blocking_lit() as int)
    &&& forall|x: int, c: int| 2 <= x < ws.len() && 0 <= c < db.len() ==>
        #[trigger] nb_count(ws[x], c) <= occ2(#[trigger] db[c].lits, lit_of_index(x))
}

/// No watch names clause `c`.
pub(crate) open spec fn unwatched(ws: Seq<Seq<Watch>>, c: int) -> bool {
    forall|x: int, p: int| 0 <= x < ws.len() && 0 <= p < ws[x].len() ==> (#[trigger] ws[x][p]).spec_clause() != c
}

/// The watch lists, as sequences.
pub(crate) open spec fn watch_lists(ws: Seq<Vec<Watch>>) -> Seq<Seq<Watch>> {
    ws.map_values(|v: Vec<Watch>| v@)
}

/// `lit_of_index` undoes `lit_index_spec`, and a nonzero literal's list is at index 2 or above.
pub(crate) proof fn lemma_lit_of_index(l: int)
    requires
        l != 0,
    ensures
        lit_of_index(super::lit_index_spec(l)) == l,
        super::lit_index_spec(l) >= 2,
{
}

/// Appending a watch counts it once.
pub(crate) proof fn lemma_nb_count_push(ws: Seq<Watch>, w: Watch, c: int)
    ensures
        nb_count(ws.push(w), c) == nb_count(ws, c) + if nb_on(w, c) { 1nat } else { 0nat },
{
    assert(ws.push(w).drop_last() =~= ws);
}

/// Counting over two lists back to back adds up.
pub(crate) proof fn lemma_nb_count_concat(a: Seq<Watch>, b: Seq<Watch>, c: int)
    ensures
        nb_count(a + b, c) == nb_count(a, c) + nb_count(b, c),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        lemma_nb_count_concat(a, b.drop_last(), c);
        assert((a + b).drop_last() =~= a + b.drop_last());
    }
}

/// A list holding a non-binary watch on `c` counts at least one.
pub(crate) proof fn lemma_nb_count_pos(ws: Seq<Watch>, p: int, c: int)
    requires
        0 <= p < ws.len(),
        nb_on(ws[p], c),
    ensures
        nb_count(ws, c) >= 1,
{
    let a = ws.subrange(0, p);
    let b = ws.subrange(p, ws.len() as int);
    assert(ws =~= a + b);
    lemma_nb_count_concat(a, b, c);
    let b1 = b.subrange(1, b.len() as int);
    assert(b =~= seq![ws[p]] + b1);
    lemma_nb_count_concat(seq![ws[p]], b1, c);
    assert(seq![ws[p]].drop_last() =~= Seq::<Watch>::empty());
}

/// Replacing a watch by one on the same clause with the same binary flag changes no count.
pub(crate) proof fn lemma_nb_count_update(ws: Seq<Watch>, p: int, w: Watch, c: int)
    requires
        0 <= p < ws.len(),
        w.spec_clause() == ws[p].spec_clause(),
        w.spec_binary() == ws[p].spec_binary(),
    ensures
        nb_count(ws.update(p, w), c) == nb_count(ws, c),
{
    let a = ws.subrange(0, p);
    let b1 = ws.subrange(p + 1, ws.len() as int);
    assert(ws =~= a + (seq![ws[p]] + b1));
    assert(ws.update(p, w) =~= a + (seq![w] + b1));
    lemma_nb_count_concat(a, seq![ws[p]] + b1, c);
    lemma_nb_count_concat(a, seq![w] + b1, c);
    lemma_nb_count_concat(seq![ws[p]], b1, c);
    lemma_nb_count_concat(seq![w], b1, c);
    assert(seq![ws[p]].drop_last() =~= Seq::<Watch>::empty());
    assert(seq![w].drop_last() =~= Seq::<Watch>::empty());
}

/// A list whose watches all name clauses below `c` has no watch on `c`.
pub(crate) proof fn lemma_nb_count_zero(ws: Seq<Watch>, c: int)
    requires
        forall|p: int| 0 <= p < ws.len() ==> (#[trigger] ws[p]).spec_clause() < c,
    ensures
        nb_count(ws, c) == 0,
    decreases ws.len(),
{
    if ws.len() > 0 {
        lemma_nb_count_zero(ws.drop_last(), c);
        assert(ws.last() == ws[ws.len() - 1]);
    }
}

/// Watching a new clause `ci` (no watch names it yet) on its first two literals `l0` and `l1`,
/// each watch blocked by the other literal, keeps the watch lists fitting the clause DB.
pub(crate) proof fn lemma_watch_new_clause(
    ws: Seq<Seq<Watch>>,
    db: Seq<ClauseEntry>,
    ci: int,
    l0: int,
    l1: int,
    w0: Watch,
    w1: Watch,
)
    requires
        watches_ok(ws, db),
        0 <= ci < db.len(),
        !db[ci].deleted,
        db[ci].lits.len() >= 2,
        db[ci].lits[0] == l0,
        db[ci].lits[1] == l1,
        l0 != 0,
        l1 != 0,
        2 <= super::lit_index_spec(l0) < ws.len(),
        2 <= super::lit_index_spec(l1) < ws.len(),
        lit_of_index(super::lit_index_spec(l0)) == l0,
        lit_of_index(super::lit_index_spec(l1)) == l1,
        forall|x: int, p: int| 0 <= x < ws.len() && 0 <= p < ws[x].len() ==>
            (#[trigger] ws[x][p]).spec_clause() < ci,
        w0.spec_blocking_lit() as int == l1,
        w1.spec_blocking_lit() as int == l0,
        w0.spec_clause() == ci,
        w1.spec_clause() == ci,
        w0.spec_binary() == (db[ci].lits.len() == 2),
        w1.spec_binary() == (db[ci].lits.len() == 2),
    ensures
        ({
            let x0 = super::lit_index_spec(l0);
            let x1 = super::lit_index_spec(l1);
            let ws1 = ws.update(x0, ws[x0].push(w0));
            watches_ok(ws1.update(x1, ws1[x1].push(w1)), db)
        }),
{
    let x0 = super::lit_index_spec(l0);
    let x1 = super::lit_index_spec(l1);
    let ws1 = ws.update(x0, ws[x0].push(w0));
    let ws2 = ws1.update(x1, ws1[x1].push(w1));
    // the new lists are the old ones with the new watches at the end
    assert forall|x: int| 0 <= x < ws.len() implies
        #[trigger] ws2[x] == if x == x0 && x == x1 { ws[x].push(w0).push(w1) }
            else if x == x0 { ws[x].push(w0) }
            else if x == x1 { ws[x].push(w1) }
            else { ws[x] } by {}
    assert(db[ci].lits.contains(l0) && db[ci].lits.contains(l1)) by {
        assert(db[ci].lits[0] == l0 && db[ci].lits[1] == l1);
    }
    assert forall|x: int, p: int| 0 <= x < ws2.len() && 0 <= p < ws2[x].len() implies {
        &&& (#[trigger] ws2[x][p]).spec_clause() < db.len()
        &&& !db[ws2[x][p].spec_clause() as int].deleted
        &&& db[ws2[x][p].spec_clause() as int].lits.contains(ws2[x][p].spec_blocking_lit() as int)
    } by {
        if p < ws[x].len() {
            assert(ws2[x][p] == ws[x][p]);
        }
    }
    assert forall|x: int, p: int| 2 <= x < ws2.len() && 0 <= p < ws2[x].len()
        && (#[trigger] ws2[x][p]).spec_binary() implies
        binary_ok(db[ws2[x][p].spec_clause() as int].lits, lit_of_index(x), ws2[x][p].spec_blocking_lit() as int) by {
        if p < ws[x].len() {
            assert(ws2[x][p] == ws[x][p]);
        }
    }
    assert forall|x: int, c: int| 2 <= x < ws2.len() && 0 <= c < db.len() implies
        #[trigger] nb_count(ws2[x], c) <= occ2(#[trigger] db[c].lits, lit_of_index(x)) by {
        assert(nb_count(ws[x], c) <= occ2(db[c].lits, lit_of_index(x)));
        if c == ci {
            lemma_nb_count_zero(ws[x], ci);
        }
        lemma_nb_count_push(ws[x], w0, c);
        lemma_nb_count_push(ws[x], w1, c);
        lemma_nb_count_push(ws[x].push(w0), w1, c);
    }
}

/// The number of watches (binary or not) on clause `c` in the list `ws`.
pub(crate) open spec fn watch_count(ws: Seq<Watch>, c: int) -> nat
    decreases ws.len(),
{
    if ws.len() == 0 {
        0
    } else {
        watch_count(ws.drop_last(), c) + if ws.last().spec_clause() == c { 1nat } else { 0nat }
    }
}

/// Appending a watch counts it once.
pub(crate) proof fn lemma_watch_count_push(ws: Seq<Watch>, w: Watch, c: int)
    ensures
        watch_count(ws.push(w), c) == watch_count(ws, c) + if w.spec_clause() == c { 1nat } else { 0nat },
{
    assert(ws.push(w).drop_last() =~= ws);
}

/// Counting over two lists back to back adds up.
pub(crate) proof fn lemma_watch_count_concat(a: Seq<Watch>, b: Seq<Watch>, c: int)
    ensures
        watch_count(a + b, c) == watch_count(a, c) + watch_count(b, c),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        lemma_watch_count_concat(a, b.drop_last(), c);
        assert((a + b).drop_last() =~= a + b.drop_last());
    }
}

/// A single watch counts once for its own clause.
pub(crate) proof fn lemma_watch_count_one(w: Watch, c: int)
    ensures
        watch_count(seq![w], c) == if w.spec_clause() == c { 1nat } else { 0nat },
{
    assert(seq![w].drop_last() =~= Seq::<Watch>::empty());
    assert(watch_count(Seq::<Watch>::empty(), c) == 0);
    assert(seq![w].last() == w);
}

/// A list counts a watch on `c` exactly when it has one.
pub(crate) proof fn lemma_watch_count_pos(ws: Seq<Watch>, c: int)
    ensures
        watch_count(ws, c) >= 1 <==> exists|p: int| 0 <= p < ws.len() && (#[trigger] ws[p]).spec_clause() == c,
    decreases ws.len(),
{
    if ws.len() > 0 {
        lemma_watch_count_pos(ws.drop_last(), c);
        if exists|p: int| 0 <= p < ws.drop_last().len() && (#[trigger] ws.drop_last()[p]).spec_clause() == c {
            let p = choose|p: int| 0 <= p < ws.drop_last().len() && (#[trigger] ws.drop_last()[p]).spec_clause() == c;
            assert(ws[p] == ws.drop_last()[p]);
        }
        if exists|p: int| 0 <= p < ws.len() && (#[trigger] ws[p]).spec_clause() == c {
            let p = choose|p: int| 0 <= p < ws.len() && (#[trigger] ws[p]).spec_clause() == c;
            if p < ws.len() - 1 {
                assert(ws.drop_last()[p] == ws[p]);
            }
        }
    }
}

/// Replacing a watch by one on the same clause changes no count.
pub(crate) proof fn lemma_watch_count_update(ws: Seq<Watch>, p: int, w: Watch, c: int)
    requires
        0 <= p < ws.len(),
        w.spec_clause() == ws[p].spec_clause(),
    ensures
        watch_count(ws.update(p, w), c) == watch_count(ws, c),
{
    let a = ws.subrange(0, p);
    let b1 = ws.subrange(p + 1, ws.len() as int);
    assert(ws =~= a + (seq![ws[p]] + b1));
    assert(ws.update(p, w) =~= a + (seq![w] + b1));
    lemma_watch_count_concat(a, seq![ws[p]] + b1, c);
    lemma_watch_count_concat(a, seq![w] + b1, c);
    lemma_watch_count_concat(seq![ws[p]], b1, c);
    lemma_watch_count_concat(seq![w], b1, c);
    lemma_watch_count_one(ws[p], c);
    lemma_watch_count_one(w, c);
}

/// Every live clause of two or more literals is watched on its first two literals: the list of a
/// literal has at least as many watches on the clause as the clause has copies of the literal in
/// its first two positions.
pub(crate) open spec fn watched_first_two(ws: Seq<Seq<Watch>>, db: Seq<ClauseEntry>) -> bool {
    forall|x: int, c: int| 2 <= x < ws.len() && 0 <= c < db.len() && !(#[trigger] db[c]).deleted
        && db[c].lits.len() >= 2 ==> occ2(db[c].lits, lit_of_index(x)) <= #[trigger] watch_count(ws[x], c)
}

/// Clause `lits` has a literal on the trail `t` at a position of level 0, or of a level that
/// started (`ls`) no later than position `j`.
pub(crate) open spec fn clause_true_by_position(t: Seq<int>, lv: Seq<int>, ls: Seq<int>, lits: Seq<int>, j: int) -> bool {
    exists|k: int| 0 <= k < t.len() && #[trigger] lits.contains(t[k]) && (lv[k] == 0 || ls[lv[k] - 1] <= j)
}

/// Clause `lits` has a literal on the trail at level 0.
pub(crate) open spec fn clause_true_at_root(t: Seq<int>, lv: Seq<int>, lits: Seq<int>) -> bool {
    exists|k: int| 0 <= k < t.len() && #[trigger] lits.contains(t[k]) && lv[k] == 0
}

/// The two-watched-literal invariant for clause `lits`: when its first two literals are both false
/// at trail positions below the propagation cursor `p`, the clause is true by the later of the two
/// positions (`clause_true_by_position`, `later_position`).
pub(crate) open spec fn clause_two_watched_invariant(t: Seq<int>, lv: Seq<int>, ls: Seq<int>, p: int, lits: Seq<int>) -> bool {
    forall|j0: int, j1: int| #![trigger t[j0], t[j1]]
        0 <= j0 < p && 0 <= j1 < p && t[j0] == -lits[0] && t[j1] == -lits[1]
        ==> clause_true_by_position(t, lv, ls, lits, later_position(j0, j1))
}

/// The later of two trail positions.
pub(crate) open spec fn later_position(j0: int, j1: int) -> int {
    if j0 < j1 { j1 } else { j0 }
}

/// Propagation up to the cursor `p` missed nothing in clause `lits`: a clause of fewer than two
/// literals is true at level 0, and a longer one keeps the two-watched-literal invariant.
pub(crate) open spec fn clause_watch_complete(t: Seq<int>, lv: Seq<int>, ls: Seq<int>, p: int, lits: Seq<int>) -> bool {
    if lits.len() < 2 {
        clause_true_at_root(t, lv, lits)
    } else {
        clause_two_watched_invariant(t, lv, ls, p, lits)
    }
}

/// Propagation up to the cursor `p` missed nothing in any live clause (`clause_watch_complete`).
pub(crate) open spec fn clauses_watch_complete(db: Seq<ClauseEntry>, t: Seq<int>, lv: Seq<int>, ls: Seq<int>, p: int) -> bool {
    forall|c: int| 0 <= c < db.len() && !(#[trigger] db[c]).deleted ==> clause_watch_complete(t, lv, ls, p, db[c].lits)
}

/// The completeness invariant of the watches: the cursor `p` is inside the trail and at or past
/// the start of the current level, every live clause is watched on its first two literals, and
/// propagation up to `p` missed nothing in any live clause (`clauses_watch_complete`).
#[verifier::opaque]
pub(crate) open spec fn watch_complete(
    ws: Seq<Seq<Watch>>,
    db: Seq<ClauseEntry>,
    t: Seq<int>,
    lv: Seq<int>,
    ls: Seq<int>,
    p: int,
) -> bool {
    &&& 0 <= p <= t.len()
    &&& ls.len() > 0 ==> ls.last() <= p
    &&& watched_first_two(ws, db)
    &&& clauses_watch_complete(db, t, lv, ls, p)
}

/// Appending literals to the trail at the current level starts (or, with `p` at the end, opening
/// new levels after it) keeps `clauses_watch_complete`.
pub(crate) proof fn lemma_clauses_watch_complete_grow(
    db: Seq<ClauseEntry>, t: Seq<int>, lv: Seq<int>, ls: Seq<int>, t1: Seq<int>, lv1: Seq<int>, ls1: Seq<int>, p: int,
)
    requires
        clauses_watch_complete(db, t, lv, ls, p),
        t.len() <= t1.len(),
        lv.len() == t.len(),
        lv1.len() == t1.len(),
        forall|k: int| 0 <= k < t.len() ==> #[trigger] t1[k] == t[k] && lv1[k] == lv[k],
        forall|k: int| 0 <= k < t.len() ==> 0 <= #[trigger] lv[k] <= ls.len(),
        ls.len() <= ls1.len(),
        forall|d: int| 0 <= d < ls.len() ==> #[trigger] ls1[d] == ls[d],
        0 <= p <= t.len(),
    ensures
        clauses_watch_complete(db, t1, lv1, ls1, p),
{
    assert forall|c: int| 0 <= c < db.len() && !(#[trigger] db[c]).deleted implies
        clause_watch_complete(t1, lv1, ls1, p, db[c].lits) by {
        let lits = db[c].lits;
        assert(clause_watch_complete(t, lv, ls, p, lits));
        if lits.len() < 2 {
            let k = choose|k: int| 0 <= k < t.len() && #[trigger] lits.contains(t[k]) && lv[k] == 0;
            assert(t1[k] == t[k]);
        } else {
            assert forall|j0: int, j1: int| #![trigger t1[j0], t1[j1]]
                0 <= j0 < p && 0 <= j1 < p && t1[j0] == -lits[0] && t1[j1] == -lits[1]
                implies clause_true_by_position(t1, lv1, ls1, lits, later_position(j0, j1)) by {
                let j = later_position(j0, j1);
                assert(t1[j0] == t[j0] && t1[j1] == t[j1]);
                assert(clause_true_by_position(t, lv, ls, lits, j));
                let k = choose|k: int| 0 <= k < t.len() && #[trigger] lits.contains(t[k]) && (lv[k] == 0 || ls[lv[k] - 1] <= j);
                assert(t1[k] == t[k]);
                if lv[k] != 0 {
                    assert(ls1[lv[k] - 1] == ls[lv[k] - 1]);
                }
            }
        }
    }
}

/// At the root, moving the propagation cursor back to the start keeps the watches complete.
pub(crate) proof fn lemma_watch_complete_reset(ws: Seq<Seq<Watch>>, db: Seq<ClauseEntry>, t: Seq<int>, lv: Seq<int>, ls: Seq<int>, p: int)
    requires
        watch_complete(ws, db, t, lv, ls, p),
        ls.len() == 0,
    ensures
        watch_complete(ws, db, t, lv, ls, 0),
{
    reveal(watch_complete);
    assert forall|c: int| 0 <= c < db.len() && !(#[trigger] db[c]).deleted implies
        clause_watch_complete(t, lv, ls, 0, db[c].lits) by {
        assert(clause_watch_complete(t, lv, ls, p, db[c].lits));
    }
}

/// At a propagation fixpoint (`p` at the end of the trail) where every literal of every live
/// clause is assigned, every live clause has a true literal.
pub(crate) proof fn lemma_fixpoint_true(db: Seq<ClauseEntry>, t: Seq<int>, lv: Seq<int>, ls: Seq<int>, c: int)
    requires
        clauses_watch_complete(db, t, lv, ls, t.len() as int),
        0 <= c < db.len(),
        !db[c].deleted,
        forall|m: int| #[trigger] db[c].lits.contains(m) ==> t.contains(m) || t.contains(-m),
    ensures
        exists|l: int| #[trigger] db[c].lits.contains(l) && t.contains(l),
{
    let lits = db[c].lits;
    assert(clause_watch_complete(t, lv, ls, t.len() as int, lits));
    if lits.len() < 2 {
        let k = choose|k: int| 0 <= k < t.len() && #[trigger] lits.contains(t[k]) && lv[k] == 0;
        assert(t.contains(t[k]));
    } else {
        assert(lits.contains(lits[0]) && lits.contains(lits[1]));
        if !t.contains(lits[0]) && !t.contains(lits[1]) {
            let j0 = choose|j: int| 0 <= j < t.len() && t[j] == -lits[0];
            let j1 = choose|j: int| 0 <= j < t.len() && t[j] == -lits[1];
            let j = later_position(j0, j1);
            assert(clause_true_by_position(t, lv, ls, lits, j));
            let k = choose|k: int| 0 <= k < t.len() && #[trigger] lits.contains(t[k]) && (lv[k] == 0 || ls[lv[k] - 1] <= j);
            assert(t.contains(t[k]));
        }
    }
}
} // verus!

verus! {
/// A clause DB change that keeps every existing clause's literals as they are (it may append
/// clauses, or change other fields such as the deleted flag of a clause no watch names) keeps the
/// watch lists fitting it. No watch names an appended clause.
pub(crate) proof fn lemma_watches_lits_kept(ws: Seq<Seq<Watch>>, db: Seq<ClauseEntry>, db1: Seq<ClauseEntry>)
    requires
        watches_ok(ws, db),
        db.len() <= db1.len(),
        forall|c: int| 0 <= c < db.len() ==> #[trigger] db1[c].lits == db[c].lits,
        forall|c: int| 0 <= c < db.len() && #[trigger] db1[c].deleted && !db[c].deleted ==> unwatched(ws, c),
    ensures
        watches_ok(ws, db1),
        forall|x: int, p: int| 0 <= x < ws.len() && 0 <= p < ws[x].len() ==>
            (#[trigger] ws[x][p]).spec_clause() < db.len(),
{
    assert forall|x: int, c: int| 2 <= x < ws.len() && 0 <= c < db1.len() implies
        #[trigger] nb_count(ws[x], c) <= occ2(#[trigger] db1[c].lits, lit_of_index(x)) by {
        if c < db.len() {
            assert(nb_count(ws[x], c) <= occ2(db[c].lits, lit_of_index(x)));
        } else {
            assert forall|p: int| 0 <= p < ws[x].len() implies (#[trigger] ws[x][p]).spec_clause() < c by {}
            lemma_nb_count_zero(ws[x], c);
        }
    }
    assert forall|x: int, p: int| 0 <= x < ws.len() && 0 <= p < ws[x].len() implies {
        &&& (#[trigger] ws[x][p]).spec_clause() < db1.len()
        &&& !db1[ws[x][p].spec_clause() as int].deleted
        &&& db1[ws[x][p].spec_clause() as int].lits.contains(ws[x][p].spec_blocking_lit() as int)
    } by {
        let c = ws[x][p].spec_clause() as int;
        assert(db1[c].lits == db[c].lits);
        if db1[c].deleted {
            assert(!db[c].deleted);
            assert(unwatched(ws, c));
        }
    }
    assert forall|x: int, p: int| 2 <= x < ws.len() && 0 <= p < ws[x].len()
        && (#[trigger] ws[x][p]).spec_binary() implies
        binary_ok(db1[ws[x][p].spec_clause() as int].lits, lit_of_index(x), ws[x][p].spec_blocking_lit() as int) by {
        assert(db1[ws[x][p].spec_clause() as int].lits == db[ws[x][p].spec_clause() as int].lits);
    }
}
} // verus!

verus! {

impl Watch {
    pub(crate) closed spec fn spec_blocking_lit(self) -> i32 {
        self.blocking_lit
    }

    /// The clause index the packed reference encodes.
    pub(crate) closed spec fn spec_clause(self) -> u32 {
        self.packed & !WATCH_BINARY
    }

    /// Whether the packed reference marks the clause binary.
    pub(crate) closed spec fn spec_binary(self) -> bool {
        self.packed & WATCH_BINARY != 0
    }
}

/// Packing a clause index together with the binary flag loses neither: masking
/// off the top bit recovers the index, and the top bit recovers the flag.
proof fn lemma_pack_roundtrip(clause: u32, bit: u32)
    requires
        clause < WATCH_BINARY,
        bit == 0 || bit == WATCH_BINARY,
    ensures
        (clause | bit) & !WATCH_BINARY == clause,
        ((clause | bit) & WATCH_BINARY != 0) == (bit == WATCH_BINARY),
{
    assert((clause | bit) & !0x8000_0000u32 == clause) by (bit_vector)
        requires
            clause < 0x8000_0000u32,
            bit == 0u32 || bit == 0x8000_0000u32,
    ;
    assert(((clause | bit) & 0x8000_0000u32 != 0) == (bit == 0x8000_0000u32)) by (bit_vector)
        requires
            clause < 0x8000_0000u32,
            bit == 0u32 || bit == 0x8000_0000u32,
    ;
}

} // verus!
