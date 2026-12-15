// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Lemmas for `src/internal/propagate.rs`.

use vstd::prelude::*;

verus! {

#[allow(unused_imports)]
use crate::internal::*;
#[allow(unused_imports)]
use crate::internal::incremental::IncrementalState;
#[allow(unused_imports)]
use crate::internal::propagate::*;
#[allow(unused_imports)]
use crate::internal::{Internal, Watch, lit_index};
#[allow(unused_imports)]
use std::time::Instant;
#[allow(unused_imports)]
use crate::proof::consistency::*;
#[allow(unused_imports)]
use crate::proof::refutation::*;
#[allow(unused_imports)]
use crate::proof::trail::*;
#[allow(unused_imports)]
use crate::specs::satisfiability::*;
#[allow(unused_imports)]
use crate::internal::assignment::*;
#[allow(unused_imports)]
use crate::internal::clausedb::*;
#[allow(unused_imports)]
use crate::internal::watch::*;

/// A step that keeps the clauses' literals (as sets) and every trail literal keeps the kept
/// watches on true clauses, and so does keeping one more watch on a clause with a true literal.
pub(crate) proof fn lemma_kept_watches_on_true_clauses_step(
    db: Seq<ClauseEntry>,
    t: Seq<int>,
    v: Seq<Watch>,
    j: int,
    db1: Seq<ClauseEntry>,
    t1: Seq<int>,
    v1: Seq<Watch>,
    j1: int,
)
    requires
        kept_watches_on_true_clauses(db, t, v, j),
        j <= j1 <= j + 1,
        forall|k: int| 0 <= k < j ==> v1[k] == v[k],
        db1.len() == db.len(),
        forall|c: int| 0 <= c < db.len() ==> #[trigger] same_lits(db1[c].lits, db[c].lits),
        forall|l: int| t.contains(l) ==> t1.contains(l),
        j1 == j + 1 ==> v1[j].spec_clause() < db1.len()
            && exists|l: int| #[trigger] db1[v1[j].spec_clause() as int].lits.contains(l) && t1.contains(l),
    ensures
        kept_watches_on_true_clauses(db1, t1, v1, j1),
{
    reveal(kept_watches_on_true_clauses);
    assert forall|k: int| #![trigger v1[k]] 0 <= k < j1 implies {
        &&& v1[k].spec_clause() < db1.len()
        &&& exists|l: int| #[trigger] db1[v1[k].spec_clause() as int].lits.contains(l) && t1.contains(l)
    } by {
        if k < j {
            assert(v1[k] == v[k]);
            let c = v[k].spec_clause() as int;
            let l = choose|l: int| #[trigger] db[c].lits.contains(l) && t.contains(l);
            assert(same_lits(db1[c].lits, db[c].lits));
            assert(db1[c].lits.contains(l));
        }
    }
}

/// Appending a literal to the trail at a level up to the current one keeps the watches complete.
pub(crate) proof fn lemma_watch_complete_push(
    ws: Seq<Seq<Watch>>,
    db: Seq<ClauseEntry>,
    t: Seq<int>,
    lv: Seq<int>,
    ls: Seq<int>,
    p: int,
    t1: Seq<int>,
    lv1: Seq<int>,
)
    requires
        watch_complete(ws, db, t, lv, ls, p),
        lv.len() == t.len(),
        t1 == t.push(t1.last()),
        lv1 == lv.push(lv1.last()),
        forall|k: int| 0 <= k < t.len() ==> 0 <= #[trigger] lv[k] <= ls.len(),
    ensures
        watch_complete(ws, db, t1, lv1, ls, p),
{
    reveal(watch_complete);
    lemma_clauses_watch_complete_grow(db, t, lv, ls, t1, lv1, ls, p);
}

/// Swapping the first two literals of clause `ci` keeps the watches complete.
pub(crate) proof fn lemma_watch_complete_swap01(
    ws: Seq<Seq<Watch>>,
    db: Seq<ClauseEntry>,
    t: Seq<int>,
    lv: Seq<int>,
    ls: Seq<int>,
    p: int,
    ci: int,
)
    requires
        watch_complete(ws, db, t, lv, ls, p),
        0 <= ci < db.len(),
        db[ci].lits.len() >= 2,
    ensures
        watch_complete(ws, with_swapped(db, ci, 0, 1), t, lv, ls, p),
{
    reveal(watch_complete);
    let db1 = with_swapped(db, ci, 0, 1);
    let lits = db[ci].lits;
    let lits1 = db1[ci].lits;
    assert(lits1[0] == lits[1] && lits1[1] == lits[0] && lits1.len() == lits.len());
    assert forall|l: int| lits1.contains(l) <==> lits.contains(l) by {
        if lits1.contains(l) {
            let k = choose|k: int| 0 <= k < lits1.len() && lits1[k] == l;
            if k == 0 { assert(lits[1] == l); } else if k == 1 { assert(lits[0] == l); } else { assert(lits[k] == l); }
        }
        if lits.contains(l) {
            let k = choose|k: int| 0 <= k < lits.len() && lits[k] == l;
            if k == 0 { assert(lits1[1] == l); } else if k == 1 { assert(lits1[0] == l); } else { assert(lits1[k] == l); }
        }
    }
    assert forall|x: int, c: int| 2 <= x < ws.len() && 0 <= c < db1.len() && !(#[trigger] db1[c]).deleted
        && db1[c].lits.len() >= 2 implies occ2(db1[c].lits, lit_of_index(x)) <= #[trigger] watch_count(ws[x], c) by {
        assert(db[c].deleted == db1[c].deleted);
        assert(occ2(db[c].lits, lit_of_index(x)) <= watch_count(ws[x], c));
    }
    assert forall|c: int| 0 <= c < db1.len() && !(#[trigger] db1[c]).deleted implies
        clause_watch_complete(t, lv, ls, p, db1[c].lits) by {
        assert(db[c].deleted == db1[c].deleted);
        assert(clause_watch_complete(t, lv, ls, p, db[c].lits));
        if c == ci {
            assert forall|j0: int, j1: int| #![trigger t[j0], t[j1]]
                0 <= j0 < p && 0 <= j1 < p && t[j0] == -lits1[0] && t[j1] == -lits1[1]
                implies clause_true_by_position(t, lv, ls, lits1, later_position(j0, j1)) by {
                let j = later_position(j0, j1);
                assert(later_position(j1, j0) == j);
                assert(clause_true_by_position(t, lv, ls, lits, j));
                let k = choose|k: int| 0 <= k < t.len() && #[trigger] lits.contains(t[k]) && (lv[k] == 0 || ls[lv[k] - 1] <= j);
                assert(lits1.contains(t[k]));
            }
        }
    }
}

/// Replacing the watch at position `k` of list `x` by one on the same clause keeps the watches
/// complete.
pub(crate) proof fn lemma_watch_complete_refresh(
    ws: Seq<Seq<Watch>>,
    x: int,
    lst: Seq<Watch>,
    k: int,
    w2: Watch,
    db: Seq<ClauseEntry>,
    t: Seq<int>,
    lv: Seq<int>,
    ls: Seq<int>,
    p: int,
)
    requires
        watch_complete(ws.update(x, lst), db, t, lv, ls, p),
        0 <= x < ws.len(),
        0 <= k < lst.len(),
        w2.spec_clause() == lst[k].spec_clause(),
    ensures
        watch_complete(ws.update(x, lst.update(k, w2)), db, t, lv, ls, p),
{
    reveal(watch_complete);
    let a0 = ws.update(x, lst);
    let a1 = ws.update(x, lst.update(k, w2));
    assert forall|z: int, c: int| 2 <= z < a1.len() && 0 <= c < db.len() && !(#[trigger] db[c]).deleted
        && db[c].lits.len() >= 2 implies occ2(db[c].lits, lit_of_index(z)) <= #[trigger] watch_count(a1[z], c) by {
        assert(occ2(db[c].lits, lit_of_index(z)) <= watch_count(a0[z], c));
        if z == x {
            lemma_watch_count_update(lst, k, w2, c);
        } else {
            assert(a1[z] == a0[z]);
        }
    }
}

/// Moving the watch `w` on clause `ci` out of list `x` (of `lits[1]`) into list `y` (of
/// `lits[found]`, which is not false), after swapping literals 1 and `found`, keeps the watches
/// complete.
pub(crate) proof fn lemma_watch_complete_move(
    ws: Seq<Seq<Watch>>,
    x: int,
    kept: Seq<Watch>,
    w: Watch,
    rest: Seq<Watch>,
    y: int,
    w2: Watch,
    db: Seq<ClauseEntry>,
    ci: int,
    found: int,
    t: Seq<int>,
    lv: Seq<int>,
    ls: Seq<int>,
    p: int,
)
    requires
        watch_complete(ws.update(x, kept + seq![w] + rest), db, t, lv, ls, p),
        2 <= x < ws.len(),
        2 <= y < ws.len(),
        0 <= ci < db.len(),
        2 <= found < db[ci].lits.len(),
        w.spec_clause() == ci,
        w2.spec_clause() == ci,
        db[ci].lits[1] == lit_of_index(x),
        db[ci].lits[found] != lit_of_index(x),
        db[ci].lits[found] != 0,
        y == lit_index_spec(db[ci].lits[found]),
        forall|j: int| 0 <= j < t.len() ==> t[j] != -db[ci].lits[found],
    ensures
        watch_complete(ws.update(y, ws[y].push(w2)).update(x, kept + rest), with_swapped(db, ci, 1, found), t, lv, ls, p),
{
    reveal(watch_complete);
    let a0 = ws.update(x, kept + seq![w] + rest);
    let a1 = ws.update(y, ws[y].push(w2)).update(x, kept + rest);
    let db1 = with_swapped(db, ci, 1, found);
    let lits = db[ci].lits;
    let lits1 = db1[ci].lits;
    let m = lit_of_index(x);
    let nl = lits[found];
    lemma_lit_of_index(nl);
    assert(y != x);
    assert(lits1[0] == lits[0] && lits1[1] == nl && lits1.len() == lits.len());
    assert forall|l: int| lits1.contains(l) <==> lits.contains(l) by {
        if lits1.contains(l) {
            let k = choose|k: int| 0 <= k < lits1.len() && lits1[k] == l;
            if k == 1 { assert(lits[found] == l); } else if k == found { assert(lits[1] == l); } else { assert(lits[k] == l); }
        }
        if lits.contains(l) {
            let k = choose|k: int| 0 <= k < lits.len() && lits[k] == l;
            if k == 1 { assert(lits1[found] == l); } else if k == found { assert(lits1[1] == l); } else { assert(lits1[k] == l); }
        }
    }
    assert forall|z: int, c: int| 2 <= z < a1.len() && 0 <= c < db1.len() && !(#[trigger] db1[c]).deleted
        && db1[c].lits.len() >= 2 implies occ2(db1[c].lits, lit_of_index(z)) <= #[trigger] watch_count(a1[z], c) by {
        assert(db[c].deleted == db1[c].deleted);
        assert(occ2(db[c].lits, lit_of_index(z)) <= watch_count(a0[z], c));
        if z == x {
            lemma_watch_count_concat(kept + seq![w], rest, c);
            lemma_watch_count_concat(kept, rest, c);
            lemma_watch_count_push(kept, w, c);
            assert(kept + seq![w] == kept.push(w));
        } else if z == y {
            lemma_watch_count_push(ws[y], w2, c);
            assert(a0[z] == ws[y]);
        } else {
            assert(a1[z] == a0[z]);
            if c == ci {
                assert(lit_of_index(z) != nl) by {
                    if lit_of_index(z) == nl {
                        lemma_lit_index_of(z, nl);
                    }
                }
            }
        }
    }
    assert forall|c: int| 0 <= c < db1.len() && !(#[trigger] db1[c]).deleted implies
        clause_watch_complete(t, lv, ls, p, db1[c].lits) by {
        assert(db[c].deleted == db1[c].deleted);
        assert(clause_watch_complete(t, lv, ls, p, db[c].lits));
        if c == ci {
            assert forall|j0: int, j1: int| #![trigger t[j0], t[j1]]
                0 <= j0 < p && 0 <= j1 < p && t[j0] == -lits1[0] && t[j1] == -lits1[1]
                implies clause_true_by_position(t, lv, ls, lits1, later_position(j0, j1)) by {
                assert(t[j1] == -nl);
            }
        }
    }
}

/// At the end of the round for cursor `q`, whose literal makes `m` (list `x`) false, with every
/// watch of list `x` on a clause with a true literal: moving the cursor past `q` keeps the
/// watches complete.
pub(crate) proof fn lemma_watch_complete_round(
    ws: Seq<Seq<Watch>>,
    db: Seq<ClauseEntry>,
    t: Seq<int>,
    lv: Seq<int>,
    ls: Seq<int>,
    q: int,
    x: int,
)
    requires
        watch_complete(ws, db, t, lv, ls, q),
        q < t.len(),
        2 <= x < ws.len(),
        t[q] == -lit_of_index(x),
        kept_watches_on_true_clauses(db, t, ws[x], ws[x].len() as int),
        forall|k: int| 0 <= k < t.len() ==> 0 <= #[trigger] lv[k] <= ls.len(),
        forall|d: int, e: int| 0 <= d < e < ls.len() ==> #[trigger] ls[d] < #[trigger] ls[e],
    ensures
        watch_complete(ws, db, t, lv, ls, q + 1),
{
    reveal(kept_watches_on_true_clauses);
    reveal(watch_complete);
    let m = lit_of_index(x);
    assert forall|c: int| 0 <= c < db.len() && !(#[trigger] db[c]).deleted implies
        clause_watch_complete(t, lv, ls, q + 1, db[c].lits) by {
        let lits = db[c].lits;
        assert(clause_watch_complete(t, lv, ls, q, lits));
        if lits.len() >= 2 {
            assert forall|j0: int, j1: int| #![trigger t[j0], t[j1]]
                0 <= j0 < q + 1 && 0 <= j1 < q + 1 && t[j0] == -lits[0] && t[j1] == -lits[1]
                implies clause_true_by_position(t, lv, ls, lits, later_position(j0, j1)) by {
                let j = later_position(j0, j1);
                if j == q {
                    assert(lits[0] == m || lits[1] == m);
                    assert(occ2(lits, m) >= 1);
                    assert(occ2(lits, lit_of_index(x)) <= watch_count(ws[x], c));
                    lemma_watch_count_pos(ws[x], c);
                    let pw = choose|pw: int| 0 <= pw < ws[x].len() && (#[trigger] ws[x][pw]).spec_clause() == c;
                    assert(ws[x][pw].spec_clause() < db.len());
                    let l = choose|l: int| #[trigger] db[ws[x][pw].spec_clause() as int].lits.contains(l) && t.contains(l);
                    let k = choose|k: int| 0 <= k < t.len() && t[k] == l;
                    assert(lits.contains(t[k]));
                    if lv[k] != 0 {
                        if lv[k] - 1 < ls.len() - 1 {
                            assert(ls[lv[k] - 1] < ls[ls.len() - 1]);
                        }
                    }
                }
            }
        }
    }
}

/// Taking list `x` out of the watch lists (leaving an empty one) puts all of it in hand.
pub(crate) proof fn lemma_list_taken(vs0: Seq<Vec<Watch>>, vs1: Seq<Vec<Watch>>, x: int, v: Seq<Watch>)
    requires
        0 <= x < vs0.len(),
        vs1.len() == vs0.len(),
        forall|y: int| 0 <= y < vs0.len() && y != x ==> vs1[y] == vs0[y],
        v == vs0[x]@,
    ensures
        in_hand(watch_lists(vs1), x, v, 0, 0) == watch_lists(vs0),
{
    assert(v.subrange(0, 0) + v.subrange(0, v.len() as int) =~= v);
    assert(in_hand(watch_lists(vs1), x, v, 0, 0) =~= watch_lists(vs0));
}

/// Writing `w2` at the write cursor `j` (below the read cursor `i`) of the list in hand `v0`:
/// the kept watches gain `w2` and the unvisited ones are unchanged. When `w2` is the watch just
/// read, the lists in hand are those before it was read.
pub(crate) proof fn lemma_keep_watch(v0: Seq<Watch>, v1: Seq<Watch>, i: int, j: int, w2: Watch)
    requires
        0 <= j < i <= v0.len(),
        v1 == v0.update(j, w2),
    ensures
        v1.subrange(0, j + 1) + v1.subrange(i, v1.len() as int)
            == (v0.subrange(0, j) + seq![v0[i - 1]] + v0.subrange(i, v0.len() as int)).update(j, w2),
        w2 == v0[i - 1] ==> v1.subrange(0, j + 1) + v1.subrange(i, v1.len() as int)
            == v0.subrange(0, j) + seq![w2] + v0.subrange(i, v0.len() as int),
{
    assert(v1.subrange(0, j + 1) + v1.subrange(i, v1.len() as int)
        =~= (v0.subrange(0, j) + seq![v0[i - 1]] + v0.subrange(i, v0.len() as int)).update(j, w2));
    if w2 == v0[i - 1] {
        assert(v1.subrange(0, j + 1) + v1.subrange(i, v1.len() as int)
            =~= v0.subrange(0, j) + seq![w2] + v0.subrange(i, v0.len() as int));
    }
}

/// Appending a literal keeps every literal already on the trail.
pub(crate) proof fn lemma_contains_push(t: Seq<int>, x: int, l: int)
    requires
        t.contains(l),
    ensures
        t.push(x).contains(l),
{
    let k = choose|k: int| 0 <= k < t.len() && t[k] == l;
    assert(t.push(x)[k] == l);
}

/// The watch `w` in hand comes from the list at index `x`, so it satisfies what the watch
/// lists promise of every watch there.
pub(crate) proof fn lemma_watch_in_list(ws: Seq<Seq<Watch>>, db: Seq<ClauseEntry>, x: int, kept: Seq<Watch>, w: Watch, rest: Seq<Watch>)
    requires
        watches_ok(ws.update(x, kept + seq![w] + rest), db),
        2 <= x < ws.len(),
    ensures
        w.spec_clause() < db.len(),
        !db[w.spec_clause() as int].deleted,
        db[w.spec_clause() as int].lits.contains(w.spec_blocking_lit() as int),
        w.spec_binary() ==> binary_ok(db[w.spec_clause() as int].lits, lit_of_index(x), w.spec_blocking_lit() as int),
{
    let a = ws.update(x, kept + seq![w] + rest);
    let p = kept.len() as int;
    assert(a[x][p] == w);
}

/// A non-binary watch in the list of `m` names a clause with at least two literals, one of the
/// first two being `m`.
pub(crate) proof fn lemma_nb_lits(ws: Seq<Seq<Watch>>, db: Seq<ClauseEntry>, x: int, kept: Seq<Watch>, w: Watch, rest: Seq<Watch>)
    requires
        watches_ok(ws.update(x, kept + seq![w] + rest), db),
        2 <= x < ws.len(),
        !w.spec_binary(),
    ensures
        db[w.spec_clause() as int].lits.len() >= 2,
        db[w.spec_clause() as int].lits[0] == lit_of_index(x) || db[w.spec_clause() as int].lits[1] == lit_of_index(x),
{
    let a = ws.update(x, kept + seq![w] + rest);
    let c = w.spec_clause() as int;
    lemma_watch_in_list(ws, db, x, kept, w, rest);
    assert(a[x][kept.len() as int] == w);
    lemma_nb_count_pos(a[x], kept.len() as int, c);
    assert(nb_count(a[x], c) <= occ2(db[c].lits, lit_of_index(x)));
}

/// Replacing the watch at position `p` of the list at index `x` by one on the same clause with a
/// blocking literal of that clause, both non-binary, keeps the watches fitting the clause DB.
pub(crate) proof fn lemma_watch_refresh(ws: Seq<Seq<Watch>>, db: Seq<ClauseEntry>, x: int, lst: Seq<Watch>, p: int, w2: Watch)
    requires
        watches_ok(ws.update(x, lst), db),
        0 <= x < ws.len(),
        0 <= p < lst.len(),
        !lst[p].spec_binary(),
        !w2.spec_binary(),
        w2.spec_clause() == lst[p].spec_clause(),
        w2.spec_clause() < db.len(),
        db[w2.spec_clause() as int].lits.len() >= 1,
        db[w2.spec_clause() as int].lits[0] == w2.spec_blocking_lit() as int,
    ensures
        watches_ok(ws.update(x, lst.update(p, w2)), db),
{
    let a0 = ws.update(x, lst);
    let a1 = ws.update(x, lst.update(p, w2));
    assert(a0[x][p] == lst[p]);
    assert(db[w2.spec_clause() as int].lits.contains(w2.spec_blocking_lit() as int));
    assert forall|z: int, c: int| 2 <= z < a1.len() && 0 <= c < db.len() implies
        #[trigger] nb_count(a1[z], c) <= occ2(#[trigger] db[c].lits, lit_of_index(z)) by {
        assert(nb_count(a0[z], c) <= occ2(db[c].lits, lit_of_index(z)));
        if z == x {
            lemma_nb_count_update(lst, p, w2, c);
        }
    }
    assert forall|z: int, q: int| 0 <= z < a1.len() && 0 <= q < a1[z].len() implies {
        &&& (#[trigger] a1[z][q]).spec_clause() < db.len()
        &&& !db[a1[z][q].spec_clause() as int].deleted
        &&& db[a1[z][q].spec_clause() as int].lits.contains(a1[z][q].spec_blocking_lit() as int)
    } by {
        if !(z == x && q == p) {
            assert(a1[z][q] == a0[z][q]);
        }
    }
    assert forall|z: int, q: int| 2 <= z < a1.len() && 0 <= q < a1[z].len() && (#[trigger] a1[z][q]).spec_binary() implies
        binary_ok(db[a1[z][q].spec_clause() as int].lits, lit_of_index(z), a1[z][q].spec_blocking_lit() as int) by {
        assert(a1[z][q] == a0[z][q]);
    }
}

impl Internal {
    /// At the start of a round: the trail is shorter than the number of variable slots (so the
    /// cursor can only advance so far), and every trail literal is a literal of the solver's
    /// variables.
    pub(crate) proof fn lemma_round_start(&self)
        requires
            self.cdcl_invariant(),
        ensures
            trail_view(&self.assignment).len() < self.num_vars + 1,
            forall|j: int| 0 <= j < trail_view(&self.assignment).len() ==>
                lit_ok(#[trigger] trail_view(&self.assignment)[j], self.num_vars as int),
    {
        lemma_asg_facts(&self.assignment);
        lemma_trail_short(&self.assignment);
    }

    /// The literal `l` at the cursor is on the trail, and the list of `-l` exists.
    pub(crate) proof fn lemma_literal_taken(&self, l: int)
        requires
            0 <= self.propagated < trail_view(&self.assignment).len(),
            trail_view(&self.assignment)[self.propagated as int] == l,
            lit_ok(l, self.num_vars as int),
        ensures
            trail_view(&self.assignment).contains(l),
            2 <= lit_index_spec(-l) < 2 * (self.num_vars + 1),
            lit_of_index(lit_index_spec(-l)) == -l,
    {
        lemma_lit_index_range(-l, self.num_vars as int);
    }

    /// At the end of a round without conflict, list `x` (of the literal the cursor makes false)
    /// holds only the kept watches `v[0..j]`, each on a true clause, so the cursor can move on.
    pub(crate) proof fn lemma_round_done(&self, x: int, v: Seq<Watch>, j: int)
        requires
            self.cdcl_invariant(),
            watch_complete(
                watch_lists(self.watches@),
                db_view(&self.clauses),
                trail_view(&self.assignment),
                trail_levels(&self.assignment),
                level_start_view(&self.assignment),
                self.propagated as int,
            ),
            self.propagated < trail_view(&self.assignment).len(),
            trail_view(&self.assignment)[self.propagated as int] == -lit_of_index(x),
            2 <= x < self.watches@.len(),
            0 <= j <= v.len(),
            watch_lists(self.watches@)[x] == v.subrange(0, j),
            self.kept_watches_on_true_clauses(v, j),
        ensures
            watch_complete(
                watch_lists(self.watches@),
                db_view(&self.clauses),
                trail_view(&self.assignment),
                trail_levels(&self.assignment),
                level_start_view(&self.assignment),
                self.propagated + 1,
            ),
    {
        reveal(kept_watches_on_true_clauses);
        let a = &self.assignment;
        let ws = watch_lists(self.watches@);
        let db = db_view(&self.clauses);
        let t = trail_view(a);
        lemma_level_starts(t, trail_reasons(a), trail_levels(a), level_start_view(a), db);
        assert forall|k: int| #![trigger ws[x][k]] 0 <= k < ws[x].len() implies {
            &&& ws[x][k].spec_clause() < db.len()
            &&& exists|l: int| #[trigger] db[ws[x][k].spec_clause() as int].lits.contains(l) && t.contains(l)
        } by {
            assert(ws[x][k] == v[k]);
        }
        lemma_watch_complete_round(ws, db, t, trail_levels(a), level_start_view(a), self.propagated as int, x);
    }

    /// Writing `w` (on the clause of the watch just read, `v0[i - 1]`) at the write cursor keeps
    /// the watches in hand complete, and keeps the kept watches on true clauses, `w` too when its
    /// clause has a true literal.
    pub(crate) proof fn lemma_watches_in_hand_keep(&self, x: int, v0: Seq<Watch>, v1: Seq<Watch>, i: int, j: int, w: Watch)
        requires
            self.watches_in_hand_complete(x, v0, i - 1, j),
            self.kept_watches_on_true_clauses(v0, j),
            0 <= x < self.watches@.len(),
            0 <= j < i <= v0.len(),
            v1 == v0.update(j, w),
            w.spec_clause() == v0[i - 1].spec_clause(),
        ensures
            self.watches_in_hand_complete(x, v1, i, j + 1),
            self.kept_watches_on_true_clauses(v1, j),
            self.clause_true(w.spec_clause() as int) && w.spec_clause() < db_view(&self.clauses).len()
                ==> self.kept_watches_on_true_clauses(v1, j + 1),
    {
        let ws = watch_lists(self.watches@);
        let a = &self.assignment;
        let db = db_view(&self.clauses);
        let t = trail_view(a);
        let lst = v0.subrange(0, j) + seq![v0[i - 1]] + v0.subrange(i, v0.len() as int);
        lemma_keep_watch(v0, v1, i, j, w);
        assert(v0.subrange(0, j) + v0.subrange(i - 1, v0.len() as int) =~= lst);
        assert(in_hand(ws, x, v0, i - 1, j) =~= ws.update(x, lst));
        assert(in_hand(ws, x, v1, i, j + 1) =~= ws.update(x, lst.update(j, w)));
        lemma_watch_complete_refresh(ws, x, lst, j, w, db, t, trail_levels(a), level_start_view(a), self.propagated as int);
        lemma_kept_watches_on_true_clauses_step(db, t, v0, j, db, t, v1, j);
        if self.clause_true(w.spec_clause() as int) && w.spec_clause() < db.len() {
            let l = choose|l: int| #[trigger] db[w.spec_clause() as int].lits.contains(l) && t.contains(l);
            assert(v1[j] == w);
            assert(db[v1[j].spec_clause() as int].lits.contains(l) && t.contains(l));
            lemma_kept_watches_on_true_clauses_step(db, t, v0, j, db, t, v1, j + 1);
        }
    }

    /// Assigning a literal (`s1`) keeps the watches in hand complete and the kept watches on true
    /// clauses; a watch kept at `j0` whose clause contains the literal is on a true clause too.
    pub(crate) proof fn lemma_watches_in_hand_assigned(&self, s1: &Internal, x: int, v: Seq<Watch>, i: int, j: int, j0: int, lit: int)
        requires
            self.parts_ok(),
            self.trail_inv_with(level_start_view(&self.assignment)),
            s1.assigned_from(self, lit),
            self.watches_in_hand_complete(x, v, i, j),
            self.kept_watches_on_true_clauses(v, j0),
            j0 <= j <= j0 + 1,
            j == j0 + 1 ==> v[j0].spec_clause() < db_view(&self.clauses).len()
                && db_view(&self.clauses)[v[j0].spec_clause() as int].lits.contains(lit),
        ensures
            s1.watches_in_hand_complete(x, v, i, j),
            s1.kept_watches_on_true_clauses(v, j),
    {
        let a = &self.assignment;
        let db = db_view(&self.clauses);
        let t = trail_view(a);
        let t1 = trail_view(&s1.assignment);
        lemma_asg_facts(a);
        lemma_watch_complete_push(
            in_hand(watch_lists(self.watches@), x, v, i, j), db, t, trail_levels(a), level_start_view(a),
            self.propagated as int, t1, trail_levels(&s1.assignment),
        );
        assert forall|l: int| t.contains(l) implies t1.contains(l) by {
            let k = choose|k: int| 0 <= k < t.len() && t[k] == l;
            assert(t1[k] == l);
        }
        if j == j0 + 1 {
            assert(t1[t.len() as int] == lit);
            assert(db[v[j0].spec_clause() as int].lits.contains(lit) && t1.contains(lit));
        }
        lemma_kept_watches_on_true_clauses_step(db, t, v, j0, db, t1, v, j);
    }

    /// Reordering the literals of clause `ci` (`s1`) keeps the watches in hand complete when it
    /// swaps the first two, and keeps the kept watches on true clauses.
    pub(crate) proof fn lemma_watches_in_hand_swap01(&self, s1: &Internal, x: int, v: Seq<Watch>, i: int, j: int, ci: int)
        requires
            self.watches_in_hand_complete(x, v, i, j),
            self.kept_watches_on_true_clauses(v, j),
            0 <= ci < db_view(&self.clauses).len(),
            db_view(&self.clauses)[ci].lits.len() >= 2,
            db_view(&s1.clauses) == with_swapped(db_view(&self.clauses), ci, 0, 1),
            *s1 == (Internal { clauses: s1.clauses, ..*self }),
        ensures
            s1.watches_in_hand_complete(x, v, i, j),
            s1.kept_watches_on_true_clauses(v, j),
    {
        let a = &self.assignment;
        let db = db_view(&self.clauses);
        lemma_watch_complete_swap01(
            in_hand(watch_lists(self.watches@), x, v, i, j), db, trail_view(a), trail_levels(a),
            level_start_view(a), self.propagated as int, ci,
        );
        lemma_swap_reordered(db, ci, 0, 1);
        assert forall|c: int| 0 <= c < db.len() implies #[trigger] same_lits(db_view(&s1.clauses)[c].lits, db[c].lits) by {}
        lemma_kept_watches_on_true_clauses_step(db, trail_view(a), v, j, db_view(&s1.clauses), trail_view(a), v, j);
    }

    /// Moving the watch just read (`v[i - 1]`, on clause `ci`, in list `x`) to the list `y` of
    /// `lits[found]`, which is not false, after swapping literals 1 and `found` (`s_mv`) and
    /// pushing `w2` (`s1`): the watches in hand stay complete and the kept ones on true clauses.
    pub(crate) proof fn lemma_watches_in_hand_move(
        &self,
        s_mv: &Internal,
        s1: &Internal,
        x: int,
        v: Seq<Watch>,
        i: int,
        j: int,
        ci: int,
        found: int,
        y: int,
        w2: Watch,
    )
        requires
            self.watches_in_hand_complete(x, v, i - 1, j),
            self.kept_watches_on_true_clauses(v, j),
            0 <= j < i <= v.len(),
            2 <= x < self.watches@.len(),
            2 <= y < self.watches@.len(),
            0 <= ci < db_view(&self.clauses).len(),
            2 <= found < db_view(&self.clauses)[ci].lits.len(),
            v[i - 1].spec_clause() == ci,
            w2.spec_clause() == ci,
            db_view(&self.clauses)[ci].lits[1] == lit_of_index(x),
            db_view(&self.clauses)[ci].lits[found] != lit_of_index(x),
            db_view(&self.clauses)[ci].lits[found] != 0,
            y == lit_index_spec(db_view(&self.clauses)[ci].lits[found]),
            !trail_view(&self.assignment).contains(-db_view(&self.clauses)[ci].lits[found]),
            db_view(&s_mv.clauses) == with_swapped(db_view(&self.clauses), ci, 1, found),
            *s_mv == (Internal { clauses: s_mv.clauses, ..*self }),
            s1.watches@.len() == s_mv.watches@.len(),
            s1.watches@[y]@ == s_mv.watches@[y]@.push(w2),
            forall|z: int| 0 <= z < s1.watches@.len() && z != y ==> s1.watches@[z] == s_mv.watches@[z],
            *s1 == (Internal { watches: s1.watches, ..*s_mv }),
        ensures
            s1.watches_in_hand_complete(x, v, i, j),
            s1.kept_watches_on_true_clauses(v, j),
    {
        let a = &self.assignment;
        let db = db_view(&self.clauses);
        let t = trail_view(a);
        let ws = watch_lists(self.watches@);
        let kept = v.subrange(0, j);
        let rest = v.subrange(i, v.len() as int);
        assert(kept + v.subrange(i - 1, v.len() as int) =~= kept + seq![v[i - 1]] + rest);
        assert(in_hand(ws, x, v, i - 1, j) =~= ws.update(x, kept + seq![v[i - 1]] + rest));
        assert forall|q: int| 0 <= q < t.len() implies t[q] != -db[ci].lits[found] by {
            if t[q] == -db[ci].lits[found] {
                assert(t.contains(-db[ci].lits[found]));
            }
        }
        lemma_watch_complete_move(
            ws, x, kept, v[i - 1], rest, y, w2, db, ci, found, t, trail_levels(a), level_start_view(a),
            self.propagated as int,
        );
        assert(watch_lists(s1.watches@) =~= ws.update(y, ws[y].push(w2)));
        assert(in_hand(watch_lists(s1.watches@), x, v, i, j) =~= ws.update(y, ws[y].push(w2)).update(x, kept + rest));
        lemma_swap_reordered(db, ci, 1, found);
        assert forall|c: int| 0 <= c < db.len() implies #[trigger] same_lits(db_view(&s1.clauses)[c].lits, db[c].lits) by {}
        lemma_kept_watches_on_true_clauses_step(db, t, v, j, db_view(&s1.clauses), t, v, j);
    }

    /// The watch at `v[i]`, about to be read, is a watch of list `x`: it names a clause of the DB
    /// whose literals include its blocking literal (so that is in range), and a binary one is on
    /// exactly `lit_of_index(x)` and the blocking literal. The lists in hand split around it.
    pub(crate) proof fn lemma_watch_taken(&self, ws: Seq<Seq<Watch>>, x: int, v: Seq<Watch>, i: int, j: int)
        requires
            self.parts_ok(),
            watches_ok(in_hand(ws, x, v, i, j), db_view(&self.clauses)),
            2 <= x < ws.len(),
            0 <= j <= i < v.len(),
        ensures
            in_hand(ws, x, v, i, j) == ws.update(x, v.subrange(0, j) + seq![v[i]] + v.subrange(i + 1, v.len() as int)),
            v[i].spec_clause() < db_view(&self.clauses).len(),
            !db_view(&self.clauses)[v[i].spec_clause() as int].deleted,
            db_view(&self.clauses)[v[i].spec_clause() as int].lits.contains(v[i].spec_blocking_lit() as int),
            v[i].spec_binary() ==> binary_ok(
                db_view(&self.clauses)[v[i].spec_clause() as int].lits,
                lit_of_index(x),
                v[i].spec_blocking_lit() as int,
            ),
            lit_ok(v[i].spec_blocking_lit() as int, self.num_vars as int),
    {
        let kept = v.subrange(0, j);
        let rest = v.subrange(i + 1, v.len() as int);
        assert(v.subrange(i, v.len() as int) =~= seq![v[i]] + rest);
        assert(kept + v.subrange(i, v.len() as int) =~= kept + seq![v[i]] + rest);
        lemma_watch_in_list(ws, db_view(&self.clauses), x, kept, v[i], rest);
        self.lemma_clause_lit_contains(v[i].spec_clause() as int, v[i].spec_blocking_lit() as int);
    }

    /// A non-binary watch in list `x` names a clause with at least two literals, one of the first
    /// two being `lit_of_index(x)`, and both in range.
    pub(crate) proof fn lemma_nonbinary_watch(&self, ws: Seq<Seq<Watch>>, x: int, kept: Seq<Watch>, w: Watch, rest: Seq<Watch>)
        requires
            self.parts_ok(),
            watches_ok(ws.update(x, kept + seq![w] + rest), db_view(&self.clauses)),
            2 <= x < ws.len(),
            !w.spec_binary(),
        ensures
            ({
                let lits = db_view(&self.clauses)[w.spec_clause() as int].lits;
                &&& w.spec_clause() < db_view(&self.clauses).len()
                &&& !db_view(&self.clauses)[w.spec_clause() as int].deleted
                &&& lits.len() >= 2
                &&& lits[0] == lit_of_index(x) || lits[1] == lit_of_index(x)
                &&& lit_ok(lits[0], self.num_vars as int)
                &&& lit_ok(lits[1], self.num_vars as int)
            }),
    {
        lemma_watch_in_list(ws, db_view(&self.clauses), x, kept, w, rest);
        lemma_nb_lits(ws, db_view(&self.clauses), x, kept, w, rest);
        self.lemma_clause_lit(w.spec_clause() as int, 0);
        self.lemma_clause_lit(w.spec_clause() as int, 1);
    }

    /// The new slot-1 literal `nl` of a clause can be watched: it is in range, its list exists, it
    /// names a different list than `m`'s unless it is `m`, and clause indices fit a watch.
    pub(crate) proof fn lemma_new_watch_lit(&self, nl: int, m: int)
        requires
            db_wf(&self.clauses),
            lit_ok(nl, self.num_vars as int),
            m != 0,
        ensures
            db_view(&self.clauses).len() < 0x8000_0000,
            2 <= lit_index_spec(nl) < 2 * (self.num_vars + 1),
            lit_of_index(lit_index_spec(nl)) == nl,
            lit_index_spec(nl) == lit_index_spec(m) <==> nl == m,
    {
        lemma_db_len_bound(&self.clauses);
        lemma_lit_index_range(nl, self.num_vars as int);
        lemma_lit_index_inj(nl, m);
    }

    /// The blocking literal of a watch is a literal of its clause, so it is in range.
    pub(crate) proof fn lemma_clause_lit_contains(&self, ci: int, b: int)
        requires
            self.parts_ok(),
            0 <= ci < db_view(&self.clauses).len(),
            db_view(&self.clauses)[ci].lits.contains(b),
        ensures
            lit_ok(b, self.num_vars as int),
    {
    }

    /// A binary watch in the list of `m == -l` (`l` true) on clause `ci` with blocking literal `b`:
    /// the clause is `m` and `b`, so if `b` is unassigned the clause implies it, and if `b` is
    /// false the clause is false.
    pub(crate) proof fn lemma_binary_facts(&self, w: Watch, m: int, l: int)
        requires
            self.parts_ok(),
            m == -l,
            trail_view(&self.assignment).contains(l),
            w.spec_clause() < db_view(&self.clauses).len(),
            !db_view(&self.clauses)[w.spec_clause() as int].deleted,
            binary_ok(db_view(&self.clauses)[w.spec_clause() as int].lits, m, w.spec_blocking_lit() as int),
        ensures
            !trail_view(&self.assignment).contains(w.spec_blocking_lit() as int)
                && !trail_view(&self.assignment).contains(-(w.spec_blocking_lit() as int))
                ==> self.implied_by(w.spec_blocking_lit() as int, w.spec_clause() as int),
            trail_view(&self.assignment).contains(-(w.spec_blocking_lit() as int))
                ==> conflict_wf(trail_view(&self.assignment), db_view(&self.clauses), w.spec_clause() as int),
    {
        let lits = db_view(&self.clauses)[w.spec_clause() as int].lits;
        let b = w.spec_blocking_lit() as int;
        let t = trail_view(&self.assignment);
        assert(lits.contains(b)) by {
            if lits[0] == b {
            } else {
                assert(lits[1] == b);
            }
        }
        assert forall|x: int| #[trigger] lits.contains(x) implies x == m || x == b by {
            let k = choose|k: int| 0 <= k < lits.len() && lits[k] == x;
        }
        if !t.contains(b) && !t.contains(-b) {
            assert(b != m) by {
                if b == m {
                    assert(-b == l);
                }
            }
        }
        if t.contains(-b) {
            assert forall|x: int| lits.contains(x) implies exists|j: int| 0 <= j < t.len() && #[trigger] t[j] == -x by {
                if x == m {
                    let j = choose|j: int| 0 <= j < t.len() && t[j] == l;
                    assert(t[j] == -x);
                } else {
                    let j = choose|j: int| 0 <= j < t.len() && t[j] == -b;
                    assert(t[j] == -x);
                }
            }
        }
    }

    /// Swapping the first two literals of clause `ci` keeps the parts, the trail invariant, the
    /// watches (given as `ws`, which uses the list in hand), and is a reordering.
    pub(crate) proof fn lemma_swap01(&self, s1: &Internal, ws: Seq<Seq<Watch>>, ci: int, db0: Seq<ClauseEntry>)
        requires
            db_reordered(db0, db_view(&self.clauses)),
            self.parts_ok(),
            self.trail_inv_with(level_start_view(&self.assignment)),
            watches_ok(ws, db_view(&self.clauses)),
            0 <= ci < db_view(&self.clauses).len(),
            db_view(&self.clauses)[ci].lits.len() >= 2,
            db_wf(&s1.clauses),
            db_view(&s1.clauses) == db_view(&self.clauses).update(ci, ClauseEntry {
                lits: db_view(&self.clauses)[ci].lits
                    .update(0, db_view(&self.clauses)[ci].lits[1])
                    .update(1, db_view(&self.clauses)[ci].lits[0]),
                ..db_view(&self.clauses)[ci]
            }),
            *s1 == (Internal { clauses: s1.clauses, ..*self }),
        ensures
            s1.parts_ok(),
            s1.trail_inv_with(level_start_view(&s1.assignment)),
            watches_ok(ws, db_view(&s1.clauses)),
            db_reordered(db0, db_view(&s1.clauses)),
    {
        let db = db_view(&self.clauses);
        let db1 = db_view(&s1.clauses);
        lemma_swap_reordered(db, ci, 0, 1);
        lemma_reordered_trans(db0, db, db1);
        self.lemma_reordered_parts(s1);
        let l = db[ci].lits;
        let l1 = db1[ci].lits;
        assert forall|x: int| l1.contains(x) <==> l.contains(x) by {
            assert(same_lits(db1[ci].lits, db[ci].lits));
        }
        assert forall|x: int, c: int| 2 <= x < ws.len() && 0 <= c < db1.len() implies
            #[trigger] nb_count(ws[x], c) <= occ2(#[trigger] db1[c].lits, lit_of_index(x)) by {
            assert(nb_count(ws[x], c) <= occ2(db[c].lits, lit_of_index(x)));
        }
        assert forall|x: int, p: int| 0 <= x < ws.len() && 0 <= p < ws[x].len() implies {
            &&& (#[trigger] ws[x][p]).spec_clause() < db1.len()
            &&& db1[ws[x][p].spec_clause() as int].lits.contains(ws[x][p].spec_blocking_lit() as int)
        } by {
            let c = ws[x][p].spec_clause() as int;
            assert(same_lits(db1[c].lits, db[c].lits));
        }
        assert forall|x: int, p: int| 2 <= x < ws.len() && 0 <= p < ws[x].len()
            && (#[trigger] ws[x][p]).spec_binary() implies
            binary_ok(db1[ws[x][p].spec_clause() as int].lits, lit_of_index(x), ws[x][p].spec_blocking_lit() as int) by {
            assert(binary_ok(db[ws[x][p].spec_clause() as int].lits, lit_of_index(x), ws[x][p].spec_blocking_lit() as int));
        }
    }

    /// After the scan found no replacement: the clause's first literal `other` is implied when
    /// unassigned, and the clause is false when `other` is false.
    pub(crate) proof fn lemma_unit_facts(&self, ci: int, other: int, l: int)
        requires
            self.parts_ok(),
            0 <= ci < db_view(&self.clauses).len(),
            !db_view(&self.clauses)[ci].deleted,
            db_view(&self.clauses)[ci].lits.len() >= 2,
            db_view(&self.clauses)[ci].lits[0] == other,
            db_view(&self.clauses)[ci].lits[1] == -l,
            trail_view(&self.assignment).contains(l),
            forall|t: int| 2 <= t < db_view(&self.clauses)[ci].lits.len() ==>
                trail_view(&self.assignment).contains(-(#[trigger] db_view(&self.clauses)[ci].lits[t])),
        ensures
            !trail_view(&self.assignment).contains(other) && !trail_view(&self.assignment).contains(-other)
                ==> self.implied_by(other, ci),
            trail_view(&self.assignment).contains(-other)
                ==> conflict_wf(trail_view(&self.assignment), db_view(&self.clauses), ci),
    {
        let lits = db_view(&self.clauses)[ci].lits;
        let t = trail_view(&self.assignment);
        assert(lits.contains(other)) by {
            assert(lits[0] == other);
        }
        assert forall|x: int| #[trigger] lits.contains(x) && x != other implies t.contains(-x) by {
            let k = choose|k: int| 0 <= k < lits.len() && lits[k] == x;
            if k == 1 {
                assert(-x == l);
            } else {
                assert(k >= 2);
            }
        }
        if t.contains(-other) {
            assert forall|x: int| lits.contains(x) implies exists|j: int| 0 <= j < t.len() && #[trigger] t[j] == -x by {
                if x == other {
                    let j = choose|j: int| 0 <= j < t.len() && t[j] == -other;
                } else {
                    assert(t.contains(-x));
                    let j = choose|j: int| 0 <= j < t.len() && t[j] == -x;
                }
            }
        }
    }

    /// Moving the watch `w` (non-binary, on `ci`) out of the list in hand (index `x`, literal
    /// `m == lits[1]`) to the list of `lits[found]`, after swapping literals 1 and `found`, keeps
    /// the watches fitting the clause DB, and the swap keeps the parts and the trail invariant.
    pub(crate) proof fn lemma_move(
        &self,
        s_mv: &Internal,
        s1: &Internal,
        ws: Seq<Seq<Watch>>,
        x: int,
        kept: Seq<Watch>,
        w: Watch,
        rest: Seq<Watch>,
        ci: int,
        found: int,
        w2: Watch,
        db0: Seq<ClauseEntry>,
    )
        requires
            db_reordered(db0, db_view(&self.clauses)),
            self.parts_ok(),
            self.trail_inv_with(level_start_view(&self.assignment)),
            watches_ok(ws.update(x, kept + seq![w] + rest), db_view(&self.clauses)),
            ws.len() == self.watches@.len(),
            2 <= x < ws.len(),
            nb_on(w, ci),
            0 <= ci < db_view(&self.clauses).len(),
            2 <= found < db_view(&self.clauses)[ci].lits.len(),
            db_view(&self.clauses)[ci].lits[1] == lit_of_index(x),
            db_view(&self.clauses)[ci].lits[found] != lit_of_index(x),
            lit_ok(db_view(&self.clauses)[ci].lits[found], self.num_vars as int),
            db_wf(&s1.clauses),
            db_view(&s1.clauses) == db_view(&self.clauses).update(ci, ClauseEntry {
                lits: db_view(&self.clauses)[ci].lits
                    .update(1, db_view(&self.clauses)[ci].lits[found])
                    .update(found, db_view(&self.clauses)[ci].lits[1]),
                ..db_view(&self.clauses)[ci]
            }),
            *s_mv == (Internal { clauses: s_mv.clauses, ..*self }),
            ({
                let y = lit_index_spec(db_view(&self.clauses)[ci].lits[found]);
                &&& 2 <= y < s_mv.watches@.len()
                &&& s1.watches@.len() == s_mv.watches@.len()
                &&& s1.watches@[y]@ == s_mv.watches@[y]@.push(w2)
                &&& forall|z: int| 0 <= z < s1.watches@.len() && z != y ==> s1.watches@[z] == s_mv.watches@[z]
            }),
            watch_lists(self.watches@) == ws,
            *s1 == (Internal { watches: s1.watches, ..*s_mv }),
            w2.spec_clause() == ci,
            !w2.spec_binary(),
            w2.spec_blocking_lit() as int == db_view(&self.clauses)[ci].lits[0],
        ensures
            s1.parts_ok(),
            s1.trail_inv_with(level_start_view(&s1.assignment)),
            watches_ok(watch_lists(s1.watches@).update(x, kept + rest), db_view(&s1.clauses)),
            db_reordered(db0, db_view(&s1.clauses)),
    {
        let db = db_view(&self.clauses);
        let db1 = db_view(&s1.clauses);
        let y0 = lit_index_spec(db[ci].lits[found]);
        assert(watch_lists(s1.watches@) =~= watch_lists(self.watches@).update(y0, watch_lists(self.watches@)[y0].push(w2)));
        let lits = db[ci].lits;
        let lits1 = db1[ci].lits;
        let m = lit_of_index(x);
        let nl = lits[found];
        let y = lit_index_spec(nl);
        lemma_lit_index_range(nl, self.num_vars as int);
        assert(y != x) by {
            lemma_lit_of_index(nl);
        }
        lemma_swap_reordered(db, ci, 1, found);
        lemma_reordered_trans(db0, db, db1);
        let s_mid = Internal { clauses: s1.clauses, ..*self };
        self.lemma_reordered_parts(&s_mid);
        assert(s1.watches@.len() == watch_lists(s1.watches@).len());
        assert(self.watches@.len() == watch_lists(self.watches@).len());
        assert(s1.parts_ok());
        let a0 = ws.update(x, kept + seq![w] + rest);
        let ws1 = watch_lists(s1.watches@);
        let a1 = ws1.update(x, kept + rest);
        assert(lits1[0] == lits[0] && lits1[1] == nl);
        assert(forall|z: int| lits1.contains(z) <==> lits.contains(z)) by {
            assert(same_lits(db1[ci].lits, db[ci].lits));
        }
        // the lists, before and after
        assert forall|z: int| 0 <= z < ws.len() implies #[trigger] a1[z] == if z == x { kept + rest }
            else if z == y { a0[z].push(w2) } else { a0[z] } by {}
        // the clause has more than two literals, so no binary watch is on it
        assert forall|z: int, p: int| 2 <= z < a0.len() && 0 <= p < a0[z].len() && (#[trigger] a0[z][p]).spec_binary()
            implies a0[z][p].spec_clause() != ci by {
            assert(binary_ok(db[a0[z][p].spec_clause() as int].lits, lit_of_index(z), a0[z][p].spec_blocking_lit() as int));
        }
        // every watch of the new lists is a watch of the old lists, or `w2`
        assert forall|z: int, p: int| 0 <= z < a1.len() && 0 <= p < a1[z].len() implies
            a1[z][p] == w2 || exists|q: int| 0 <= q < a0[z].len() && #[trigger] a0[z][q] == a1[z][p] by {
            if z == x {
                if p < kept.len() {
                    assert(a0[z][p] == a1[z][p]);
                } else {
                    assert(a0[z][p + 1] == a1[z][p]);
                }
            } else if z == y {
                if p < a0[z].len() {
                    assert(a0[z][p] == a1[z][p]);
                }
            } else {
                assert(a0[z][p] == a1[z][p]);
            }
        }
        assert(a0[x][kept.len() as int] == w);
        assert forall|z: int, p: int| 0 <= z < a1.len() && 0 <= p < a1[z].len() implies {
            &&& (#[trigger] a1[z][p]).spec_clause() < db1.len()
            &&& !db1[a1[z][p].spec_clause() as int].deleted
            &&& db1[a1[z][p].spec_clause() as int].lits.contains(a1[z][p].spec_blocking_lit() as int)
        } by {
            if a1[z][p] == w2 {
                assert(lits.contains(lits[0]));
            } else {
                let q = choose|q: int| 0 <= q < a0[z].len() && #[trigger] a0[z][q] == a1[z][p];
                let c = a0[z][q].spec_clause() as int;
                assert(same_lits(db1[c].lits, db[c].lits));
            }
        }
        assert forall|z: int, p: int| 2 <= z < a1.len() && 0 <= p < a1[z].len() && (#[trigger] a1[z][p]).spec_binary() implies
            binary_ok(db1[a1[z][p].spec_clause() as int].lits, lit_of_index(z), a1[z][p].spec_blocking_lit() as int) by {
            let q = choose|q: int| 0 <= q < a0[z].len() && #[trigger] a0[z][q] == a1[z][p];
            assert(a0[z][q].spec_binary());
            assert(a0[z][q].spec_clause() != ci);
            assert(binary_ok(db[a0[z][q].spec_clause() as int].lits, lit_of_index(z), a0[z][q].spec_blocking_lit() as int));
        }
        assert forall|z: int, c: int| 2 <= z < a1.len() && 0 <= c < db1.len() implies
            #[trigger] nb_count(a1[z], c) <= occ2(#[trigger] db1[c].lits, lit_of_index(z)) by {
            assert(nb_count(a0[z], c) <= occ2(db[c].lits, lit_of_index(z)));
            if z == x {
                lemma_nb_count_concat(kept + seq![w], rest, c);
                lemma_nb_count_concat(kept, rest, c);
                lemma_nb_count_push(kept, w, c);
                assert(kept + seq![w] == kept.push(w));
            } else if z == y {
                lemma_nb_count_push(a0[z], w2, c);
                lemma_lit_of_index(nl);
            }
            if z != x && z != y && c == ci {
                lemma_lit_of_index(nl);
                assert(lit_of_index(z) != nl) by {
                    if lit_of_index(z) == nl {
                        lemma_lit_index_of(z, nl);
                    }
                }
            }
            if c == ci && z == x {
                assert(lit_of_index(z) != nl);
            }
        }
    }
}

} // verus!
