// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! The solver's clause DB stays consistent with the proof.

use vstd::prelude::*;

verus! {

#[allow(unused_imports)]
use crate::specs::satisfiability::*;
#[allow(unused_imports)]
use crate::proof_log::ProofStep;
#[allow(unused_imports)]
use super::equisat::*;
#[allow(unused_imports)]
use crate::specs::proof_semantics::*;

/// What the clause DB holds for one clause.
pub struct ClauseEntry {
    pub lits: Seq<int>,
    /// The proof ID the clause was recorded under.
    pub id: int,
    pub deleted: bool,
    /// Learned by conflict analysis (not an input or external clause).
    pub learned: bool,
}

/// The same literals, in any order.
pub open spec fn same_lits(a: Seq<int>, b: Seq<int>) -> bool {
    forall|l: int| a.contains(l) <==> b.contains(l)
}

/// Whether `step` deletes clause `id`.
pub open spec fn deletes(step: ProofStep, id: int) -> bool {
    match step {
        ProofStep::Delete { id: d } => d as int == id,
        _ => false,
    }
}

/// Whether `step` deletes a clause the proof has recorded, if it deletes anything.
pub open spec fn delete_in_range(step: ProofStep, num_clauses: int) -> bool {
    match step {
        ProofStep::Delete { id: d } => 1 <= d && d <= num_clauses,
        _ => true,
    }
}

/// The proof has a `Delete` step for clause `id`.
pub open spec fn is_deleted(steps: Seq<ProofStep>, id: int) -> bool {
    exists|i: int| 0 <= i < steps.len() && deletes(#[trigger] steps[i], id)
}

/// Every `Delete` names a clause the proof has recorded.
pub open spec fn deletes_valid(steps: Seq<ProofStep>) -> bool {
    forall|i: int| 0 <= i < steps.len() ==> delete_in_range(#[trigger] steps[i], proof_clauses(steps).len() as int)
}

/// Every clause DB entry is a clause the proof recorded, under its ID, with the same literals,
/// and it is deleted in the DB exactly when the proof deleted it.
pub open spec fn consistent(db: Seq<ClauseEntry>, steps: Seq<ProofStep>) -> bool {
    &&& deletes_valid(steps)
    &&& forall|ci: int| 0 <= ci < db.len() ==> {
        &&& 1 <= (#[trigger] db[ci]).id <= proof_clauses(steps).len()
        &&& same_lits(db[ci].lits, proof_clauses(steps)[db[ci].id - 1])
        &&& (db[ci].deleted <==> is_deleted(steps, db[ci].id))
    }
    &&& forall|ci: int, cj: int| 0 <= ci < db.len() && 0 <= cj < db.len() && ci != cj
        ==> (#[trigger] db[ci]).id != (#[trigger] db[cj]).id
    &&& originals_in_db(db, originals(steps))
}

/// Entry `e` holds clause `c`: it has its literals, and is neither learned nor deleted.
pub open spec fn holds_original(e: ClauseEntry, c: Seq<int>) -> bool {
    &&& !e.deleted
    &&& !e.learned
    &&& same_lits(e.lits, c)
}

/// Some entry of the clause DB holds clause `c`.
pub open spec fn held(db: Seq<ClauseEntry>, c: Seq<int>) -> bool {
    exists|ci: int| 0 <= ci < db.len() && #[trigger] holds_original(db[ci], c)
}

/// Every clause of `f` is held by an entry of the clause DB.
pub open spec fn originals_in_db(db: Seq<ClauseEntry>, f: Seq<Seq<int>>) -> bool {
    forall|k: int| 0 <= k < f.len() ==> #[trigger] held(db, f[k])
}

/// Whether `step` records a clause.
pub open spec fn adds_clause(step: ProofStep) -> bool {
    match step {
        ProofStep::Original { .. } => true,
        ProofStep::Add { .. } => true,
        ProofStep::AddEquisat { .. } => true,
        _ => false,
    }
}

/// The clause `step` records.
pub open spec fn clause_of(step: ProofStep) -> Seq<int> {
    match step {
        ProofStep::Original { clause } => clause,
        ProofStep::Add { clause, .. } => clause,
        ProofStep::AddEquisat { clause, .. } => clause,
        _ => Seq::empty(),
    }
}

/// The empty clause DB is consistent with the empty proof.
pub proof fn lemma_empty_consistent()
    ensures
        consistent(Seq::<ClauseEntry>::empty(), Seq::<ProofStep>::empty()),
{
}

/// Recording a step adds a `Delete` for `id` exactly when the step is that `Delete`.
pub proof fn lemma_is_deleted_push(steps: Seq<ProofStep>, step: ProofStep, id: int)
    ensures
        is_deleted(steps.push(step), id) <==> (is_deleted(steps, id) || deletes(step, id)),
{
    if is_deleted(steps, id) {
        let i = choose|i: int| 0 <= i < steps.len() && deletes(#[trigger] steps[i], id);
        assert(steps.push(step)[i] == steps[i]);
    }
    if deletes(step, id) {
        assert(steps.push(step)[steps.len() as int] == step);
    }
    if is_deleted(steps.push(step), id) && !deletes(step, id) {
        let i = choose|i: int| 0 <= i < steps.push(step).len() && deletes(#[trigger] steps.push(step)[i], id);
        assert(steps.push(step)[i] == steps[i]);
    }
}

/// Recording a clause keeps every existing clause DB entry consistent with the proof.
proof fn lemma_entries_kept(db: Seq<ClauseEntry>, steps: Seq<ProofStep>, step: ProofStep)
    requires
        consistent(db, steps),
        adds_clause(step),
    ensures
        deletes_valid(steps.push(step)),
        forall|ci: int| 0 <= ci < db.len() ==> {
            &&& 1 <= (#[trigger] db[ci]).id <= proof_clauses(steps.push(step)).len()
            &&& same_lits(db[ci].lits, proof_clauses(steps.push(step))[db[ci].id - 1])
            &&& (db[ci].deleted <==> is_deleted(steps.push(step), db[ci].id))
        },
        proof_clauses(steps.push(step)) == proof_clauses(steps).push(clause_of(step)),
{
    lemma_push_step(steps, step);
    let steps2 = steps.push(step);
    assert forall|i: int| 0 <= i < steps2.len() implies
        delete_in_range(#[trigger] steps2[i], proof_clauses(steps2).len() as int) by {
        if i < steps.len() {
            assert(steps2[i] == steps[i]);
        }
    }
    assert forall|ci: int| 0 <= ci < db.len() implies {
        &&& 1 <= (#[trigger] db[ci]).id <= proof_clauses(steps2).len()
        &&& same_lits(db[ci].lits, proof_clauses(steps2)[db[ci].id - 1])
        &&& (db[ci].deleted <==> is_deleted(steps2, db[ci].id))
    } by {
        lemma_is_deleted_push(steps, step, db[ci].id);
    }
}

/// The clause just recorded is live: no deletion can name it yet.
pub(crate) proof fn lemma_fresh_live(steps0: Seq<ProofStep>, steps1: Seq<ProofStep>)
    requires
        deletes_valid(steps0),
        steps1 == steps0.push(steps1.last()),
        adds_clause(steps1.last()),
    ensures
        live(steps1, proof_clauses(steps1).len() as int),
        proof_clauses(steps1).len() == proof_clauses(steps0).len() + 1,
{
    lemma_push_step(steps0, steps1.last());
    let id = proof_clauses(steps1).len() as int;
    if is_deleted(steps1, id) {
        let j = choose|j: int| 0 <= j < steps1.len() && deletes(#[trigger] steps1[j], id);
        assert(j < steps0.len());
        assert(steps1[j] == steps0[j]);
        assert(delete_in_range(steps0[j], proof_clauses(steps0).len() as int));
    }
}

/// Recording a derived clause with no clause DB entry (e.g. the empty clause at the end of a
/// refutation) keeps the clause DB consistent.
pub proof fn lemma_proof_only_step(db: Seq<ClauseEntry>, steps: Seq<ProofStep>, step: ProofStep)
    requires
        consistent(db, steps),
        adds_clause(step),
        !(step is Original),
    ensures
        consistent(db, steps.push(step)),
{
    lemma_entries_kept(db, steps, step);
    lemma_push_step(steps, step);
}

/// Recording a conclusion keeps the clause DB consistent: it records no clause and deletes none.
pub proof fn lemma_conclusion_consistent(db: Seq<ClauseEntry>, steps: Seq<ProofStep>, step: ProofStep)
    requires
        consistent(db, steps),
        is_conclusion(step),
    ensures
        consistent(db, steps.push(step)),
{
    lemma_push_step(steps, step);
    let steps2 = steps.push(step);
    assert forall|i: int| 0 <= i < steps2.len() implies
        delete_in_range(#[trigger] steps2[i], proof_clauses(steps2).len() as int) by {
        if i < steps.len() {
            assert(steps2[i] == steps[i]);
        }
    }
    assert forall|ci: int| 0 <= ci < db.len() implies
        (db[ci].deleted <==> is_deleted(steps2, (#[trigger] db[ci]).id)) by {
        lemma_is_deleted_push(steps, step, db[ci].id);
    }
}

/// Recording a clause and adding it to the clause DB under the next ID keeps them consistent.
/// `lits` may be the recorded clause in a different order.
pub proof fn lemma_record_clause(db: Seq<ClauseEntry>, steps: Seq<ProofStep>, step: ProofStep, lits: Seq<int>, learned: bool)
    requires
        consistent(db, steps),
        adds_clause(step),
        same_lits(lits, clause_of(step)),
        learned <==> !(step is Original),
    ensures
        consistent(
            db.push(ClauseEntry { lits, id: proof_clauses(steps).len() as int + 1, deleted: false, learned }),
            steps.push(step),
        ),
{
    lemma_entries_kept(db, steps, step);
    lemma_push_step(steps, step);
    let steps2 = steps.push(step);
    let n = proof_clauses(steps).len() as int;
    let e = ClauseEntry { lits, id: n + 1, deleted: false, learned };
    let db2 = db.push(e);
    let f = originals(steps);
    let f2 = originals(steps2);
    assert forall|k: int| 0 <= k < f2.len() implies #[trigger] held(db2, f2[k]) by {
        if k < f.len() {
            assert(held(db, f[k]));
            let ci = choose|ci: int| 0 <= ci < db.len() && holds_original(#[trigger] db[ci], f[k]);
            assert(db2[ci] == db[ci]);
            assert(holds_original(db2[ci], f2[k]));
        } else {
            assert(holds_original(db2[db.len() as int], f2[k]));
        }
    }
    assert(!is_deleted(steps, n + 1)) by {
        if is_deleted(steps, n + 1) {
            let i = choose|i: int| 0 <= i < steps.len() && deletes(steps[i], n + 1);
            assert(delete_in_range(steps[i], n));
        }
    }
    lemma_is_deleted_push(steps, step, n + 1);
    assert forall|ci: int| 0 <= ci < db2.len() implies {
        &&& 1 <= (#[trigger] db2[ci]).id <= proof_clauses(steps2).len()
        &&& same_lits(db2[ci].lits, proof_clauses(steps2)[db2[ci].id - 1])
        &&& (db2[ci].deleted <==> is_deleted(steps2, db2[ci].id))
    } by {}
    assert forall|ci: int, cj: int| 0 <= ci < db2.len() && 0 <= cj < db2.len() && ci != cj implies
        (#[trigger] db2[ci]).id != (#[trigger] db2[cj]).id by {
    }
}

/// Reordering the literals of a clause in the clause DB keeps it consistent.
pub proof fn lemma_reorder_clause(db: Seq<ClauseEntry>, steps: Seq<ProofStep>, ci: int, lits: Seq<int>)
    requires
        consistent(db, steps),
        0 <= ci < db.len(),
        same_lits(db[ci].lits, lits),
    ensures
        consistent(db.update(ci, ClauseEntry { lits, ..db[ci] }), steps),
{
    let db2 = db.update(ci, ClauseEntry { lits, ..db[ci] });
    lemma_originals_reordered(db, db2, originals(steps));
    assert forall|cj: int| 0 <= cj < db2.len() implies {
        &&& 1 <= (#[trigger] db2[cj]).id <= proof_clauses(steps).len()
        &&& same_lits(db2[cj].lits, proof_clauses(steps)[db2[cj].id - 1])
        &&& (db2[cj].deleted <==> is_deleted(steps, db2[cj].id))
    } by {}
    assert forall|cj: int, ck: int| 0 <= cj < db2.len() && 0 <= ck < db2.len() && cj != ck implies
        (#[trigger] db2[cj]).id != (#[trigger] db2[ck]).id by {
    }
}

/// Deleting a clause in the clause DB, with a `Delete` of its ID in the proof, keeps them
/// consistent.
pub proof fn lemma_delete_clause(db: Seq<ClauseEntry>, steps: Seq<ProofStep>, ci: int, id: i64)
    requires
        consistent(db, steps),
        0 <= ci < db.len(),
        db[ci].id == id as int,
        db[ci].learned,
    ensures
        consistent(
            db.update(ci, ClauseEntry { deleted: true, ..db[ci] }),
            steps.push(ProofStep::Delete { id }),
        ),
{
    let step = ProofStep::Delete { id };
    lemma_push_step(steps, step);
    let steps2 = steps.push(step);
    let db2 = db.update(ci, ClauseEntry { deleted: true, ..db[ci] });
    let n = proof_clauses(steps).len() as int;
    let f = originals(steps);
    assert(originals(steps2) == f);
    assert forall|k: int| 0 <= k < f.len() implies #[trigger] held(db2, f[k]) by {
        assert(held(db, f[k]));
        let cj = choose|cj: int| 0 <= cj < db.len() && holds_original(#[trigger] db[cj], f[k]);
        assert(db2[cj] == db[cj]);
        assert(holds_original(db2[cj], f[k]));
    }
    assert forall|i: int| 0 <= i < steps2.len() implies
        delete_in_range(#[trigger] steps2[i], proof_clauses(steps2).len() as int) by {
        if i < steps.len() {
            assert(steps2[i] == steps[i]);
            assert(delete_in_range(steps[i], n));
        }
    }
    assert forall|cj: int| 0 <= cj < db2.len() implies {
        &&& 1 <= (#[trigger] db2[cj]).id <= proof_clauses(steps2).len()
        &&& same_lits(db2[cj].lits, proof_clauses(steps2)[db2[cj].id - 1])
        &&& (db2[cj].deleted <==> is_deleted(steps2, db2[cj].id))
    } by {
        lemma_is_deleted_push(steps, step, db2[cj].id);
    }
    assert forall|cj: int, ck: int| 0 <= cj < db2.len() && 0 <= ck < db2.len() && cj != ck implies
        (#[trigger] db2[cj]).id != (#[trigger] db2[ck]).id by {
        assert(db2[cj].id == db[cj].id && db2[ck].id == db[ck].id);
    }
}

/// `d1` holds the clauses of `d0`, in the same places, each with its literals in some order.
pub open spec fn db_reordered(d0: Seq<ClauseEntry>, d1: Seq<ClauseEntry>) -> bool {
    &&& d1.len() == d0.len()
    &&& forall|ci: int| 0 <= ci < d0.len() ==> {
        &&& same_lits((#[trigger] d1[ci]).lits, d0[ci].lits)
        &&& d1[ci].id == d0[ci].id
        &&& d1[ci].deleted == d0[ci].deleted
        &&& d1[ci].learned == d0[ci].learned
    }
}

/// Reordering the literals of clauses keeps each held clause held.
pub proof fn lemma_originals_reordered(d0: Seq<ClauseEntry>, d1: Seq<ClauseEntry>, f: Seq<Seq<int>>)
    requires
        originals_in_db(d0, f),
        d1.len() == d0.len(),
        forall|ci: int| 0 <= ci < d0.len() ==> {
            &&& same_lits((#[trigger] d1[ci]).lits, d0[ci].lits)
            &&& d1[ci].deleted == d0[ci].deleted
            &&& d1[ci].learned == d0[ci].learned
        },
    ensures
        originals_in_db(d1, f),
{
    assert forall|k: int| 0 <= k < f.len() implies #[trigger] held(d1, f[k]) by {
        assert(held(d0, f[k]));
        let ci = choose|ci: int| 0 <= ci < d0.len() && holds_original(#[trigger] d0[ci], f[k]);
        assert(same_lits(d1[ci].lits, d0[ci].lits));
        assert(holds_original(d1[ci], f[k]));
    }
}

/// Reordering the literals of clauses keeps the clause DB consistent with the proof.
pub proof fn lemma_reordered_consistent(d0: Seq<ClauseEntry>, d1: Seq<ClauseEntry>, steps: Seq<ProofStep>)
    requires
        consistent(d0, steps),
        db_reordered(d0, d1),
    ensures
        consistent(d1, steps),
{
    lemma_originals_reordered(d0, d1, originals(steps));
    assert forall|ci: int| 0 <= ci < d1.len() implies {
        &&& 1 <= (#[trigger] d1[ci]).id <= proof_clauses(steps).len()
        &&& same_lits(d1[ci].lits, proof_clauses(steps)[d1[ci].id - 1])
        &&& (d1[ci].deleted <==> is_deleted(steps, d1[ci].id))
    } by {
        assert(same_lits(d1[ci].lits, d0[ci].lits));
    }
    assert forall|ci: int, cj: int| 0 <= ci < d1.len() && 0 <= cj < d1.len() && ci != cj implies
        (#[trigger] d1[ci]).id != (#[trigger] d1[cj]).id by {
        assert(d1[ci].id == d0[ci].id && d1[cj].id == d0[cj].id);
    }
}

/// Reorderings compose.
pub proof fn lemma_reordered_trans(a: Seq<ClauseEntry>, b: Seq<ClauseEntry>, c: Seq<ClauseEntry>)
    requires
        db_reordered(a, b),
        db_reordered(b, c),
    ensures
        db_reordered(a, c),
{
    assert forall|ci: int| 0 <= ci < a.len() implies {
        &&& same_lits((#[trigger] c[ci]).lits, a[ci].lits)
        &&& c[ci].id == a[ci].id
        &&& c[ci].deleted == a[ci].deleted
    } by {
        assert(same_lits(b[ci].lits, a[ci].lits));
        assert(same_lits(c[ci].lits, b[ci].lits));
    }
}

/// A clause DB is a reordering of itself.
pub proof fn lemma_reordered_refl(a: Seq<ClauseEntry>)
    ensures
        db_reordered(a, a),
{
}

/// Swapping two literals of clause `ci` reorders the clause DB.
pub proof fn lemma_swap_reordered(db: Seq<ClauseEntry>, ci: int, a: int, b: int)
    requires
        0 <= ci < db.len(),
        0 <= a < db[ci].lits.len(),
        0 <= b < db[ci].lits.len(),
    ensures
        db_reordered(
            db,
            db.update(ci, ClauseEntry {
                lits: db[ci].lits.update(a, db[ci].lits[b]).update(b, db[ci].lits[a]),
                ..db[ci]
            }),
        ),
{
    let l = db[ci].lits;
    let l2 = l.update(a, l[b]).update(b, l[a]);
    assert forall|m: int| l2.contains(m) <==> l.contains(m) by {
        if l2.contains(m) {
            let k = choose|k: int| 0 <= k < l2.len() && l2[k] == m;
            if k == a {
                assert(l[b] == m || l[a] == m);
            } else if k == b {
                assert(l[a] == m);
            } else {
                assert(l[k] == m);
            }
        }
        if l.contains(m) {
            let k = choose|k: int| 0 <= k < l.len() && l[k] == m;
            if k == a {
                assert(l2[b] == m);
            } else if k == b {
                if a == b {
                    assert(l2[b] == m);
                } else {
                    assert(l2[a] == m);
                }
            } else {
                assert(l2[k] == m);
            }
        }
    }
}

/// `same_lits` is transitive.
pub proof fn lemma_same_lits_trans(a: Seq<int>, b: Seq<int>, c: Seq<int>)
    requires
        same_lits(a, b),
        same_lits(b, c),
    ensures
        same_lits(a, c),
{
}

/// Swapping two literals of a clause keeps its set of literals.
pub proof fn lemma_swap_same_lits(s: Seq<i32>, i: int, j: int)
    requires
        0 <= i < s.len(),
        0 <= j < s.len(),
    ensures
        same_lits(view_clause(s), view_clause(s.update(i, s[j]).update(j, s[i]))),
{
    let t = s.update(i, s[j]).update(j, s[i]);
    assert(view_clause(t).len() == view_clause(s).len());
    assert forall|l: int| view_clause(s).contains(l) <==> view_clause(t).contains(l) by {
        if view_clause(s).contains(l) {
            let p = choose|p: int| 0 <= p < view_clause(s).len() && view_clause(s)[p] == l;
            // `s[p]` moves to `j` if `p == i`, to `i` if `p == j`
            if p == i {
                assert(view_clause(t)[j] == l);
            } else if p == j {
                assert(view_clause(t)[i] == l);
            } else {
                assert(view_clause(t)[p] == l);
            }
        }
        if view_clause(t).contains(l) {
            let p = choose|p: int| 0 <= p < view_clause(t).len() && view_clause(t)[p] == l;
            if p == j {
                assert(view_clause(s)[i] == l);
            } else if p == i {
                assert(view_clause(s)[j] == l);
            } else {
                assert(view_clause(s)[p] == l);
            }
        }
    }
}

} // verus!
