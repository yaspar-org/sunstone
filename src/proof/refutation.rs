// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! The root refutation: citing the root trail's reason clauses in trail order, then a clause the
//! trail falsifies, is a proper LRUP step for the empty clause.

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
#[allow(unused_imports)]
use super::consistency::*;
#[allow(unused_imports)]
use super::rup::*;

/// Position `i` of the trail is a propagation: its reason is a live clause that contains the
/// literal, and the clause's other literals are false by earlier trail literals.
pub open spec fn reason_ok(trail: Seq<int>, reasons: Seq<int>, db: Seq<ClauseEntry>, i: int) -> bool {
    &&& 0 <= reasons[i] < db.len()
    &&& !db[reasons[i]].deleted
    &&& db[reasons[i]].lits.contains(trail[i])
    &&& forall|l: int| db[reasons[i]].lits.contains(l) && l != trail[i] ==>
        exists|j: int| 0 <= j < i && #[trigger] trail[j] == -l
}

/// A trail holding only propagations
/// - literals are nonzero and no literal follows its complement;
/// - every position is a propagation (`reasons[i]` is the clause DB index of its reason);
/// - no clause is the reason for two positions.
pub open spec fn root_trail_wf(trail: Seq<int>, reasons: Seq<int>, db: Seq<ClauseEntry>) -> bool {
    &&& trail.len() == reasons.len()
    &&& forall|i: int| 0 <= i < trail.len() ==> #[trigger] trail[i] != 0
    &&& forall|i: int, j: int| 0 <= j < i < trail.len() ==> #[trigger] trail[j] != -(#[trigger] trail[i])
    &&& forall|i: int| 0 <= i < trail.len() ==> #[trigger] reason_ok(trail, reasons, db, i)
    &&& forall|i: int, j: int| 0 <= i < j < trail.len() ==> #[trigger] reasons[i] != (#[trigger] reasons[j])
}

/// Clause DB entry `conflict` is live and has every literal false under the whole trail.
pub open spec fn conflict_wf(trail: Seq<int>, db: Seq<ClauseEntry>, conflict: int) -> bool {
    &&& 0 <= conflict < db.len()
    &&& !db[conflict].deleted
    &&& forall|l: int| db[conflict].lits.contains(l) ==> exists|j: int| 0 <= j < trail.len() && #[trigger] trail[j] == -l
}

/// The clause `f` holds for clause DB entry `ci` has the entry's literals.
proof fn lemma_entry_clause(steps: Seq<ProofStep>, db: Seq<ClauseEntry>, ci: int)
    requires
        consistent(db, steps),
        0 <= ci < db.len(),
    ensures
        1 <= db[ci].id <= proof_clauses(steps).len(),
        same_lits(db[ci].lits, proof_clauses(steps)[db[ci].id - 1]),
{
}

/// Propagating the reason of trail position `k`, from the trail before it, is a unit step.
proof fn lemma_position_unit(
    steps: Seq<ProofStep>,
    db: Seq<ClauseEntry>,
    trail: Seq<int>,
    reasons: Seq<int>,
    k: int,
)
    requires
        consistent(db, steps),
        root_trail_wf(trail, reasons, db),
        0 <= k < trail.len(),
    ensures
        unit_on(trail.take(k), proof_clauses(steps)[db[reasons[k]].id - 1], trail[k]),
{
    let f = proof_clauses(steps);
    assert(reason_ok(trail, reasons, db, k));
    let ci = reasons[k];
    lemma_entry_clause(steps, db, ci);
    let d = f[db[ci].id - 1];
    let a = trail.take(k);
    assert(d.contains(trail[k]));
    assert(trail[k] != 0);
    assert(!a.contains(-trail[k])) by {
        if a.contains(-trail[k]) {
            let j = choose|j: int| 0 <= j < a.len() && a[j] == -trail[k];
            assert(trail[j] != -trail[k]);
        }
    }
    assert forall|j: int| 0 <= j < d.len() && d[j] != trail[k] implies falsified(a, #[trigger] d[j]) by {
        assert(d.contains(d[j]));
        assert(db[ci].lits.contains(d[j]));
        let m = choose|m: int| 0 <= m < k && trail[m] == -d[j];
        assert(trail[m] != 0);
        assert(a[m] == trail[m]);
        assert(a.contains(-d[j]));
    }
}

/// The conflict clause is false under the whole trail.
proof fn lemma_conflict_falsified(
    steps: Seq<ProofStep>,
    db: Seq<ClauseEntry>,
    trail: Seq<int>,
    reasons: Seq<int>,
    conflict: int,
)
    requires
        consistent(db, steps),
        root_trail_wf(trail, reasons, db),
        conflict_wf(trail, db, conflict),
    ensures
        all_falsified(trail, proof_clauses(steps)[db[conflict].id - 1]),
{
    let f = proof_clauses(steps);
    lemma_entry_clause(steps, db, conflict);
    let d = f[db[conflict].id - 1];
    assert forall|j: int| 0 <= j < d.len() implies falsified(trail, #[trigger] d[j]) by {
        assert(d.contains(d[j]));
        assert(db[conflict].lits.contains(d[j]));
        let m = choose|m: int| 0 <= m < trail.len() && trail[m] == -d[j];
        assert(trail[m] != 0);
        assert(trail.contains(-d[j]));
    }
}

/// Unit propagation from the first `i` trail literals, over the remaining citations, reaches the
/// conflict.
proof fn lemma_chain(
    steps: Seq<ProofStep>,
    db: Seq<ClauseEntry>,
    trail: Seq<int>,
    reasons: Seq<int>,
    conflict: int,
    ants: Seq<i64>,
    i: int,
)
    requires
        consistent(db, steps),
        root_trail_wf(trail, reasons, db),
        conflict_wf(trail, db, conflict),
        ants.len() == trail.len() + 1,
        forall|k: int| 0 <= k < trail.len() ==> #[trigger] ants[k] as int == db[reasons[k]].id,
        ants[trail.len() as int] as int == db[conflict].id,
        0 <= i <= trail.len(),
    ensures
        rup_from(proof_clauses(steps), trail.take(i), ants, i),
    decreases trail.len() - i,
{
    let f = proof_clauses(steps);
    if i == trail.len() {
        lemma_entry_clause(steps, db, conflict);
        lemma_conflict_falsified(steps, db, trail, reasons, conflict);
        assert(trail.take(i) =~= trail);
    } else {
        assert(reason_ok(trail, reasons, db, i));
        let ci = reasons[i];
        lemma_entry_clause(steps, db, ci);
        let a = trail.take(i);
        let d = f[db[ci].id - 1];
        lemma_position_unit(steps, db, trail, reasons, i);
        assert(ants[i] as int == db[ci].id);
        if !all_falsified(a, d) {
            let u = choose|u: int| unit_on(a, d, u);
            assert(u == trail[i]) by {
                assert(d.contains(trail[i]));
                if u != trail[i] {
                    let j = choose|j: int| 0 <= j < d.len() && d[j] == trail[i];
                    assert(falsified(a, d[j]));
                }
            }
            assert(a.push(u) =~= trail.take(i + 1));
            lemma_chain(steps, db, trail, reasons, conflict, ants, i + 1);
        }
    }
}

/// The assumptions about the trail can be met: after the unit `{1}`, the clause `{-1}` is falsified.
pub proof fn a_concrete_root_trail_exists()
    ensures
        exists|trail: Seq<int>, reasons: Seq<int>, db: Seq<ClauseEntry>, conflict: int|
            #![trigger root_trail_wf(trail, reasons, db), conflict_wf(trail, db, conflict)]
            root_trail_wf(trail, reasons, db) && conflict_wf(trail, db, conflict)
                && trail.len() == 1,
{
    let trail = seq![1int];
    let reasons = seq![0int];
    let db = seq![
        ClauseEntry { lits: seq![1int], id: 1, deleted: false, learned: false },
        ClauseEntry { lits: seq![-1int], id: 2, deleted: false, learned: false },
    ];
    assert(db[0].lits[0] == 1 && db[1].lits[0] == -1);
    assert(db[0].lits.contains(1int));
    assert(db[1].lits.contains(-1int));
    assert(reason_ok(trail, reasons, db, 0)) by {
        assert forall|l: int| db[0].lits.contains(l) && l != trail[0] implies
            exists|j: int| 0 <= j < 0 && #[trigger] trail[j] == -l by {
            let k = choose|k: int| 0 <= k < db[0].lits.len() && db[0].lits[k] == l;
            assert(k == 0);
        }
    }
    assert(root_trail_wf(trail, reasons, db));
    assert(conflict_wf(trail, db, 1)) by {
        assert forall|l: int| db[1].lits.contains(l) implies
            exists|j: int| 0 <= j < trail.len() && #[trigger] trail[j] == -l by {
            let k = choose|k: int| 0 <= k < db[1].lits.len() && db[1].lits[k] == l;
            assert(k == 0);
            assert(trail[0] == -l);
        }
    }
}

/// Citing the reason clauses of a root trail in trail order, then a clause the trail falsifies, is
/// a proper LRUP step for the empty clause.
pub proof fn lemma_root_refutation(
    steps: Seq<ProofStep>,
    db: Seq<ClauseEntry>,
    trail: Seq<int>,
    reasons: Seq<int>,
    conflict: int,
    ants: Seq<i64>,
)
    requires
        consistent(db, steps),
        root_trail_wf(trail, reasons, db),
        conflict_wf(trail, db, conflict),
        ants.len() == trail.len() + 1,
        forall|k: int| 0 <= k < trail.len() ==> #[trigger] ants[k] as int == db[reasons[k]].id,
        ants[trail.len() as int] as int == db[conflict].id,
    ensures
        proper_lrup_step(proof_clauses(steps), Seq::<int>::empty(), ants),
{
    lemma_chain(steps, db, trail, reasons, conflict, ants, 0);
    assert(trail.take(0) =~= Seq::<int>::empty());
    assert(negation(Seq::<int>::empty()) =~= Seq::<int>::empty());
}

}
