// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! What a proof means: the clauses its steps add, which of them are live, and when a step is
//! valid, so that every model of the input clauses extends to the live clauses.

use vstd::prelude::*;

verus! {

#[allow(unused_imports)]
use crate::specs::satisfiability::*;
#[allow(unused_imports)]
use crate::proof_log::ProofStep;
#[allow(unused_imports)]
use crate::proof::consistency::*;
#[allow(unused_imports)]
use crate::tracer::{ASSUMPTIONS, CONFLICT};

/// Absolute value, the variable of a literal.
pub open spec fn abs_lit(x: int) -> int {
    if x < 0 { -x } else { x }
}

/// The variable of a literal.
pub open spec fn abs_i32(l: i32) -> int {
    if l < 0 { -(l as int) } else { l as int }
}

/// The proof's clauses start with the formula's
pub open spec fn starts_with(f: Formula, clauses: Formula) -> bool {
    f.len() <= clauses.len() && clauses.subrange(0, f.len() as int) == f
}

/// `b` satisfies every live clause of `g`.
pub open spec fn active_sat(b: Assignment, g: Formula, dead: ISet<int>) -> bool {
    forall|k: int| 0 <= k < g.len() && !dead.contains(k + 1) ==> clause_satisfied(b, #[trigger] g[k])
}

/// Every ID in `ants` is a live clause of `g`.
pub open spec fn ants_live(g: Formula, dead: ISet<int>, ants: Seq<i64>) -> bool {
    forall|k: int| 0 <= k < ants.len() ==> 1 <= #[trigger] ants[k] <= g.len() && !dead.contains(ants[k] as int)
}

/// No variable of `c` is in `touched`.
pub open spec fn untouched_clause(touched: ISet<int>, c: Clause) -> bool {
    forall|k: int| 0 <= k < c.len() ==> !touched.contains(abs_lit(#[trigger] c[k]))
}

/// Every model `a` of the inputs `f` extends to a model of the live clauses of `g` that agrees with
/// `a` on every variable not in `touched`.
pub open spec fn models_extend(f: Formula, g: Formula, dead: ISet<int>, touched: ISet<int>) -> bool {
    forall|a: Assignment| formula_satisfied(a, f) ==> exists|b: Assignment|
        active_sat(b, g, dead) && forall|x: int| !touched.contains(x) ==> #[trigger] b(x) == a(x)
}

/// The clauses the solver's proof records: clause `id` is entry `id - 1`. A deletion does not
/// remove a clause from this list, instead we have `proof_dead` which says what is "deleted."
pub open spec fn proof_clauses(steps: Seq<ProofStep>) -> Formula
    decreases steps.len(),
{
    if steps.len() == 0 {
        Seq::empty()
    } else {
        let rest = proof_clauses(steps.drop_last());
        match steps.last() {
            ProofStep::Original { clause } => rest.push(clause),
            ProofStep::Add { clause, .. } => rest.push(clause),
            ProofStep::AddEquisat { clause, .. } => rest.push(clause),
            _ => rest,
        }
    }
}

/// The input clauses of the solver's proof
pub open spec fn originals(steps: Seq<ProofStep>) -> Formula
    decreases steps.len(),
{
    if steps.len() == 0 {
        Seq::empty()
    } else {
        let rest = originals(steps.drop_last());
        match steps.last() {
            ProofStep::Original { clause } => rest.push(clause),
            _ => rest,
        }
    }
}

/// The IDs the proof deleted.
pub open spec fn proof_dead(steps: Seq<ProofStep>) -> ISet<int> {
    ISet::new(|id: int| is_deleted(steps, id))
}

/// `step` adds an equisatisfiable clause whose witness has a literal on variable `v`.
pub open spec fn step_touches(step: ProofStep, v: int) -> bool {
    match step {
        ProofStep::AddEquisat { witness, .. } => witness_touches(witness, v),
        _ => false,
    }
}

/// The variables the proof's equisatisfiable steps may have changed.
pub open spec fn proof_touched(steps: Seq<ProofStep>) -> ISet<int> {
    ISet::new(|v: int| exists|i: int| 0 <= i < steps.len() && #[trigger] step_touches(steps[i], v))
}

/// Clause `id` is recorded in `steps` and not deleted.
pub open spec fn live(steps: Seq<ProofStep>, id: int) -> bool {
    &&& 1 <= id <= proof_clauses(steps).len()
    &&& !is_deleted(steps, id)
}

/// Every antecedent is a live clause of `steps`.
pub open spec fn all_live(steps: Seq<ProofStep>, ants: Seq<i64>) -> bool {
    forall|k: int| 0 <= k < ants.len() ==> live(steps, #[trigger] ants[k] as int)
}

/// The proof contains a live empty clause.
pub open spec fn has_live_empty(steps: Seq<ProofStep>) -> bool {
    exists|id: int| #[trigger] live(steps, id) && proof_clauses(steps)[id - 1].len() == 0
}

/// `step` is a well-formed next step of the proof `steps`:
/// - an input clause has no touched variable;
/// - a derived clause is a proper LRUP step against the clauses so far, whose ants are all live;
/// - an equisatisfiable clause is a justified addition to the live clauses (`extension_ok`);
/// - a deletion names a live clause.
pub open spec fn step_valid(steps: Seq<ProofStep>, step: ProofStep) -> bool {
    match step {
        ProofStep::Original { clause } => untouched_clause(proof_touched(steps), clause),
        ProofStep::Add { clause, antecedents } => {
            &&& proper_lrup_step(proof_clauses(steps), clause, antecedents)
            &&& all_live(steps, antecedents)
        },
        ProofStep::AddEquisat { clause, witness } => {
            extension_ok(proof_clauses(steps), proof_dead(steps), clause, witness)
        },
        ProofStep::Delete { id } => live(steps, id as int),
        ProofStep::ConcludeUnsat { conclusion_type, ids } => refutation_ok(steps, conclusion_type, ids),
        ProofStep::ConcludeSat { .. } => true,
        ProofStep::ConcludeUnknown => true,
    }
}

/// `step` ends a solve and adds no clause.
pub open spec fn is_conclusion(step: ProofStep) -> bool {
    step is ConcludeSat || step is ConcludeUnsat || step is ConcludeUnknown
}

/// A refutation is shown by `ids`:
/// - `CONFLICT`: `ids` is one ID, of a live empty clause;
/// - `ASSUMPTIONS`: `ids` is one ID, of a live clause none of whose variables is touched (the
///   negations of the failed assumptions), or no ID when the failed assumptions contain a literal
///   and its negation.
pub open spec fn refutation_ok(steps: Seq<ProofStep>, conclusion_type: i32, ids: Seq<i64>) -> bool {
    ||| {
        &&& conclusion_type == CONFLICT
        &&& ids.len() == 1
        &&& live(steps, ids[0] as int)
        &&& proof_clauses(steps)[ids[0] - 1].len() == 0
    }
    ||| {
        &&& conclusion_type == ASSUMPTIONS
        &&& ids.len() == 0 || {
            &&& ids.len() == 1
            &&& live(steps, ids[0] as int)
            &&& untouched_clause(proof_touched(steps), proof_clauses(steps)[ids[0] - 1])
        }
    }
}

/// Every step was well formed when it was recorded.
pub open spec fn proof_valid(steps: Seq<ProofStep>) -> bool {
    forall|i: int| 0 <= i < steps.len() ==> #[trigger] step_valid(steps.take(i), steps[i])
}

/// What the proof object keeps true after every step:
/// - every step was well formed when it was recorded (`proof_valid`);
/// - until a clause is derived, the proof holds only input clauses;
/// - unless inputs arrived after derivations (`late`), the clauses start with the inputs.
/// From `proof_valid` follows `models_extend` (`lemma_proof_valid_extends`).
pub open spec fn proof_wf(steps: Seq<ProofStep>, derived: bool, late: bool) -> bool {
    &&& proof_valid(steps)
    &&& !derived ==> proof_clauses(steps).len() == originals(steps).len()
    &&& derived ==> proof_clauses(steps).len() > originals(steps).len()
    &&& !late ==> starts_with(originals(steps), proof_clauses(steps))
}

/// `l` is false under the literals `a` assumes true. Literal 0 is never false.
pub open spec fn falsified(a: Seq<int>, l: int) -> bool {
    l != 0 && a.contains(-l)
}

/// Every literal of `d` is false under `a`.
pub open spec fn all_falsified(a: Seq<int>, d: Clause) -> bool {
    forall|j: int| 0 <= j < d.len() ==> falsified(a, #[trigger] d[j])
}

/// `u` is in `d`, not false under `a`, and every other literal of `d` is.
pub open spec fn unit_on(a: Seq<int>, d: Clause, u: int) -> bool {
    &&& d.contains(u)
    &&& !falsified(a, u)
    &&& forall|j: int| 0 <= j < d.len() && d[j] != u ==> falsified(a, #[trigger] d[j])
}

/// Unit propagation over the clauses `ants[k..]` cite (clause with ID `i` is `f[i - 1]`), starting
/// from `a`, reaches a clause with every literal false.
pub open spec fn rup_from(f: Formula, a: Seq<int>, ants: Seq<i64>, k: int) -> bool
    decreases ants.len() - k,
{
    if k < 0 || k >= ants.len() {
        false
    } else {
        let id = ants[k] as int;
        if !(1 <= id <= f.len()) {
            false
        } else {
            let d = f[id - 1];
            if all_falsified(a, d) {
                true
            } else if exists|u: int| unit_on(a, d, u) {
                let u = choose|u: int| unit_on(a, d, u);
                rup_from(f, a.push(u), ants, k + 1)
            } else {
                false
            }
        }
    }
}

/// The literals of `c`, negated.
pub open spec fn negation(c: Clause) -> Seq<int> {
    c.map_values(|l: int| -l)
}

/// `c` with `ants` is a proper LRUP step against `f`: assuming every literal of `c` false, unit
/// propagation over the cited clauses, in order, reaches a conflict.
pub open spec fn proper_lrup_step(f: Formula, c: Clause, ants: Seq<i64>) -> bool {
    rup_from(f, negation(c), ants, 0)
}

/// `m` satisfies every clause named in `ants[k..]`.
pub open spec fn ants_satisfied(f: Formula, ants: Seq<i64>, k: int, m: Assignment) -> bool {
    forall|j: int| k <= j < ants.len() && 1 <= #[trigger] ants[j] <= f.len() ==> clause_satisfied(m, f[ants[j] - 1])
}

/// Every literal of `r` is a literal of `c` other than `l`, or a literal of `d` other than `-l`.
pub open spec fn within_resolvent(c: Clause, d: Clause, l: int, r: Clause) -> bool {
    forall|k: int| 0 <= k < r.len() ==>
        (c.contains(#[trigger] r[k]) && r[k] != l) || (d.contains(r[k]) && r[k] != -l)
}

/// Some clause within the resolvent of `c` and `d` on `l` is a proper LRUP step against `g` that
/// has only live ants.
pub open spec fn resolvent_derivable(g: Formula, dead: ISet<int>, c: Clause, d: Clause, l: int) -> bool {
    exists|r: Clause, ants: Seq<i64>| within_resolvent(c, d, l, r) && proper_lrup_step(g, r, ants) && ants_live(g, dead, ants)
}

/// `c` is a RAT clause on the pivot `l` against the live clauses of `g`: `l` is in `c`, `-l` is
/// not, and for every live clause with `-l` the resolvent with `c` on `l` is derivable.
pub open spec fn rat_step(g: Formula, dead: ISet<int>, c: Clause, l: int) -> bool {
    &&& l != 0
    &&& c.contains(l)
    &&& !c.contains(-l)
    &&& forall|k: int| 0 <= k < g.len() && !dead.contains(k + 1) && (#[trigger] g[k]).contains(-l) ==>
        resolvent_derivable(g, dead, c, g[k], l)
}

/// Some literal of the witness `w` is on variable `v`.
pub open spec fn witness_touches(w: Seq<int>, v: int) -> bool {
    exists|k: int| 0 <= k < w.len() && abs_lit(#[trigger] w[k]) == v
}

/// The variables of the witness `w`.
pub open spec fn witness_vars(w: Seq<int>) -> ISet<int> {
    ISet::new(|v: int| witness_touches(w, v))
}

/// `c` with the witness `w` is a justified equisatisfiable addition to the live clauses of `g`.
/// The only kind so far is a RAT clause, whose witness is its pivot.
pub open spec fn extension_ok(g: Formula, dead: ISet<int>, c: Clause, w: Seq<int>) -> bool {
    w.len() == 1 && rat_step(g, dead, c, w[0])
}

} // verus!
