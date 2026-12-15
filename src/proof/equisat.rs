// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! What the solver's proof guarantees about its input clauses, stated over its live clauses
//! (recorded and not deleted). Every step is checked when it is recorded (`step_valid`), and one
//! lemma per kind of step turns that into the invariant `models_extend`.

use vstd::prelude::*;

verus! {

#[allow(unused_imports)]
use crate::specs::satisfiability::*;
#[allow(unused_imports)]
use crate::proof_log::ProofStep;
#[allow(unused_imports)]
use super::consistency::*;
#[allow(unused_imports)]
use super::extension::*;
#[allow(unused_imports)]
use crate::specs::proof_semantics::*;
#[allow(unused_imports)]
use super::rat::*;
#[allow(unused_imports)]
use super::refutation::*;
#[allow(unused_imports)]
use super::rup::*;
#[allow(unused_imports)]
use crate::tracer::{ASSUMPTIONS, CONFLICT};

/// Adding a clause keeps the proof's clauses starting with the formula's.
pub proof fn lemma_push_starts_with(f: Formula, clauses: Formula, c: Clause)
    requires
        starts_with(f, clauses),
    ensures
        starts_with(f, clauses.push(c)),
{
    assert(clauses.push(c).subrange(0, f.len() as int) =~= clauses.subrange(0, f.len() as int));
}

/// Nothing recorded: every model extends to itself.
pub proof fn lemma_models_extend_empty(dead: ISet<int>, touched: ISet<int>)
    ensures
        models_extend(Seq::<Clause>::empty(), Seq::<Clause>::empty(), dead, touched),
{
    assert forall|a: Assignment| formula_satisfied(a, Seq::<Clause>::empty()) implies exists|b: Assignment|
        active_sat(b, Seq::<Clause>::empty(), dead) && forall|x: int| !touched.contains(x) ==> #[trigger] b(x) == a(x) by {
        assert(active_sat(a, Seq::<Clause>::empty(), dead));
    }
}

/// `b` satisfies the live clauses of `g` and `c`, so it satisfies the live clauses of `g.push(c)`.
proof fn lemma_active_sat_push(b: Assignment, g: Formula, dead: ISet<int>, c: Clause)
    requires
        active_sat(b, g, dead),
        clause_satisfied(b, c),
    ensures
        active_sat(b, g.push(c), dead),
{
    assert forall|k: int| 0 <= k < g.push(c).len() && !dead.contains(k + 1) implies clause_satisfied(b, #[trigger] g.push(c)[k]) by {
        if k < g.len() {
            assert(g.push(c)[k] == g[k]);
        } else {
            assert(g.push(c)[k] == c);
        }
    }
}

/// An input clause none of whose variables is touched: the extended model agrees with the input
/// model on it, so it satisfies it.
pub proof fn lemma_models_extend_input(f: Formula, g: Formula, dead: ISet<int>, touched: ISet<int>, c: Clause)
    requires
        models_extend(f, g, dead, touched),
        untouched_clause(touched, c),
    ensures
        models_extend(f.push(c), g.push(c), dead, touched),
{
    assert forall|a: Assignment| formula_satisfied(a, f.push(c)) implies exists|b: Assignment|
        active_sat(b, g.push(c), dead) && forall|x: int| !touched.contains(x) ==> #[trigger] b(x) == a(x) by {
        assert forall|i: int| 0 <= i < f.len() implies clause_satisfied(a, #[trigger] f[i]) by {
            assert(f.push(c)[i] == f[i]);
        }
        assert(formula_satisfied(a, f));
        assert(f.push(c)[f.len() as int] == c);
        assert(clause_satisfied(a, c));
        let b = choose|b: Assignment| active_sat(b, g, dead) && forall|x: int| !touched.contains(x) ==> #[trigger] b(x) == a(x);
        assert forall|k: int| 0 <= k < c.len() implies a(abs_lit(#[trigger] c[k])) == b(abs_lit(c[k])) by {
            assert(!touched.contains(abs_lit(c[k])));
        }
        lemma_clause_agree(a, b, c);
        lemma_active_sat_push(b, g, dead, c);
    }
}

/// A proper LRUP step whose ants are all live holds in every model of the live clauses.
pub proof fn lemma_models_extend_rup(f: Formula, g: Formula, dead: ISet<int>, touched: ISet<int>, c: Clause, ants: Seq<i64>)
    requires
        models_extend(f, g, dead, touched),
        proper_lrup_step(g, c, ants),
        ants_live(g, dead, ants),
    ensures
        models_extend(f, g.push(c), dead, touched),
{
    assert forall|a: Assignment| formula_satisfied(a, f) implies exists|b: Assignment|
        active_sat(b, g.push(c), dead) && forall|x: int| !touched.contains(x) ==> #[trigger] b(x) == a(x) by {
        let b = choose|b: Assignment| active_sat(b, g, dead) && forall|x: int| !touched.contains(x) ==> #[trigger] b(x) == a(x);
        lemma_rup_live_sound(g, dead, c, ants, b);
        lemma_active_sat_push(b, g, dead, c);
    }
}

/// A model of the live clauses satisfies a proper LRUP step whose ants are all live.
pub proof fn lemma_rup_live_sound(g: Formula, dead: ISet<int>, c: Clause, ants: Seq<i64>, b: Assignment)
    requires
        active_sat(b, g, dead),
        proper_lrup_step(g, c, ants),
        ants_live(g, dead, ants),
    ensures
        clause_satisfied(b, c),
{
    assert forall|j: int| 0 <= j < ants.len() && 1 <= #[trigger] ants[j] <= g.len() implies clause_satisfied(b, g[ants[j] - 1]) by {
        let k = ants[j] - 1;
        assert(!dead.contains(k + 1));
        assert(clause_satisfied(b, g[k]));
    }
    lemma_lrup_step_by_ants(g, c, ants, b);
}

/// An equisatisfiable addition: the extended model changes only on the variables of the witness,
/// which become touched.
pub proof fn lemma_models_extend_equisat(f: Formula, g: Formula, dead: ISet<int>, touched: ISet<int>, c: Clause, w: Seq<int>)
    requires
        models_extend(f, g, dead, touched),
        extension_ok(g, dead, c, w),
    ensures
        models_extend(f, g.push(c), dead, touched.union(witness_vars(w))),
{
    let t2 = touched.union(witness_vars(w));
    assert forall|a: Assignment| formula_satisfied(a, f) implies exists|b: Assignment|
        active_sat(b, g.push(c), dead) && forall|x: int| !t2.contains(x) ==> #[trigger] b(x) == a(x) by {
        let b = choose|b: Assignment| active_sat(b, g, dead) && forall|x: int| !touched.contains(x) ==> #[trigger] b(x) == a(x);
        lemma_extension_extends(g, dead, c, w, b);
        let b2 = choose|b2: Assignment| active_sat(b2, g.push(c), dead)
            && forall|x: int| !witness_touches(w, x) ==> #[trigger] b2(x) == b(x);
        assert forall|x: int| !t2.contains(x) implies b2(x) == a(x) by {
            assert(!witness_vars(w).contains(x));
            assert(!touched.contains(x));
        }
    }
}

/// Deleting a clause leaves fewer clauses to satisfy.
pub proof fn lemma_models_extend_delete(f: Formula, g: Formula, dead: ISet<int>, touched: ISet<int>, id: int)
    requires
        models_extend(f, g, dead, touched),
    ensures
        models_extend(f, g, dead.insert(id), touched),
{
    assert forall|a: Assignment| formula_satisfied(a, f) implies exists|b: Assignment|
        active_sat(b, g, dead.insert(id)) && forall|x: int| !touched.contains(x) ==> #[trigger] b(x) == a(x) by {
        let b = choose|b: Assignment| active_sat(b, g, dead) && forall|x: int| !touched.contains(x) ==> #[trigger] b(x) == a(x);
        assert forall|k: int| 0 <= k < g.len() && !dead.insert(id).contains(k + 1) implies clause_satisfied(b, #[trigger] g[k]) by {
            assert(!dead.contains(k + 1));
        }
        assert(active_sat(b, g, dead.insert(id)));
    }
}

/// A live empty clause: the inputs have no model.
pub proof fn lemma_models_extend_refutes(f: Formula, g: Formula, dead: ISet<int>, touched: ISet<int>, id: int)
    requires
        models_extend(f, g, dead, touched),
        1 <= id <= g.len(),
        !dead.contains(id),
        g[id - 1].len() == 0,
    ensures
        !is_satisfiable(f),
{
    assert forall|a: Assignment| !formula_satisfied(a, f) by {
        if formula_satisfied(a, f) {
            let b = choose|b: Assignment| active_sat(b, g, dead) && forall|x: int| !touched.contains(x) ==> #[trigger] b(x) == a(x);
            let k = id - 1;
            assert(!dead.contains(k + 1));
            assert(clause_satisfied(b, g[k]));
        }
    }
}

/// A live clause none of whose variables is touched holds in every model of the inputs.
pub proof fn lemma_models_extend_clause(f: Formula, g: Formula, dead: ISet<int>, touched: ISet<int>, id: int)
    requires
        models_extend(f, g, dead, touched),
        1 <= id <= g.len(),
        !dead.contains(id),
        untouched_clause(touched, g[id - 1]),
    ensures
        forall|a: Assignment| formula_satisfied(a, f) ==> #[trigger] clause_satisfied(a, g[id - 1]),
{
    assert forall|a: Assignment| formula_satisfied(a, f) implies #[trigger] clause_satisfied(a, g[id - 1]) by {
        let b = choose|b: Assignment| active_sat(b, g, dead) && forall|x: int| !touched.contains(x) ==> #[trigger] b(x) == a(x);
        let k = id - 1;
        let c = g[k];
        assert(!dead.contains(k + 1));
        assert(clause_satisfied(b, c));
        assert forall|m: int| 0 <= m < c.len() implies b(abs_lit(#[trigger] c[m])) == a(abs_lit(c[m])) by {
            assert(!touched.contains(abs_lit(c[m])));
        }
        lemma_clause_agree(b, a, c);
    }
}

/// Recording a well-formed step keeps the proof well formed.
pub proof fn lemma_proof_valid_push(steps: Seq<ProofStep>, step: ProofStep)
    requires
        proof_valid(steps),
        step_valid(steps, step),
    ensures
        proof_valid(steps.push(step)),
{
    assert forall|i: int| 0 <= i < steps.push(step).len() implies
        #[trigger] step_valid(steps.push(step).take(i), steps.push(step)[i]) by {
        if i < steps.len() {
            assert(steps.push(step).take(i) =~= steps.take(i));
            assert(step_valid(steps.take(i), steps[i]));
        } else {
            assert(steps.push(step).take(i) =~= steps);
        }
    }
}

/// The prefixes of a well-formed proof are well formed.
pub proof fn lemma_proof_valid_take(steps: Seq<ProofStep>, i: int)
    requires
        proof_valid(steps),
        0 <= i <= steps.len(),
    ensures
        proof_valid(steps.take(i)),
{
    let p = steps.take(i);
    assert forall|j: int| 0 <= j < p.len() implies #[trigger] step_valid(p.take(j), p[j]) by {
        assert(p.take(j) =~= steps.take(j));
        assert(step_valid(steps.take(j), steps[j]));
    }
}

/// In a well-formed proof, every model of the inputs extends to a model of the live clauses that
/// agrees with it outside the touched variables. Each step is handled by the lemma of its kind.
pub proof fn lemma_proof_valid_extends(steps: Seq<ProofStep>)
    requires
        proof_valid(steps),
    ensures
        models_extend(originals(steps), proof_clauses(steps), proof_dead(steps), proof_touched(steps)),
    decreases steps.len(),
{
    if steps.len() == 0 {
        lemma_empty_proof();
        lemma_models_extend_empty(proof_dead(steps), proof_touched(steps));
    } else {
        let p = steps.drop_last();
        let step = steps.last();
        assert(steps.take(steps.len() - 1) =~= p);
        assert(steps == p.push(step));
        lemma_proof_valid_take(steps, steps.len() - 1);
        lemma_proof_valid_extends(p);
        assert(step_valid(p, step));
        lemma_push_step(p, step);
        lemma_push_sets(p, step);
        let f = originals(p);
        let g = proof_clauses(p);
        let d = proof_dead(p);
        let t = proof_touched(p);
        match step {
            ProofStep::Original { clause } => {
                lemma_models_extend_input(f, g, d, t, clause);
            },
            ProofStep::Add { clause, antecedents } => {
                lemma_all_live_ants(p, antecedents);
                lemma_models_extend_rup(f, g, d, t, clause, antecedents);
            },
            ProofStep::AddEquisat { clause, witness } => {
                lemma_models_extend_equisat(f, g, d, t, clause, witness);
            },
            ProofStep::Delete { id } => {
                lemma_models_extend_delete(f, g, d, t, id as int);
            },
            _ => {},
        }
    }
}

/// Ants that are live clauses of the proof are live clauses of its clause list.
pub proof fn lemma_all_live_ants(steps: Seq<ProofStep>, ants: Seq<i64>)
    requires
        all_live(steps, ants),
    ensures
        ants_live(proof_clauses(steps), proof_dead(steps), ants),
{
    assert forall|k: int| 0 <= k < ants.len() implies 1 <= #[trigger] ants[k] <= proof_clauses(steps).len()
        && !proof_dead(steps).contains(ants[k] as int) by {
        assert(live(steps, ants[k] as int));
    }
}

/// A proof with a live empty clause refutes its inputs.
pub proof fn lemma_live_empty_unsat(steps: Seq<ProofStep>)
    requires
        models_extend(originals(steps), proof_clauses(steps), proof_dead(steps), proof_touched(steps)),
        has_live_empty(steps),
    ensures
        !is_satisfiable(originals(steps)),
{
    let id = choose|id: int| #[trigger] live(steps, id) && proof_clauses(steps)[id - 1].len() == 0;
    lemma_models_extend_refutes(originals(steps), proof_clauses(steps), proof_dead(steps), proof_touched(steps), id);
}

/// The empty proof records nothing.
pub proof fn lemma_empty_proof()
    ensures
        proof_clauses(Seq::<ProofStep>::empty()) == Seq::<Clause>::empty(),
        originals(Seq::<ProofStep>::empty()) == Seq::<Clause>::empty(),
        proof_dead(Seq::<ProofStep>::empty()) == ISet::<int>::empty(),
        proof_touched(Seq::<ProofStep>::empty()) == ISet::<int>::empty(),
{
    assert(proof_dead(Seq::<ProofStep>::empty()) =~= ISet::<int>::empty());
    assert(proof_touched(Seq::<ProofStep>::empty()) =~= ISet::<int>::empty());
}

/// Recording a step changes the clauses and inputs as the step says.
pub proof fn lemma_push_step(steps: Seq<ProofStep>, step: ProofStep)
    ensures
        proof_clauses(steps.push(step)) == match step {
            ProofStep::Original { clause } => proof_clauses(steps).push(clause),
            ProofStep::Add { clause, .. } => proof_clauses(steps).push(clause),
            ProofStep::AddEquisat { clause, .. } => proof_clauses(steps).push(clause),
            _ => proof_clauses(steps),
        },
        originals(steps.push(step)) == match step {
            ProofStep::Original { clause } => originals(steps).push(clause),
            _ => originals(steps),
        },
{
    assert(steps.push(step).drop_last() =~= steps);
}

/// Recording a step adds a deleted ID only for a deletion, and touches variables only for an
/// equisatisfiable step.
pub proof fn lemma_push_sets(steps: Seq<ProofStep>, step: ProofStep)
    ensures
        proof_dead(steps.push(step)) == match step {
            ProofStep::Delete { id } => proof_dead(steps).insert(id as int),
            _ => proof_dead(steps),
        },
        proof_touched(steps.push(step)) == match step {
            ProofStep::AddEquisat { witness, .. } => proof_touched(steps).union(witness_vars(witness)),
            _ => proof_touched(steps),
        },
{
    let s2 = steps.push(step);
    match step {
        ProofStep::Delete { id } => {
            assert forall|x: int| #[trigger] proof_dead(s2).contains(x) == proof_dead(steps).insert(id as int).contains(x) by {
                lemma_is_deleted_push(steps, step, x);
                assert(deletes(step, x) == (x == id as int));
            }
            assert(proof_dead(s2) =~= proof_dead(steps).insert(id as int));
        },
        _ => {
            assert forall|x: int| proof_dead(s2).contains(x) == proof_dead(steps).contains(x) by {
                lemma_is_deleted_push(steps, step, x);
                assert(!deletes(step, x));
            }
            assert(proof_dead(s2) =~= proof_dead(steps));
        },
    }
    match step {
        ProofStep::AddEquisat { witness, .. } => {
            let w = witness_vars(witness);
            assert forall|v: int| #[trigger] proof_touched(s2).contains(v) == proof_touched(steps).union(w).contains(v) by {
                lemma_touched_push(steps, step, v);
                assert(step_touches(step, v) == w.contains(v));
            }
            assert(proof_touched(s2) =~= proof_touched(steps).union(w));
        },
        _ => {
            assert forall|v: int| proof_touched(s2).contains(v) == proof_touched(steps).contains(v) by {
                lemma_touched_push(steps, step, v);
                assert(!step_touches(step, v));
            }
            assert(proof_touched(s2) =~= proof_touched(steps));
        },
    }
}

/// Recording a step touches variable `v` exactly when it was touched or the step touches it.
proof fn lemma_touched_push(steps: Seq<ProofStep>, step: ProofStep, v: int)
    ensures
        proof_touched(steps.push(step)).contains(v) <==> (proof_touched(steps).contains(v) || step_touches(step, v)),
{
    let s2 = steps.push(step);
    if proof_touched(s2).contains(v) {
        let i = choose|i: int| 0 <= i < s2.len() && #[trigger] step_touches(s2[i], v);
        if i < steps.len() {
            assert(s2[i] == steps[i]);
        }
    }
    if proof_touched(steps).contains(v) {
        let i = choose|i: int| 0 <= i < steps.len() && #[trigger] step_touches(steps[i], v);
        assert(s2[i] == steps[i]);
    }
    if step_touches(step, v) {
        assert(s2[steps.len() as int] == step);
    }
}

} // verus!
