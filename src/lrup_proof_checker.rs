// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Verified UNSAT checker.
//!
//! Checks stored proof AFTER solver has returned UNSAT.
//!
use vstd::prelude::*;

verus! {

#[allow(unused_imports)]
use crate::specs::satisfiability::*;

pub enum LrupStep {
    Original { clause: Vec<i32> },
    Add { clause: Vec<i32>, antecedents: Vec<i64> },
    Delete { id: i64 },
}

pub fn check_lrup(formula: &[Vec<i32>], steps: &[LrupStep]) -> (accepted: bool)
    requires well_formed(view(formula@)),
    ensures accepted ==> !is_satisfiable(view(formula@)),
{
    let ghost input = view(formula@);

    // clause_i is stored at clauses[i-1]
    let mut clauses = copy_input_clauses(formula);
    // need to keep up with clauses that are dropped by the proof (initially all are still there)
    let mut deleted: Vec<bool> = Vec::new();
    let mut i: usize = 0;
    while i < clauses.len()
        invariant 0 <= i <= clauses.len(), deleted.len() == i,
        decreases clauses.len() - i,
    {
        deleted.push(false);
        i += 1;
    }

    // assignments[2x-2] = true => x is assigned to true
    // assignments[2x-1] = true => x is assigned to false
    // this appears to be what cadical is doing and also makes use of the whole assignments vec
    let max_var = max_variable(formula);
    let mut assignments: Vec<bool> = Vec::new();
    let mut k: u32 = 0;
    while k < 2 * max_var
        invariant
            max_var <= i32::MAX as u32,
            0 <= k <= 2 * max_var,
            assignments.len() == k as int,
            forall|j: int| 0 <= j < assignments@.len() ==> !assignments@[j],
        decreases 2 * max_var - k,
    {
        assignments.push(false);
        k += 1;
    }

    let mut current_step: usize = 0;
    while current_step < steps.len()
        invariant
            input == view(formula@),
            clauses.len() == deleted.len(),
            formula_implies_all_clauses(input, clauses@),
            assignments.len() == 2 * max_var as int,
            forall|j: int| 0 <= j < assignments@.len() ==> !assignments@[j],
            current_step <= steps.len(),
        decreases steps.len() - current_step,
    {
        match &steps[current_step] {
            // input clauses come from `formula`
            LrupStep::Original { .. } => {}
            LrupStep::Delete { id } => {
                if let Some(index) = index_of_id(*id, clauses.len()) {
                    deleted.set(index, true);
                }
            }
            LrupStep::Add { clause, antecedents } => {
                if !rup_check(&clauses, &deleted, clause, antecedents, &mut assignments) {
                    return false;
                }

                proof {
                    connecting_lemma(input, clauses@, deleted@, view_clause(clause@));
                }

                if clause.is_empty() {
                    // we've derived the empty clause.
                    // TODO do we care if there are still steps left in the proof after this?
                    assert(view_clause(clause@) =~= Seq::<int>::empty());
                    proof { entails_empty_clause_means_unsat(input); }
                    return true;
                }

                // add the clause.
                clauses.push(copy_clause(clause));
                deleted.push(false);

                // maintain the invariant
                let ghost old_clauses = clauses@;
                proof {
                    assert forall|j: int| 0 <= j < clauses@.len() implies
                        clause_entailed(input, #[trigger] view_clause(clauses@[j]@)) by {
                        if j == old_clauses.len() {
                            assert(view_clause(clauses@[j]@) =~= view_clause(clause@));
                        }
                    }
                }
            }
        }
        current_step += 1;
    }
    false
}

pub open spec fn formula_implies_all_clauses(input: Formula, clauses: Seq<Vec<i32>>) -> bool {
    forall|i: int| 0 <= i < clauses.len() ==>
        clause_entailed(input, #[trigger] view_clause(clauses[i]@))
}

pub open spec fn satisfies_non_deleted_clauses(
    model: Assignment,
    clauses: Seq<Vec<i32>>,
    deleted: Seq<bool>,
) -> bool {
    clauses.len() == deleted.len()
        && forall|i: int| 0 <= i < clauses.len() && !deleted[i] ==>
            clause_satisfied(model, #[trigger] view_clause(clauses[i]@))
}

pub open spec fn non_deleted_implies_clause(
    clauses: Seq<Vec<i32>>,
    deleted: Seq<bool>,
    c: Clause,
) -> bool {
    forall|model: Assignment| #[trigger] satisfies_non_deleted_clauses(model, clauses, deleted) ==>
        clause_satisfied(model, c)
}

// Not the greatest name but what this does is: if every clause in the proof is implied by the
// input formula, and the sequence of clauses in the proof (that haven't been deleted) imply C,
// then the input formula implies C.
proof fn connecting_lemma(
    input: Formula,
    clauses: Seq<Vec<i32>>,
    deleted: Seq<bool>,
    c: Clause,
)
    requires
        clauses.len() == deleted.len(),
        formula_implies_all_clauses(input, clauses),
        non_deleted_implies_clause(clauses, deleted, c),
    ensures clause_entailed(input, c),
{
    assert forall|model: Assignment| formula_satisfied(model, input) implies
        clause_satisfied(model, c) by {
        assert forall|i: int| 0 <= i < clauses.len() && !deleted[i] implies
            clause_satisfied(model, #[trigger] view_clause(clauses[i]@)) by {
            assert(clause_entailed(input, view_clause(clauses[i]@)));
        }
        assert(satisfies_non_deleted_clauses(model, clauses, deleted));
    }
}

proof fn entails_empty_clause_means_unsat(input: Formula)
    requires clause_entailed(input, Seq::<int>::empty()),
    ensures !is_satisfiable(input),
{
    assert forall|model: Assignment| !formula_satisfied(model, input) by {
        assert(!clause_satisfied(model, Seq::<int>::empty()));
    }
}

// which index in the assignments array corresponds to setting this literal true?
pub open spec fn index_of_assignment_lit(lit: int) -> int {
    if lit > 0 { 2 * lit - 2 } else { -2 * lit - 1 }
}

pub open spec fn model_agrees_with_assignment(
    model: Assignment,
    assignments: Seq<bool>,
) -> bool {
    forall|lit: int| lit != 0 && 0 <= index_of_assignment_lit(lit) < assignments.len()
        && #[trigger] assignments[index_of_assignment_lit(lit)] ==> lit_satisfied(model, lit)
}

pub open spec fn counterexample(
    clauses: Seq<Vec<i32>>,
    deleted: Seq<bool>,
    c: Clause,
    model: Assignment,
) -> bool {
    satisfies_non_deleted_clauses(model, clauses, deleted) && !clause_satisfied(model, c)
}

proof fn assigned_false_means_model_falsifies(
    model: Assignment,
    assignments: Seq<bool>,
    lit: int,
)
    requires
        lit != 0,
        0 <= index_of_assignment_lit(-lit) < assignments.len(),
        assignments[index_of_assignment_lit(-lit)],
        model_agrees_with_assignment(model, assignments),
    ensures !lit_satisfied(model, lit),
{
    assert(lit_satisfied(model, -lit));
}

fn rup_check(
    clauses: &[Vec<i32>],
    deleted: &[bool],
    clause: &[i32],
    antecedents: &[i64],
    assignments: &mut Vec<bool>,
) -> (accepted: bool)
    requires
        clauses.len() == deleted.len(),
        forall|j: int| 0 <= j < old(assignments)@.len() ==> !old(assignments)@[j],
    ensures
        final(assignments).len() == old(assignments).len(),
        forall|j: int| 0 <= j < final(assignments)@.len() ==> !final(assignments)@[j],
        accepted ==> non_deleted_implies_clause(clauses@, deleted@, view_clause(clause@)),
{
    let ok = rup_check_inner(clauses, deleted, clause, antecedents, assignments);
    clear_assignments(assignments);
    ok
}

fn rup_check_inner(
    clauses: &[Vec<i32>],
    deleted: &[bool],
    clause: &[i32],
    antecedents: &[i64],
    assignments: &mut Vec<bool>,
) -> (accepted: bool)
    requires
        clauses.len() == deleted.len(),
        forall|j: int| 0 <= j < old(assignments)@.len() ==> !old(assignments)@[j],
    ensures
        final(assignments).len() == old(assignments).len(),
        accepted ==> non_deleted_implies_clause(clauses@, deleted@, view_clause(clause@)),
{
    let ghost c = view_clause(clause@);

    // assign every literal of clause to false.
    let mut i: usize = 0;
    while i < clause.len()
        invariant
            0 <= i <= clause.len(),
            c == view_clause(clause@),
            assignments.len() == old(assignments).len(),
            forall|model: Assignment| #[trigger] counterexample(clauses@, deleted@, c, model) ==>
                model_agrees_with_assignment(model, assignments@),
        decreases clause.len() - i,
    {
        let lit = clause[i];
        if lit == 0 || lit == i32::MIN {
            return false;
        }
        if index_of_assignment_lit_exec(-lit) >= assignments.len() || index_of_assignment_lit_exec(lit) >= assignments.len() {
            return false;
        }
        if assignments[index_of_assignment_lit_exec(lit)] {
            // clause is a tautology? something may have gone wrong
            return false;
        }
        assert(c[i as int] == lit as int);
        assert forall|model: Assignment| #[trigger] counterexample(clauses@, deleted@, c, model) implies
            lit_satisfied(model, -(lit as int)) by {
            if lit_satisfied(model, lit as int) {
                assert(clause_satisfied(model, c));
            }
        }
        assign_true(assignments, -lit, Ghost(clauses@), Ghost(deleted@), Ghost(c));
        i += 1;
    }

    // walk the antecedents in order
    let mut a: usize = 0;
    while a < antecedents.len()
        invariant
            0 <= a <= antecedents.len(),
            clauses.len() == deleted.len(),
            c == view_clause(clause@),
            assignments.len() == old(assignments).len(),
            forall|model: Assignment| #[trigger] counterexample(clauses@, deleted@, c, model) ==>
                model_agrees_with_assignment(model, assignments@),
        decreases antecedents.len() - a,
    {
        let index = match index_of_id(antecedents[a], clauses.len()) {
            Some(index) => index,
            None => return false,
        };
        if deleted[index] {
            return false;
        }
        let reason = &clauses[index];
        let ghost r = view_clause(reason@);

        let mut unit: i32 = 0;
        let mut j: usize = 0;
        while j < reason.len()
            invariant
                index < clauses.len(),
                r == view_clause(reason@),
                assignments.len() == old(assignments).len(),
                unit != i32::MIN,
                unit != 0 ==> index_of_assignment_lit(unit as int) < assignments.len(),
                0 <= j <= reason.len(),
                // Every literal seen so far is either assigned false, or is unit
                forall|m: int| 0 <= m < j ==>
                    (#[trigger] r[m] != 0
                        && index_of_assignment_lit(-r[m]) < assignments.len()
                        && assignments@[index_of_assignment_lit(-r[m])])
                    || (unit != 0 && r[m] == unit as int),
            decreases reason.len() - j,
        {
            let lit = reason[j];
            if lit == 0 || lit == i32::MIN {
                return false;
            }
            if index_of_assignment_lit_exec(-lit) >= assignments.len() || index_of_assignment_lit_exec(lit) >= assignments.len() {
                return false;
            }
            assert(r[j as int] == lit as int);
            if assignments[index_of_assignment_lit_exec(-lit)] {
                // falsified
            } else if unit == 0 {
                unit = lit;
            } else if unit != lit {
                return false; // two non-falsified literals
            }
            j += 1;
        }

        a += 1;
        if unit == 0 {
            // Every literal of reason is assigned false
            if a != antecedents.len() {
                return false;
            }
            assert forall|model: Assignment| !counterexample(clauses@, deleted@, c, model) by {
                if counterexample(clauses@, deleted@, c, model) {
                    assert(clause_satisfied(model, r));
                    let m = choose|m: int| 0 <= m < r.len() && lit_satisfied(model, #[trigger] r[m]);
                    assigned_false_means_model_falsifies(model, assignments@, r[m]);
                }
            }
            assert forall|model: Assignment| #[trigger] satisfies_non_deleted_clauses(model, clauses@, deleted@)
                implies clause_satisfied(model, c) by {
                assert(!counterexample(clauses@, deleted@, c, model));
            }
            return true;
        }

        assert forall|model: Assignment| #[trigger] counterexample(clauses@, deleted@, c, model) implies
            lit_satisfied(model, unit as int) by {
            assert(clause_satisfied(model, r));
            let m = choose|m: int| 0 <= m < r.len() && lit_satisfied(model, #[trigger] r[m]);
            if r[m] != unit as int {
                assigned_false_means_model_falsifies(model, assignments@, r[m]);
            }
        }
        assign_true(assignments, unit, Ghost(clauses@), Ghost(deleted@), Ghost(c));
    }

    false // didn't get to a conflict
}

// which index in the assignments array corresponds to setting this literal true?
// (executable version of index_of_assignment_lit)
fn index_of_assignment_lit_exec(lit: i32) -> (index: usize)
    requires lit != 0, lit != i32::MIN,
    ensures index as int == index_of_assignment_lit(lit as int),
{
    let var: u32 = if lit > 0 { lit as u32 } else { (-lit) as u32 };
    let index: u32 = if lit > 0 { 2 * var - 2 } else { 2 * var - 1 };
    index as usize
}

fn assign_true(
    assignments: &mut Vec<bool>,
    lit: i32,
    Ghost(clauses): Ghost<Seq<Vec<i32>>>,
    Ghost(deleted): Ghost<Seq<bool>>,
    Ghost(c): Ghost<Clause>,
)
    requires
        lit != 0, lit != i32::MIN,
        index_of_assignment_lit(lit as int) < old(assignments).len(),
        forall|model: Assignment| #[trigger] counterexample(clauses, deleted, c, model) ==>
            model_agrees_with_assignment(model, old(assignments)@),
        forall|model: Assignment| #[trigger] counterexample(clauses, deleted, c, model) ==>
            lit_satisfied(model, lit as int),
    ensures
        final(assignments).len() == old(assignments).len(),
        forall|model: Assignment| #[trigger] counterexample(clauses, deleted, c, model) ==>
            model_agrees_with_assignment(model, final(assignments)@),
{
    let ghost before = assignments@;
    let slot = index_of_assignment_lit_exec(lit);
    assignments.set(slot, true);
    assert forall|model: Assignment| #[trigger] counterexample(clauses, deleted, c, model) implies
        model_agrees_with_assignment(model, assignments@) by {
        assert forall|l: int| l != 0 && 0 <= index_of_assignment_lit(l) < assignments@.len()
            && #[trigger] assignments@[index_of_assignment_lit(l)] implies lit_satisfied(model, l) by {
            if index_of_assignment_lit(l) == index_of_assignment_lit(lit as int) {
                assert(l == lit as int);
            } else {
                assert(before[index_of_assignment_lit(l)]);
            }
        }
    }
}

fn clear_assignments(assignments: &mut Vec<bool>)
    ensures
        final(assignments).len() == old(assignments).len(),
        forall|j: int| 0 <= j < final(assignments)@.len() ==> !final(assignments)@[j],
{
    let mut i: usize = 0;
    while i < assignments.len()
        invariant
            0 <= i <= assignments.len(),
            assignments.len() == old(assignments).len(),
            forall|j: int| 0 <= j < i ==> !assignments@[j],
        decreases assignments.len() - i,
    {
        assignments.set(i, false);
        i += 1;
    }
}

fn index_of_id(id: i64, num_clauses: usize) -> (index: Option<usize>)
    ensures index is Some ==> index.unwrap() < num_clauses,
{
    if id <= 0 {
        return None;
    }
    let index = (id - 1) as usize;
    if index >= num_clauses || index as i64 != id - 1 {
        None
    } else {
        Some(index)
    }
}

// map_values commutes with push
fn copy_clause(clause: &[i32]) -> (copy: Vec<i32>)
    ensures view_clause(copy@) =~= view_clause(clause@),
{
    let mut out: Vec<i32> = Vec::new();
    let mut i: usize = 0;
    while i < clause.len()
        invariant
            0 <= i <= clause.len(),
            view_clause(out@) =~= view_clause(clause@).subrange(0, i as int),
        decreases clause.len() - i,
    {
        let ghost before = out@;
        out.push(clause[i]);
        proof { crate::proof::analysis::lemma_view_clause_push(before, clause@[i as int]); }
        assert(view_clause(clause@).subrange(0, i + 1)
            =~= view_clause(clause@).subrange(0, i as int).push(clause@[i as int] as int));
        i += 1;
    }
    assert(view_clause(clause@).subrange(0, clause@.len() as int) =~= view_clause(clause@));
    out
}

fn copy_input_clauses(formula: &[Vec<i32>]) -> (clauses: Vec<Vec<i32>>)
    ensures
        clauses@.len() == formula@.len(),
        formula_implies_all_clauses(view(formula@), clauses@),
{
    let mut out: Vec<Vec<i32>> = Vec::new();
    let mut i: usize = 0;
    while i < formula.len()
        invariant
            0 <= i <= formula@.len(),
            out@.len() == i,
            forall|j: int| 0 <= j < i ==>
                view_clause(#[trigger] out@[j]@) == view(formula@)[j],
        decreases formula@.len() - i,
    {
        out.push(copy_clause(&formula[i]));
        i += 1;
    }
    proof {
        assert forall|i: int| 0 <= i < out@.len() implies
            clause_entailed(view(formula@), #[trigger] view_clause(out@[i]@)) by {
            assert forall|model: Assignment| #[trigger] formula_satisfied(model, view(formula@)) implies
                clause_satisfied(model, view_clause(out@[i]@)) by {
                assert(view_clause(out@[i]@) == view(formula@)[i]);
            }
        }
    }
    out
}

// the largest variable that appears in the formula
fn max_variable(formula: &[Vec<i32>]) -> (n: u32)
    requires well_formed(view(formula@)),
    ensures n <= i32::MAX as u32,
{
    let mut n: u32 = 0;
    let mut i: usize = 0;
    while i < formula.len()
        invariant
            0 <= i <= formula.len(),
            well_formed(view(formula@)),
            n <= i32::MAX as u32,
        decreases formula.len() - i,
    {
        assert(view(formula@)[i as int] == view_clause(formula@[i as int]@));
        assert(forall|j: int| 0 <= j < formula@[i as int]@.len() ==>
            view(formula@)[i as int][j] == #[trigger] formula@[i as int]@[j] as int);
        let mut j: usize = 0;
        while j < formula[i].len()
            invariant
                i < formula.len(),
                0 <= j <= formula@[i as int]@.len(),
                well_formed(view(formula@)),
                n <= i32::MAX as u32,
            decreases formula@[i as int]@.len() - j,
        {
            let lit = formula[i][j];
            assert(view(formula@)[i as int][j as int] == lit as int);
            assert(lit != 0 && lit != i32::MIN);
            let var: u32 = if lit > 0 { lit as u32 } else { (-lit) as u32 };
            if var > n {
                n = var;
            }
            j += 1;
        }
        i += 1;
    }
    n
}

} // verus!
