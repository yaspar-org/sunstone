// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Checking a candidate model against a formula.

use vstd::prelude::*;

verus! {

pub fn model_satisfies_lit(model: &[bool], lit: i32) -> (r: bool)
    requires
        lit != 0,
        lit != i32::MIN,
    ensures
        r == crate::specs::satisfiability::lit_satisfied(crate::specs::satisfiability::assignment_of(model@), lit as int),
{
    let var = if lit > 0 { lit } else { -lit } as usize;
    let value = var < model.len() && model[var];
    if lit > 0 { value } else { !value }
}

pub fn model_satisfies_clause(model: &[bool], clause: &[i32]) -> (r: bool)
    requires
        forall|j: int| 0 <= j < clause.len() ==> #[trigger] clause[j] != 0 && clause[j] != i32::MIN,
    ensures
        r == crate::specs::satisfiability::clause_satisfied(crate::specs::satisfiability::assignment_of(model@), crate::specs::satisfiability::view_clause(clause@)),
{
    let ghost c = crate::specs::satisfiability::view_clause(clause@);
    let mut i = 0;
    while i < clause.len()
        invariant
            0 <= i <= clause.len(),
            forall|j: int| 0 <= j < clause.len() ==> #[trigger] clause[j] != 0 && clause[j] != i32::MIN,
            c == crate::specs::satisfiability::view_clause(clause@),
            forall|j: int| 0 <= j < i ==> !crate::specs::satisfiability::lit_satisfied(crate::specs::satisfiability::assignment_of(model@), #[trigger] c[j]),
        decreases clause.len() - i,
    {
        assert(c[i as int] == clause[i as int] as int);
        let t = model_satisfies_lit(model, clause[i]);
        if t {
            return true;
        }
        assert(!crate::specs::satisfiability::lit_satisfied(crate::specs::satisfiability::assignment_of(model@), c[i as int]));
        i += 1;
    }
    // no satisfied literals in the clause
    false
}

pub fn model_satisfies_formula(model: &[bool], formula: &[Vec<i32>]) -> (r: bool)
    requires
        crate::specs::satisfiability::well_formed(crate::specs::satisfiability::view(formula@)),
    ensures
        r == crate::specs::satisfiability::formula_satisfied(crate::specs::satisfiability::assignment_of(model@), crate::specs::satisfiability::view(formula@)),
{
    let ghost f = crate::specs::satisfiability::view(formula@);
    let mut i = 0;
    while i < formula.len()
        invariant
            0 <= i <= formula.len(),
            crate::specs::satisfiability::well_formed(f),
            f == crate::specs::satisfiability::view(formula@),
            forall|j: int| 0 <= j < i ==> crate::specs::satisfiability::clause_satisfied(crate::specs::satisfiability::assignment_of(model@), #[trigger] f[j]),
        decreases formula.len() - i,
    {
        assert(f[i as int] == crate::specs::satisfiability::view_clause(formula[i as int]@));
        assert(forall|j: int| 0 <= j < formula[i as int].len() ==> f[i as int][j] == #[trigger] formula[i as int][j] as int);
        let t = model_satisfies_clause(model, &formula[i]);
        if !t {
            return false;
        }
        assert(crate::specs::satisfiability::clause_satisfied(crate::specs::satisfiability::assignment_of(model@), f[i as int]));
        i += 1;
    }
    // no unsatisfied clauses in the formula
    true
}

} // verus!
