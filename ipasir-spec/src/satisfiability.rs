// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Basic definitions related to satisfiability

use vstd::prelude::*;

verus! {

pub type Clause = Seq<int>;
pub type Formula = Seq<Clause>;
pub type Assignment = spec_fn(int) -> bool;

pub open spec fn lit_satisfied(a: Assignment, lit: int) -> bool {
    if lit > 0 { a(lit) } else { !a(-lit) }
}

pub open spec fn clause_satisfied(a: Assignment, c: Clause) -> bool {
    exists|i: int| 0 <= i < c.len() && lit_satisfied(a, #[trigger] c[i])
}

pub open spec fn formula_satisfied(a: Assignment, f: Formula) -> bool {
    forall|i: int| 0 <= i < f.len() ==> clause_satisfied(a, #[trigger] f[i])
}

pub open spec fn is_satisfiable(f: Formula) -> bool {
    exists|a: Assignment| formula_satisfied(a, f)
}

pub open spec fn well_formed(f: Formula) -> bool {
    forall|i: int, j: int| 0 <= i < f.len() && 0 <= j < f[i].len() ==> #[trigger] f[i][j] != 0 && f[i][j] != i32::MIN
}

pub open spec fn is_lit(l: i32) -> bool {
    l != 0 && l != i32::MIN
}

pub open spec fn is_var(v: i32) -> bool {
    v > 0
}

pub open spec fn var_of(lit: int) -> int {
    if lit < 0 { -lit } else { lit }
}

pub open spec fn clause_vars(c: Clause) -> ISet<int> {
    ISet::new(|v: int| exists|k: int| 0 <= k < c.len() && var_of(c[k]) == v)
}

pub open spec fn formula_vars(f: Formula) -> ISet<int> {
    ISet::new(|v: int| exists|i: int, k: int| 0 <= i < f.len() && 0 <= k < f[i].len() && var_of(f[i][k]) == v)
}

/// Spec view of an executable clause.
pub open spec fn view_clause(c: Seq<i32>) -> Clause {
    c.map_values(|l: i32| l as int)
}

/// Spec view of a formula.
pub open spec fn view(f: Seq<Vec<i32>>) -> Formula {
    f.map_values(|c: Vec<i32>| view_clause(c@))
}

/// Spec view of a model
pub open spec fn assignment_of(m: Seq<bool>) -> Assignment {
    |v: int| 0 <= v < m.len() && m[v]
}

/// True iff a clause `c` is true in every model satisfying a formula `f`
pub open spec fn clause_entailed(f: Formula, c: Clause) -> bool {
    forall|a: Assignment| formula_satisfied(a, f) ==> clause_satisfied(a, c)
}

/// True iff a partial assignment `partial` agrees with a total assignment `total`
pub open spec fn extends(total: Assignment, partial: IMap<int, bool>) -> bool {
    forall|v: int| #[trigger] partial.contains_key(v) ==> total(v) == partial[v]
}

/// True iff every extension of the partial assignment `m` satisfies `f`.
pub open spec fn implicant(partial: IMap<int, bool>, f: Formula) -> bool {
    forall|a: Assignment| #[trigger] extends(a, partial) ==> formula_satisfied(a, f)
}

/// True iff there is no model of `f` that satisfies every literal in `assuming`.
pub open spec fn unsat_assuming(f: Formula, assuming: ISet<int>) -> bool {
    forall|a: Assignment| #[trigger] formula_satisfied(a, f) ==>
        exists|l: int| #[trigger] assuming.contains(l) && !lit_satisfied(a, l)
}


/// Returns the value of `lit` according to `partial` (or 0 if `partial` doesn't assign `lit`)
pub open spec fn model_val(partial: IMap<int, bool>, lit: int) -> int {
    let v = var_of(lit);
    if !partial.contains_key(v) {
        0
    } else if partial[v] == (lit > 0) {
        lit
    } else {
        -lit
    }
}

} // verus!
