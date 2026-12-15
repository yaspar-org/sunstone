// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

use vstd::prelude::*;

verus! {

#[allow(unused_imports)]
use crate::proof::equisat::*;
#[allow(unused_imports)]
use crate::specs::proof_semantics::*;
use crate::proof_log::Proof;
#[allow(unused_imports)]
use crate::specs::satisfiability::*;
use crate::tracer::Tracer;

pub enum Outcome {
    /// Satisfiable + model
    Sat(Vec<bool>),
    /// Unsatisfiable
    Unsat,
    /// Unknown
    Unknown,
}

pub fn solve(formula: &[Vec<i32>]) -> (r: Outcome)
    ensures
        !well_formed(view(formula@)) ==> r is Unknown,
        r matches Outcome::Sat(m) ==> formula_satisfied(assignment_of(m@), view(formula@)),
        r is Unsat ==> !is_satisfiable(view(formula@)),
{
    solve_with_tracer(formula, None)
}

pub fn solve_with_tracer(formula: &[Vec<i32>], tracer: Option<&mut dyn Tracer>) -> (r: Outcome)
    requires
        tracer matches Some(t) ==> t.received().len() == 0,
    ensures
        !well_formed(view(formula@)) ==> r is Unknown,
        r matches Outcome::Sat(m) ==> formula_satisfied(assignment_of(m@), view(formula@)),
        r is Unsat ==> !is_satisfiable(view(formula@)),
{
    if !input_is_well_formed(formula) {
        return Outcome::Unknown;
    }
    let outcome = run_cdcl(formula, tracer);
    match outcome {
        CdclResult::Sat(model) => Outcome::Sat(model),
        CdclResult::Unsat(proof) => {
            proof.certify();
            proof { lemma_live_empty_unsat(proof.steps_view()); }
            assert(!is_satisfiable(view(formula@)));
            Outcome::Unsat
        }
        CdclResult::Unknown => Outcome::Unknown,
    }
}

pub(crate) fn input_is_well_formed(formula: &[Vec<i32>]) -> (r: bool)
    ensures
        r == well_formed(view(formula@)),
{
    let ghost f = view(formula@);
    let mut i = 0;
    while i < formula.len()
        invariant
            clause_scan_inv(formula@, f, i as int),
        decreases formula.len() - i,
    {
        let c = &formula[i];
        let mut j = 0;
        while j < c.len()
            invariant
                lit_scan_inv(formula@, f, i as int, c@, j as int),
            decreases c.len() - j,
        {
            if c[j] == 0 || c[j] == i32::MIN {
                proof {
                    assert(f[i as int][j as int] == c@[j as int] as int);
                }
                return false;
            }
            j += 1;
        }
        proof {
            assert forall|a: int, b: int| 0 <= a < i + 1 && 0 <= b < f[a].len() implies
                #[trigger] f[a][b] != 0 && f[a][b] != i32::MIN by {
                if a == i {
                    assert(f[a][b] == c@[b] as int);
                }
            }
        }
        i += 1;
    }
    true
}

/// No literal of the first `i` clauses of `f` is 0 or `i32::MIN`.
spec fn clauses_are_well_formed(f: Formula, i: int) -> bool {
    forall|a: int, b: int| 0 <= a < i && 0 <= b < f[a].len() ==> #[trigger] f[a][b] != 0 && f[a][b] != i32::MIN
}

/// Scanning the clauses of `formula` (viewed as `f`), at `i`: the first `i` are well formed.
#[verifier::inline]
spec fn clause_scan_inv(formula: Seq<Vec<i32>>, f: Formula, i: int) -> bool {
    &&& 0 <= i <= formula.len()
    &&& f == view(formula)
    &&& clauses_are_well_formed(f, i)
}

/// Scanning clause `i` of `formula` (viewed as `f`, the clause as `c`), at `j`: the first `i`
/// clauses and the first `j` literals of clause `i` are well formed.
#[verifier::inline]
spec fn lit_scan_inv(formula: Seq<Vec<i32>>, f: Formula, i: int, c: Seq<i32>, j: int) -> bool {
    &&& 0 <= i < formula.len()
    &&& 0 <= j <= c.len()
    &&& c == formula[i]@
    &&& f == view(formula)
    &&& clauses_are_well_formed(f, i)
    &&& forall|b: int| 0 <= b < j ==> #[trigger] c[b] != 0 && c[b] != i32::MIN
}

enum CdclResult {
    Sat(Vec<bool>),
    Unsat(Proof),
    Unknown,
}

fn run_cdcl(formula: &[Vec<i32>], tracer: Option<&mut dyn Tracer>) -> (r: CdclResult)
    requires
        well_formed(view(formula@)),
        tracer matches Some(t) ==> t.received().len() == 0,
    ensures
        r matches CdclResult::Unsat(proof) ==> {
            &&& originals(proof.steps_view()) == view(formula@)
            &&& has_live_empty(proof.steps_view())
            &&& !proof.late_inputs()
        },
        r matches CdclResult::Sat(m) ==>
            formula_satisfied(assignment_of(m@), view(formula@)),
{
    match crate::internal::run_cdcl_search_recording(formula, None, tracer, true) {
        crate::internal::CdclOutcome::Sat(m) => CdclResult::Sat(m),
        crate::internal::CdclOutcome::Unsat(proof) => CdclResult::Unsat(proof),
        crate::internal::CdclOutcome::Unknown => CdclResult::Unknown,
    }
}

} // verus!
