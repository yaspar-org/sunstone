// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! The solver's derived steps meet `proper_lrup_step` (src/proof/rup.rs) and have only ants that
//! are not deleted, so the preconditions of `Proof::add_derived_lrup` are not vacuous. This mirrors
//! the spec in plain Rust.

use sunstone::internal::{CdclOutcome, run_cdcl_search_with_budget_and_tracer};
use sunstone::{LrupStep, Tracer};

fn falsified(a: &[i64], l: i64) -> bool {
    l != 0 && a.contains(&-l)
}

/// Mirror of `rup_from(f, negation(c), ants, 0)`.
fn proper_lrup_step(f: &[Vec<i64>], c: &[i64], ants: &[i64]) -> bool {
    let mut a: Vec<i64> = c.iter().map(|&l| -l).collect();
    for &id in ants {
        if id < 1 || id as usize > f.len() {
            return false;
        }
        let d = &f[id as usize - 1];
        if d.iter().all(|&l| falsified(&a, l)) {
            return true;
        }
        let open: Vec<i64> = d.iter().copied().filter(|&l| !falsified(&a, l)).collect();
        match open.first() {
            Some(&u) if open.iter().all(|&l| l == u) => a.push(u),
            _ => return false,
        }
    }
    false
}

/// Check every `Add` step against the clauses recorded before it, and that its ants are only clauses
/// that are not deleted. Returns how many were checked.
fn check_proof(steps: &[LrupStep]) -> usize {
    let mut clauses: Vec<Vec<i64>> = Vec::new();
    let mut deleted: Vec<bool> = Vec::new();
    let mut checked = 0;
    for step in steps {
        match step {
            LrupStep::Original { clause } => {
                clauses.push(clause.iter().map(|&l| l as i64).collect());
                deleted.push(false);
            }
            LrupStep::Add {
                clause,
                antecedents,
            } => {
                let c: Vec<i64> = clause.iter().map(|&l| l as i64).collect();
                assert!(
                    proper_lrup_step(&clauses, &c, antecedents),
                    "step {} is not a proper LRUP step: {:?} from {:?}",
                    clauses.len() + 1,
                    clause,
                    antecedents
                );
                for &a in antecedents {
                    assert!(
                        !deleted[(a - 1) as usize],
                        "step {} has deleted clause {} among its ants",
                        clauses.len() + 1,
                        a
                    );
                }
                clauses.push(c);
                deleted.push(false);
                checked += 1;
            }
            LrupStep::Delete { id } => {
                let k = (*id - 1) as usize;
                assert!(!deleted[k], "clause {id} deleted twice");
                deleted[k] = true;
            }
        }
    }
    checked
}

fn php(holes: i32) -> Vec<Vec<i32>> {
    let v = |i: i32, j: i32| i * holes + j + 1;
    let mut f: Vec<Vec<i32>> = (0..=holes)
        .map(|i| (0..holes).map(|j| v(i, j)).collect())
        .collect();
    for j in 0..holes {
        for a in 0..=holes {
            for b in a + 1..=holes {
                f.push(vec![-v(a, j), -v(b, j)]);
            }
        }
    }
    f
}

fn random3(n: i32, m: usize, mut seed: u64) -> Vec<Vec<i32>> {
    let mut next = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    (0..m)
        .map(|_| {
            (0..3)
                .map(|_| {
                    let v = (next() % n as u64) as i32 + 1;
                    if next() % 2 == 0 { v } else { -v }
                })
                .collect()
        })
        .collect()
}

#[test]
fn derived_steps_are_proper_lrup_steps() {
    let mut formulas: Vec<Vec<Vec<i32>>> = (3..=6).map(php).collect();
    for seed in 1..=12 {
        formulas.push(random3(40, 190, seed));
    }
    let (mut unsat, mut steps) = (0, 0);
    for f in &formulas {
        let mut t = Collect::default();
        if let CdclOutcome::Unsat(_) =
            run_cdcl_search_with_budget_and_tracer(f, Some(100_000), &mut t)
        {
            steps += check_proof(&t.steps);
            unsat += 1;
        }
    }
    println!("checked {steps} derived steps over {unsat} UNSAT proofs");
    assert!(
        unsat >= 8,
        "too few UNSAT instances to exercise the check: {unsat}"
    );
    assert!(steps > 0);
}

/// Collects proof steps from the tracer callbacks, so runs that end SAT or Unknown can be checked too.
#[derive(Default)]
struct Collect {
    steps: Vec<LrupStep>,
}

impl Tracer for Collect {
    fn add_original_clause(&mut self, _id: i64, _redundant: bool, clause: &[i32], _restored: bool) {
        self.steps.push(LrupStep::Original {
            clause: clause.to_vec(),
        });
    }
    fn add_derived_clause(
        &mut self,
        _id: i64,
        _r: bool,
        _w: i32,
        clause: &[i32],
        antecedents: &[i64],
    ) {
        self.steps.push(LrupStep::Add {
            clause: clause.to_vec(),
            antecedents: antecedents.to_vec(),
        });
    }
    fn delete_clause(&mut self, id: i64, _redundant: bool, _clause: &[i32]) {
        self.steps.push(LrupStep::Delete { id });
    }
    fn weaken_minus(&mut self, _id: i64, _clause: &[i32]) {}
    fn strengthen(&mut self, _id: i64) {}
    fn finalize_clause(&mut self, _id: i64, _clause: &[i32]) {}
    fn add_assumption(&mut self, _lit: i32) {}
    fn add_constraint(&mut self, _clause: &[i32]) {}
    fn reset_assumptions(&mut self) {}
    fn add_assumption_clause(&mut self, _id: i64, _clause: &[i32], _antecedents: &[i64]) {}
    fn add_equisat_clause(&mut self, _id: i64, _clause: &[i32], _witness: &[i32]) {
        panic!("the solver sends no equisatisfiable clause")
    }
    fn conclude_sat(&mut self, _conclusion_type: i32, _model: &[i32]) {}
    fn conclude_unsat(&mut self, _conclusion_type: i32, _clause_ids: &[i64]) {}
    fn conclude_unknown(&mut self, _trail: &[i32]) {}
}

#[test]
fn derived_steps_are_proper_lrup_steps_heavy() {
    for (n, m, seed) in [(2000, 8600, 1), (3000, 12900, 2)] {
        let f = random3(n, m, seed);
        let mut t = Collect::default();
        run_cdcl_search_with_budget_and_tracer(&f, Some(20_000), &mut t);
        let deletes = t
            .steps
            .iter()
            .filter(|s| matches!(s, LrupStep::Delete { .. }))
            .count();
        let checked = check_proof(&t.steps);
        println!("n={n}: {checked} derived steps, {deletes} deletions");
        assert!(checked > 0 && deletes > 0);
    }
}
