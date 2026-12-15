// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

use std::collections::HashMap;

use sunstone::internal::{
    CdclOutcome, run_cdcl_search_with_budget_and_tracer, run_cdcl_search_with_tracer,
};
use sunstone::tracer::{ASSUMPTIONS, CONFLICT};
use sunstone::{
    CallbackResponse, CheckFoundModelOutcome, ExternalClause, ExternalPropagator, PlainSolver,
    SolveResult, Solver, Tracer,
};

#[derive(Default)]
struct CheckingTracer {
    clauses: HashMap<i64, Vec<i32>>,
    originals: usize,
    derived: usize,
    concluded_sat: bool,
    concluded_unsat: bool,
    concluded_unknown: bool,
    /// The clause IDs of each `conclude_unsat(ASSUMPTIONS, ..)`.
    failed_cores: Vec<Vec<i64>>,
}

impl CheckingTracer {
    fn literal_value(values: &[i8], lit: i32) -> i8 {
        let value = values[lit.unsigned_abs() as usize];
        if lit > 0 { value } else { -value }
    }

    /// Assign `lit` true. Returns false if the assignment conflicts.
    fn assign(values: &mut [i8], lit: i32) -> bool {
        let slot = &mut values[lit.unsigned_abs() as usize];
        let value = if lit > 0 { 1 } else { -1 };
        if *slot == 0 {
            *slot = value;
            true
        } else {
            *slot == value
        }
    }

    fn check_rup(&self, clause: &[i32], antecedents: &[i64]) -> bool {
        let max_var = clause
            .iter()
            .copied()
            .chain(
                antecedents
                    .iter()
                    .flat_map(|id| self.clauses[id].iter().copied()),
            )
            .map(i32::unsigned_abs)
            .max()
            .unwrap_or(0) as usize;
        let mut values = vec![0i8; max_var + 1];

        // Assume the candidate clause is false.
        for &lit in clause {
            if !Self::assign(&mut values, -lit) {
                return true;
            }
        }

        for id in antecedents {
            let Some(antecedent) = self.clauses.get(id) else {
                return false;
            };
            let mut unit = None;
            let mut satisfied = false;
            for &lit in antecedent {
                match Self::literal_value(&values, lit) {
                    1 => {
                        satisfied = true;
                        break;
                    }
                    -1 => {}
                    0 if unit.is_none() || unit == Some(lit) => unit = Some(lit),
                    0 => return false,
                    _ => unreachable!(),
                }
            }
            if satisfied {
                return false;
            }
            let Some(unit) = unit else {
                return true;
            };
            if !Self::assign(&mut values, unit) {
                return true;
            }
        }
        false
    }
}

impl Tracer for CheckingTracer {
    fn add_original_clause(&mut self, id: i64, redundant: bool, clause: &[i32], restored: bool) {
        assert!(id > 0);
        assert!(!redundant);
        assert!(!restored);
        assert!(self.clauses.insert(id, clause.to_vec()).is_none());
        self.originals += 1;
    }

    fn add_derived_clause(
        &mut self,
        id: i64,
        _redundant: bool,
        witness: i32,
        clause: &[i32],
        antecedents: &[i64],
    ) {
        assert!(id > 0);
        assert_eq!(witness, 0);
        assert!(!antecedents.is_empty());
        assert!(
            self.check_rup(clause, antecedents),
            "clause {id} {clause:?} is not RUP with hints {antecedents:?}"
        );
        assert!(self.clauses.insert(id, clause.to_vec()).is_none());
        self.derived += 1;
    }

    fn delete_clause(&mut self, id: i64, _redundant: bool, clause: &[i32]) {
        let mut added = self
            .clauses
            .remove(&id)
            .unwrap_or_else(|| panic!("deleted unknown clause {id}"));
        let mut deleted = clause.to_vec();
        added.sort_unstable();
        deleted.sort_unstable();
        assert_eq!(
            added, deleted,
            "clause {id} deleted with different literals"
        );
    }

    fn weaken_minus(&mut self, _id: i64, _clause: &[i32]) {
        panic!("unexpected weakening")
    }

    fn strengthen(&mut self, _id: i64) {
        panic!("unexpected strengthening")
    }

    fn finalize_clause(&mut self, _id: i64, _clause: &[i32]) {
        panic!("unexpected finalization")
    }

    fn add_assumption(&mut self, _lit: i32) {
        panic!("unexpected assumption")
    }

    fn add_constraint(&mut self, _clause: &[i32]) {
        panic!("unexpected constraint")
    }

    fn reset_assumptions(&mut self) {
        panic!("unexpected assumption reset")
    }

    fn add_assumption_clause(&mut self, id: i64, clause: &[i32], antecedents: &[i64]) {
        assert!(id > 0);
        assert!(
            self.check_rup(clause, antecedents),
            "core clause {id} {clause:?} is not RUP with hints {antecedents:?}"
        );
        assert!(self.clauses.insert(id, clause.to_vec()).is_none());
    }

    fn add_equisat_clause(&mut self, _id: i64, _clause: &[i32], _witness: &[i32]) {
        panic!("unexpected equisatisfiable clause")
    }

    fn conclude_sat(&mut self, _conclusion_type: i32, model: &[i32]) {
        assert!(!model.is_empty());
        self.concluded_sat = true;
    }

    fn conclude_unsat(&mut self, conclusion_type: i32, clause_ids: &[i64]) {
        if conclusion_type == ASSUMPTIONS {
            assert!(clause_ids.len() <= 1);
            for id in clause_ids {
                assert!(
                    self.clauses.contains_key(id),
                    "core clause {id} is not live"
                );
            }
            self.failed_cores.push(clause_ids.to_vec());
            return;
        }
        assert_eq!(conclusion_type, CONFLICT);
        assert_eq!(clause_ids.len(), 1);
        assert_eq!(
            self.clauses.get(&clause_ids[0]).map(Vec::as_slice),
            Some(&[][..])
        );
        self.concluded_unsat = true;
    }

    fn conclude_unknown(&mut self, _trail: &[i32]) {
        self.concluded_unknown = true;
    }
}

fn pigeonhole(holes: usize) -> Vec<Vec<i32>> {
    let pigeons = holes + 1;
    let var = |p: usize, h: usize| (p * holes + h + 1) as i32;
    let mut formula = Vec::new();
    for p in 0..pigeons {
        formula.push((0..holes).map(|h| var(p, h)).collect());
    }
    for h in 0..holes {
        for p1 in 0..pigeons {
            for p2 in (p1 + 1)..pigeons {
                formula.push(vec![-var(p1, h), -var(p2, h)]);
            }
        }
    }
    formula
}

#[test]
fn traces_lrup_refutation() {
    let formula = pigeonhole(4);
    let mut tracer = CheckingTracer::default();
    let outcome = run_cdcl_search_with_tracer(&formula, &mut tracer);

    assert!(matches!(outcome, CdclOutcome::Unsat(_)));
    assert_eq!(tracer.originals, formula.len());
    assert!(
        tracer.derived > 1,
        "expected learned clauses before the empty clause"
    );
    assert!(tracer.concluded_unsat);
    assert!(!tracer.concluded_sat);
    assert!(!tracer.concluded_unknown);
}

#[test]
fn traces_sat_conclusion() {
    let formula = vec![vec![1, 2], vec![-1, 2]];
    let mut tracer = CheckingTracer::default();
    let outcome = run_cdcl_search_with_tracer(&formula, &mut tracer);

    assert!(matches!(outcome, CdclOutcome::Sat(_)));
    assert_eq!(tracer.originals, formula.len());
    assert!(tracer.concluded_sat);
    assert!(!tracer.concluded_unsat);
    assert!(!tracer.concluded_unknown);
}

#[test]
fn traces_unknown_conclusion_when_budget_expires() {
    let formula = pigeonhole(3);
    let mut tracer = CheckingTracer::default();
    let outcome = run_cdcl_search_with_budget_and_tracer(&formula, Some(0), &mut tracer);

    assert!(matches!(outcome, CdclOutcome::Unknown));
    assert!(tracer.concluded_unknown);
    assert!(!tracer.concluded_sat);
    assert!(!tracer.concluded_unsat);
}

#[test]
fn traces_incremental_refutation() {
    let formula = pigeonhole(4);
    let mut tracer = CheckingTracer::default();
    let mut solver = PlainSolver::new(&[]);
    solver.connect_proof_tracer(&mut tracer);
    for clause in &formula {
        solver.add_clause(clause);
    }
    assert!(matches!(solver.solve(), SolveResult::Unsat));
    drop(solver);

    assert_eq!(tracer.originals, formula.len());
    assert!(tracer.derived > 1);
    assert!(tracer.concluded_unsat);
}

#[test]
fn traces_incremental_root_refutation() {
    let mut tracer = CheckingTracer::default();
    let mut solver = PlainSolver::new(&[]);
    solver.connect_proof_tracer(&mut tracer);
    solver.add_clause(&[1]);
    solver.add_clause(&[-1]);
    assert!(matches!(solver.solve(), SolveResult::Unsat));
    drop(solver);

    assert!(tracer.concluded_unsat);
}

#[test]
#[should_panic(expected = "connect the proof tracer before adding clauses")]
fn tracer_must_be_connected_before_clauses() {
    let mut tracer = CheckingTracer::default();
    let mut solver = PlainSolver::new(&[vec![1, 2]]);
    solver.connect_proof_tracer(&mut tracer);
}

#[test]
#[should_panic(expected = "connect the proof tracer before adding clauses or solving")]
fn tracer_must_be_connected_before_solving() {
    let mut tracer = CheckingTracer::default();
    let mut solver = PlainSolver::new(&[]);
    assert!(matches!(solver.solve(), SolveResult::Sat));
    solver.connect_proof_tracer(&mut tracer);
}

#[test]
fn traces_failed_core_clause() {
    let mut tracer = CheckingTracer::default();
    let mut solver = PlainSolver::new(&[]);
    solver.connect_proof_tracer(&mut tracer);
    solver.add_clause(&[-1, 2]);
    solver.add_clause(&[-2, 3]);
    solver.assume(1);
    solver.assume(-3);
    assert!(matches!(solver.solve(), SolveResult::Unsat));
    assert!(solver.failed(1) && solver.failed(-3));
    drop(solver);

    assert_eq!(tracer.failed_cores.len(), 1);
    let core_ids = &tracer.failed_cores[0];
    assert_eq!(core_ids.len(), 1);
    let mut core = tracer.clauses[&core_ids[0]].clone();
    core.sort_unstable();
    assert_eq!(core, vec![-1, 3]);
}

#[test]
fn traces_clashing_assumptions() {
    let mut tracer = CheckingTracer::default();
    let mut solver = PlainSolver::new(&[]);
    solver.connect_proof_tracer(&mut tracer);
    solver.add_clause(&[1, 2]);
    solver.assume(1);
    solver.assume(-1);
    assert!(matches!(solver.solve(), SolveResult::Unsat));
    assert!(solver.failed(1) && solver.failed(-1));
    drop(solver);

    assert_eq!(tracer.failed_cores, vec![Vec::<i64>::new()]);
}

struct HeldBackClauses {
    clauses: Vec<Vec<i32>>,
}

impl ExternalPropagator for HeldBackClauses {
    fn add_observed_var(&mut self, _var: i32) {}

    fn notify_assignment(&mut self, _lits: &[i32]) -> CallbackResponse {
        CallbackResponse::empty()
    }

    fn notify_new_decision_level(&mut self) -> CallbackResponse {
        CallbackResponse::empty()
    }

    fn notify_backtrack(&mut self, _new_level: usize) -> CallbackResponse {
        CallbackResponse::empty()
    }

    fn cb_check_found_model(&mut self, model: &[i32]) -> CheckFoundModelOutcome {
        let falsified = self
            .clauses
            .iter()
            .position(|clause| clause.iter().all(|lit| model.contains(&-lit)));
        match falsified {
            Some(index) => CheckFoundModelOutcome::Reject(CallbackResponse {
                new_external_clauses: vec![ExternalClause {
                    lits: self.clauses.swap_remove(index),
                    forgettable: false,
                }],
                new_observed_vars: Vec::new(),
            }),
            None => CheckFoundModelOutcome::Accept,
        }
    }
}

#[test]
fn traces_refutation_with_external_clauses() {
    let formula = pigeonhole(5);
    let (given, held): (Vec<_>, Vec<_>) = formula
        .iter()
        .cloned()
        .enumerate()
        .partition(|(index, _)| index % 2 == 0);
    let num_given = given.len();
    let propagator = HeldBackClauses {
        clauses: held.into_iter().map(|(_, clause)| clause).collect(),
    };
    let mut tracer = CheckingTracer::default();
    let mut solver = Solver::<HeldBackClauses>::new(&[]);
    solver.connect_proof_tracer(&mut tracer);
    for (_, clause) in &given {
        solver.add_clause(clause);
    }
    solver.connect_external_propagator(propagator);
    for var in 1..=30 {
        solver.add_observed_var(var);
    }
    assert!(matches!(solver.solve(), SolveResult::Unsat));
    drop(solver);

    assert!(tracer.originals > num_given, "expected external clauses");
    assert!(tracer.derived > 1);
    assert!(tracer.concluded_unsat);
}
