// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Incremental solving tests: assume / solve / val / failed.

use sunstone::{PlainSolver, SolveResult, Terminator};

fn tag(r: &SolveResult) -> &'static str {
    match r {
        SolveResult::Sat => "Sat",
        SolveResult::Unsat => "Unsat",
        SolveResult::Unknown => "Unknown",
    }
}

#[test]
fn sat_under_assumption_reads_val() {
    // (1 OR 2). Assume -1: must be SAT with 2 true (val(2) == 2), 1 false.
    let formula = vec![vec![1, 2]];
    let mut up = PlainSolver::new(&formula);
    up.assume(-1);
    match up.solve() {
        SolveResult::Sat => {
            assert_eq!(up.val(-1), -1, "assumed -1 must hold");
            assert_eq!(
                up.val(2),
                2,
                "2 must be true to satisfy (1 OR 2) with 1 false"
            );
        }
        other => panic!("expected Sat, got {}", tag(&other)),
    }
}

#[test]
fn contradictory_assumptions_are_unsat_with_core() {
    // Unit (1): forces 1 true. Assume -1: directly contradicts, UNSAT, and -1
    // is in the failed core.
    let formula = vec![vec![1]];
    let mut up = PlainSolver::new(&formula);
    up.assume(-1);
    match up.solve() {
        SolveResult::Unsat => {
            assert!(up.failed(-1), "-1 must be in the failed core");
        }
        other => panic!("expected Unsat, got {}", tag(&other)),
    }
}

#[test]
fn assumptions_conflicting_via_clause_are_unsat() {
    // (-1 OR -2): 1 and 2 cannot both be true. Assume 1 and 2: UNSAT, core is
    // {1, 2}.
    let formula = vec![vec![-1, -2]];
    let mut up = PlainSolver::new(&formula);
    up.assume(1);
    up.assume(2);
    match up.solve() {
        SolveResult::Unsat => {
            assert!(
                up.failed(1) && up.failed(2),
                "core must contain both 1 and 2"
            );
        }
        other => panic!("expected Unsat, got {}", tag(&other)),
    }
}

#[test]
fn incremental_reuse_two_solves() {
    // Same instance solved twice with different assumptions, reusing the solver.
    // (1 OR 2) AND (-1 OR 2): 2 is implied whenever the clauses hold.
    let formula = vec![vec![1, 2], vec![-1, 2]];
    let mut up = PlainSolver::new(&formula);

    // First: assume 1 -> SAT, 2 true.
    up.assume(1);
    assert!(matches!(up.solve(), SolveResult::Sat));
    assert_eq!(up.val(2), 2);

    // Second: assume -2 -> forces 1 false (from clause 1) and -1 false, but
    // clause (1 OR 2) with 2 false forces 1 true: contradiction. UNSAT.
    up.assume(-2);
    match up.solve() {
        SolveResult::Unsat => {}
        other => panic!("expected Unsat on second solve, got {}", tag(&other)),
    }

    // Third: no assumptions -> plainly SAT again (learned clauses retained).
    assert!(matches!(up.solve(), SolveResult::Sat));
}

#[test]
fn root_refuted_formula_is_unsat_without_assumptions() {
    // Units (1) and (-1) refute the formula at root. With no assumptions,
    // solve must detect this via root propagation and return Unsat.
    let formula = vec![vec![1], vec![-1]];
    let mut up = PlainSolver::new(&formula);
    match up.solve() {
        SolveResult::Unsat => {}
        other => panic!(
            "expected Unsat for root-refuted formula, got {}",
            tag(&other)
        ),
    }
}

#[test]
fn clauses_added_to_empty_solver() {
    let mut up = PlainSolver::new(&[]);
    up.add_clause(&[1, 2]);
    up.add_clause(&[-1, 3]);
    up.add_clause(&[-3]);
    match up.solve() {
        SolveResult::Sat => {
            assert_eq!(up.val(1), -1);
            assert_eq!(up.val(2), 2);
            assert_eq!(up.val(3), -3);
        }
        other => panic!("expected Sat, got {}", tag(&other)),
    }
    up.add_clause(&[-2]);
    assert!(matches!(up.solve(), SolveResult::Unsat));
}

#[test]
fn model_enumeration() {
    let mut up = PlainSolver::new(&[vec![1, 2, 3]]);
    let mut models = 0;
    while let SolveResult::Sat = up.solve() {
        models += 1;
        let blocking: Vec<i32> = (1..=3).map(|var| -up.val(var)).collect();
        up.add_clause(&blocking);
    }
    assert_eq!(models, 7);
}

#[test]
fn val_of_unknown_variable_is_zero() {
    let mut up = PlainSolver::new(&[vec![1]]);
    assert!(matches!(up.solve(), SolveResult::Sat));
    assert_eq!(up.val(5), 0);
}

#[test]
fn assuming_a_fresh_variable() {
    let mut up = PlainSolver::new(&[vec![1, 2]]);
    up.assume(5);
    assert!(matches!(up.solve(), SolveResult::Sat));
    assert_eq!(up.val(5), 5);

    up.assume(5);
    up.assume(-5);
    match up.solve() {
        SolveResult::Unsat => assert!(up.failed(5) && up.failed(-5)),
        other => panic!("expected Unsat, got {}", tag(&other)),
    }
}

struct AlwaysTerminate;

impl Terminator for AlwaysTerminate {
    fn terminated(&mut self) -> bool {
        true
    }
}

#[test]
fn terminator_stops_search() {
    let mut terminator = AlwaysTerminate;
    let mut up = PlainSolver::new(&[vec![1, 2]]);
    up.connect_terminator(&mut terminator);
    assert!(matches!(up.solve(), SolveResult::Unknown));
}

#[test]
#[should_panic(expected = "0 is not a literal")]
fn assuming_zero_panics() {
    let mut solver = PlainSolver::new(&[vec![1]]);
    solver.assume(0);
}

#[test]
#[should_panic(expected = "-2147483648 is not a literal")]
fn adding_i32_min_panics() {
    let mut solver = PlainSolver::new(&[]);
    solver.add_clause(&[1, i32::MIN]);
}

#[test]
fn sat_assigns_every_variable() {
    let mut solver = PlainSolver::new(&[vec![1, 2], vec![-2, 3], vec![4]]);
    solver.assume(5);
    assert!(matches!(solver.solve(), SolveResult::Sat));
    for v in 1..=5 {
        assert!(
            solver.val(v) == v || solver.val(v) == -v,
            "variable {v} unassigned"
        );
    }
}

#[test]
fn is_decision_after_sat() {
    let formula = vec![vec![4], vec![-1, 3], vec![1, 2]];
    let mut up = PlainSolver::new(&formula);
    up.assume(1);
    match up.solve() {
        SolveResult::Sat => {
            assert!(up.is_decision(1), "a placed assumption is a decision");
            assert!(
                up.is_decision(-1),
                "the sign of the literal does not matter"
            );
            assert!(!up.is_decision(3), "3 is propagated");
            assert!(!up.is_decision(4), "4 is fixed by a unit clause");
            assert!(!up.is_decision(0));
            assert!(!up.is_decision(i32::MIN));
            assert!(!up.is_decision(99), "out of range");
        }
        other => panic!("expected Sat, got {}", tag(&other)),
    }
}

#[test]
fn is_decision_is_false_when_unassigned() {
    let formula = vec![vec![1, 2]];
    let mut up = PlainSolver::new(&formula);
    up.add_clause(&[3, 4]);
    for lit in 1..=4 {
        assert!(!up.is_decision(lit), "nothing is assigned before solving");
    }
}

#[test]
fn unused_variables_are_not_decided() {
    let mut solver = PlainSolver::new(&[vec![2000, 1999]]);
    match solver.solve() {
        SolveResult::Sat => {
            assert!(solver.val(2000) != 0 && solver.val(1999) != 0);
            assert_eq!(
                solver.val(1),
                0,
                "variable 1 is in no clause, so it is not assigned"
            );
            assert!(
                solver.stats().decisions <= 2,
                "only used variables are decided"
            );
        }
        other => panic!("expected Sat, got {}", tag(&other)),
    }
}

#[test]
fn an_assumed_variable_is_used() {
    let mut solver = PlainSolver::new(&[vec![1, 2]]);
    solver.assume(5);
    match solver.solve() {
        SolveResult::Sat => {
            assert_eq!(solver.val(5), 5);
            assert_eq!(solver.val(4), 0);
        }
        other => panic!("expected Sat, got {}", tag(&other)),
    }
}

#[test]
#[should_panic(expected = "current state must be SAT")]
fn val_after_unsat_panics() {
    let mut solver = PlainSolver::new(&[vec![1], vec![-1]]);
    assert!(matches!(solver.solve(), SolveResult::Unsat));
    solver.val(1);
}

#[test]
#[should_panic(expected = "current state must be UNSAT")]
fn failed_after_sat_panics() {
    let mut solver = PlainSolver::new(&[vec![1, 2]]);
    solver.assume(1);
    assert!(matches!(solver.solve(), SolveResult::Sat));
    solver.failed(1);
}
