// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! `SunstoneIpasirUp`: Sunstone with a propagator of the `ipasir-spec` crate.

use ipasir_spec::external_propagator::{
    CallbackResponse, CheckFoundModelOutcome, ExternalClause, ExternalPropagator,
};
use ipasir_spec::ipasir::IpasirState;
use ipasir_spec::ipasir_up::IpasirUpSolver;
use sunstone::ipasir_up::SunstoneIpasirUp;

/// Rejects every model with 1 true by adding the clause `[-1]`.
struct ForbidOne {
    observed: Vec<i32>,
    checks: usize,
}

impl ForbidOne {
    fn new() -> ForbidOne {
        ForbidOne {
            observed: Vec::new(),
            checks: 0,
        }
    }
}

impl ExternalPropagator for ForbidOne {
    fn add_observed_var(&mut self, var: i32) {
        self.observed.push(var);
    }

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
        self.checks += 1;
        if model.contains(&1) {
            CheckFoundModelOutcome::Reject(CallbackResponse {
                new_external_clauses: vec![ExternalClause {
                    lits: vec![-1],
                    forgettable: false,
                }],
                new_observed_vars: Vec::new(),
            })
        } else {
            CheckFoundModelOutcome::Accept
        }
    }
}

/// A solver with `ForbidOne` connected, observing variable 1.
fn forbid_one() -> SunstoneIpasirUp<ForbidOne> {
    let mut s = <SunstoneIpasirUp<ForbidOne>>::new();
    s.connect_external_propagator(ForbidOne::new());
    s.add_observed_var(1);
    s
}

#[test]
fn rejected_model_is_explained_by_a_clause() {
    let mut s = forbid_one();
    s.add_clause(&[1, 2]);
    assert!(matches!(s.solve(), IpasirState::Sat));
    assert_eq!(s.val(1), -1);
    assert_eq!(s.val(2), 2);
    assert!(s.get_propagator().checks >= 1);
    let p = s.disconnect_external_propagator();
    assert_eq!(p.observed, vec![1]);
}

#[test]
fn propagator_clauses_count_for_unsat() {
    let mut s = forbid_one();
    s.add_clause(&[1]);
    assert!(matches!(s.solve(), IpasirState::Unsat));
}

#[test]
fn failed_assumptions_with_a_propagator() {
    let mut s = forbid_one();
    s.add_clause(&[1, 2]);
    s.assume(-2);
    assert!(matches!(s.solve(), IpasirState::Unsat));
    assert!(s.failed(-2));
}

#[test]
fn user_observed_variables_are_in_the_model() {
    let mut s = forbid_one();
    s.add_clause(&[2, 3]);
    s.add_observed_var(3);
    assert!(matches!(s.solve(), IpasirState::Sat));
    assert_ne!(s.val(3), 0);
}

#[test]
fn propagator_changed_between_solves_keeps_its_state() {
    let mut s = forbid_one();
    s.add_clause(&[1, 2]);
    assert!(matches!(s.solve(), IpasirState::Sat));
    s.get_propagator_mut().checks = 0;
    assert!(matches!(s.solve(), IpasirState::Sat));
    assert_eq!(s.get_propagator().checks, 1);
}

#[test]
fn reconnected_propagator_starts_unobserved() {
    let mut s = forbid_one();
    s.add_clause(&[1, 2]);
    assert!(matches!(s.solve(), IpasirState::Sat));
    s.disconnect_external_propagator();
    s.connect_external_propagator(ForbidOne::new());
    assert!(matches!(s.solve(), IpasirState::Sat));
    assert_eq!(s.get_propagator().checks, 1);
}
