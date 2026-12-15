// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! IPASIR-UP tests.

use sunstone::{
    CallbackResponse, CheckFoundModelOutcome, DecideResponse, ExternalClause, ExternalPropagator,
    Outcome, PlainSolver, PropagateResponse, SolveResult, Solver, solve,
};

/// A response adding `clauses`, none forgettable, and observing `vars`.
fn respond(clauses: Vec<Vec<i32>>, vars: Vec<i32>) -> CallbackResponse {
    CallbackResponse {
        new_external_clauses: clauses
            .into_iter()
            .map(|lits| ExternalClause {
                lits,
                forgettable: false,
            })
            .collect(),
        new_observed_vars: vars,
    }
}

/// Tracks the notified assignment and checks it against the solver's model.
struct NotificationChecker {
    values: Vec<i8>,
    assigned_per_level: Vec<Vec<i32>>,
    observed: Vec<bool>,
    models_checked: usize,
}

impl ExternalPropagator for NotificationChecker {
    fn add_observed_var(&mut self, var: i32) {
        self.observed[var as usize] = true;
    }

    fn notify_assignment(&mut self, lits: &[i32]) -> CallbackResponse {
        for &lit in lits {
            let var = lit.unsigned_abs() as usize;
            assert!(
                self.observed[var],
                "notified about unobserved variable {var}"
            );
            assert_eq!(self.values[var], 0, "notified twice about variable {var}");
            self.values[var] = if lit > 0 { 1 } else { -1 };
            self.assigned_per_level.last_mut().unwrap().push(lit);
        }
        CallbackResponse::empty()
    }

    fn notify_new_decision_level(&mut self) -> CallbackResponse {
        self.assigned_per_level.push(Vec::new());
        CallbackResponse::empty()
    }

    fn notify_backtrack(&mut self, new_level: usize) -> CallbackResponse {
        assert!(new_level + 1 < self.assigned_per_level.len());
        for lit in self.assigned_per_level.drain(new_level + 1..).flatten() {
            self.values[lit.unsigned_abs() as usize] = 0;
        }
        CallbackResponse::empty()
    }

    fn cb_check_found_model(&mut self, model: &[i32]) -> CheckFoundModelOutcome {
        let observed_count = self.observed.iter().filter(|&&observed| observed).count();
        assert_eq!(model.len(), observed_count);
        for &lit in model {
            let var = lit.unsigned_abs() as usize;
            let value = if lit > 0 { 1 } else { -1 };
            assert_eq!(
                self.values[var], value,
                "model literal {lit} was not notified"
            );
        }
        self.models_checked += 1;
        CheckFoundModelOutcome::Accept
    }
}

/// Solve observing the odd variables, and compare with a plain solve.
fn check_notifications(formula: &[Vec<i32>], num_vars: usize) {
    let checker = NotificationChecker {
        values: vec![0; num_vars + 1],
        assigned_per_level: vec![Vec::new()],
        observed: vec![false; num_vars + 1],
        models_checked: 0,
    };
    let mut solver = Solver::<NotificationChecker>::new(formula);
    solver.connect_external_propagator(checker);
    for var in (1..=num_vars as i32).step_by(2) {
        solver.add_observed_var(var);
    }
    let result = solver.solve();
    let checker = solver.disconnect_external_propagator().unwrap();
    match (result, solve(formula)) {
        (SolveResult::Sat, Outcome::Sat(_)) => assert_eq!(checker.models_checked, 1),
        (SolveResult::Unsat, Outcome::Unsat) => assert_eq!(checker.models_checked, 0),
        _ => panic!("result differs from the plain solve"),
    }
}

#[derive(Clone, Copy, PartialEq)]
enum Mode {
    /// Clauses only reach the solver by rejecting models.
    Lazy,
    /// Also add a clause as soon as it is unit or falsified.
    EagerClauses,
    /// Like `EagerClauses`, but report the literal of a unit clause through
    /// `cb_propagate`.
    EagerPropagate,
}

/// Holds back clauses of a formula and adds them during search. It tracks the
/// assignment it is notified about, and checks it against the solver's.
struct ClausePropagator {
    clauses: Vec<Vec<i32>>,
    mode: Mode,
    added: Vec<bool>,
    values: Vec<i8>,
    assigned_per_level: Vec<Vec<i32>>,
    pending_clauses: Vec<Vec<i32>>,
    pending_propagations: Vec<(i32, usize)>,
}

impl ClausePropagator {
    fn new(clauses: Vec<Vec<i32>>, num_vars: usize, mode: Mode) -> ClausePropagator {
        ClausePropagator {
            added: vec![false; clauses.len()],
            clauses,
            mode,
            values: vec![0; num_vars + 1],
            assigned_per_level: vec![Vec::new()],
            pending_clauses: Vec::new(),
            pending_propagations: Vec::new(),
        }
    }

    fn value(&self, lit: i32) -> i8 {
        let value = self.values[lit.unsigned_abs() as usize];
        if lit > 0 { value } else { -value }
    }

    fn queue_clause(&mut self, index: usize) {
        self.added[index] = true;
        self.pending_clauses.push(self.clauses[index].clone());
    }

    /// Clause `index` is not added yet, `lit` is unassigned, and every other literal is false.
    fn propagates(&self, lit: i32, index: usize) -> bool {
        !self.added[index]
            && self.value(lit) == 0
            && self.clauses[index]
                .iter()
                .all(|&other| other == lit || self.value(other) < 0)
    }

    fn queue_unit_and_falsified_clauses(&mut self) {
        for index in 0..self.clauses.len() {
            if self.added[index] {
                continue;
            }
            let clause = &self.clauses[index];
            if clause.iter().any(|&lit| self.value(lit) > 0) {
                continue;
            }
            let unassigned: Vec<i32> = clause
                .iter()
                .copied()
                .filter(|&lit| self.value(lit) == 0)
                .collect();
            match unassigned[..] {
                [lit] if self.mode == Mode::EagerPropagate => {
                    self.pending_propagations.push((lit, index))
                }
                [] | [_] => self.queue_clause(index),
                _ => {}
            }
        }
    }
}

impl ExternalPropagator for ClausePropagator {
    fn add_observed_var(&mut self, _var: i32) {}

    fn notify_assignment(&mut self, lits: &[i32]) -> CallbackResponse {
        for &lit in lits {
            let var = lit.unsigned_abs() as usize;
            assert_eq!(self.values[var], 0, "notified twice about variable {var}");
            self.values[var] = if lit > 0 { 1 } else { -1 };
            self.assigned_per_level.last_mut().unwrap().push(lit);
        }
        if self.mode != Mode::Lazy {
            self.queue_unit_and_falsified_clauses();
        }
        respond(std::mem::take(&mut self.pending_clauses), Vec::new())
    }

    fn notify_new_decision_level(&mut self) -> CallbackResponse {
        self.assigned_per_level.push(Vec::new());
        CallbackResponse::empty()
    }

    fn notify_backtrack(&mut self, new_level: usize) -> CallbackResponse {
        assert!(new_level + 1 < self.assigned_per_level.len());
        for lit in self.assigned_per_level.drain(new_level + 1..).flatten() {
            self.values[lit.unsigned_abs() as usize] = 0;
        }
        self.pending_propagations.clear();
        CallbackResponse::empty()
    }

    fn cb_check_found_model(&mut self, model: &[i32]) -> CheckFoundModelOutcome {
        assert_eq!(model.len(), self.values.len() - 1);
        for &lit in model {
            assert_eq!(self.value(lit), 1, "model literal {lit} was not notified");
        }
        let falsified = (0..self.clauses.len())
            .find(|&index| self.clauses[index].iter().all(|lit| model.contains(&-lit)));
        match falsified {
            Some(index) => {
                self.added[index] = true;
                CheckFoundModelOutcome::Reject(respond(
                    vec![self.clauses[index].clone()],
                    Vec::new(),
                ))
            }
            None => CheckFoundModelOutcome::Accept,
        }
    }

    fn cb_propagate(&mut self) -> PropagateResponse {
        while let Some((lit, index)) = self.pending_propagations.pop() {
            if self.propagates(lit, index) {
                self.added[index] = true;
                return PropagateResponse {
                    lit: Some(lit),
                    r: respond(vec![self.clauses[index].clone()], Vec::new()),
                };
            }
        }
        PropagateResponse {
            lit: None,
            r: CallbackResponse::empty(),
        }
    }
}

fn clause_satisfied<P: ExternalPropagator>(solver: &Solver<'_, P>, clause: &[i32]) -> bool {
    clause.iter().any(|&lit| solver.val(lit) == lit)
}

/// Returns whether `formula` is satisfiable, how many held back clauses were added, and how many
/// literals the propagator propagated.
fn check_against_plain_solve(
    formula: &[Vec<i32>],
    num_vars: usize,
    mode: Mode,
) -> (bool, usize, u64) {
    let (given, held): (Vec<_>, Vec<_>) = formula
        .iter()
        .cloned()
        .enumerate()
        .partition(|(index, _)| index % 2 == 0);
    let given: Vec<Vec<i32>> = given.into_iter().map(|(_, clause)| clause).collect();
    let held: Vec<Vec<i32>> = held.into_iter().map(|(_, clause)| clause).collect();

    let propagator = ClausePropagator::new(held, num_vars, mode);
    let mut solver = Solver::<ClausePropagator>::new(&given);
    solver.connect_external_propagator(propagator);
    for var in 1..=num_vars as i32 {
        solver.add_observed_var(var);
    }
    let result = solver.solve();

    let satisfiable = match (result, solve(formula)) {
        (SolveResult::Sat, Outcome::Sat(_)) => {
            for clause in formula {
                assert!(
                    clause_satisfied(&solver, clause),
                    "clause {clause:?} falsified"
                );
            }
            true
        }
        (SolveResult::Unsat, Outcome::Unsat) => false,
        _ => panic!("result differs from the plain solve"),
    };
    let num_propagated = solver.stats().external_reasons;
    let propagator = solver.disconnect_external_propagator().unwrap();
    let num_added = propagator.added.iter().filter(|&&added| added).count();
    (satisfiable, num_added, num_propagated)
}

fn check_random_instances(mode: Mode) {
    let mut rng = Rng(0x9e3779b97f4a7c15);
    let mut num_satisfiable = 0;
    let mut num_unsatisfiable = 0;
    let mut num_added = 0;
    let mut num_propagated = 0;
    for num_vars in [10, 20, 40, 60] {
        for _ in 0..30 {
            let mut formula = random_3sat(&mut rng, num_vars, num_vars * 43 / 10);
            // Unit clauses, so that some held back ones send the solver to the root.
            for _ in 0..num_vars / 10 {
                let var = rng.below(num_vars as u64) as i32 + 1;
                formula.push(vec![if rng.below(2) == 0 { var } else { -var }]);
            }
            let (satisfiable, added, propagated) =
                check_against_plain_solve(&formula, num_vars, mode);
            if satisfiable {
                num_satisfiable += 1;
            } else {
                num_unsatisfiable += 1;
            }
            num_added += added;
            num_propagated += propagated;
        }
    }
    assert!(num_satisfiable > 10 && num_unsatisfiable > 10);
    assert!(num_added > 1000);
    assert_eq!(num_propagated > 0, mode == Mode::EagerPropagate);
}

#[test]
fn lazy_clauses_match_plain_solve() {
    check_random_instances(Mode::Lazy);
}

#[test]
fn eager_clauses_match_plain_solve() {
    check_random_instances(Mode::EagerClauses);
}

#[test]
fn eager_propagations_match_plain_solve() {
    check_random_instances(Mode::EagerPropagate);
}

#[test]
fn pigeonhole_with_held_back_clauses_is_unsat() {
    for mode in [Mode::Lazy, Mode::EagerClauses, Mode::EagerPropagate] {
        check_against_plain_solve(&pigeonhole(6), 42, mode);
    }
}

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    fn below(&mut self, bound: u64) -> u64 {
        self.next() % bound
    }
}

fn random_3sat(rng: &mut Rng, num_vars: usize, num_clauses: usize) -> Vec<Vec<i32>> {
    (0..num_clauses)
        .map(|_| {
            (0..3)
                .map(|_| {
                    let var = rng.below(num_vars as u64) as i32 + 1;
                    if rng.below(2) == 0 { var } else { -var }
                })
                .collect()
        })
        .collect()
}

fn pigeonhole(holes: usize) -> Vec<Vec<i32>> {
    let pigeons = holes + 1;
    let var = |pigeon: usize, hole: usize| (pigeon * holes + hole + 1) as i32;
    let mut formula: Vec<Vec<i32>> = (0..pigeons)
        .map(|pigeon| (0..holes).map(|hole| var(pigeon, hole)).collect())
        .collect();
    for hole in 0..holes {
        for first in 0..pigeons {
            for second in first + 1..pigeons {
                formula.push(vec![-var(first, hole), -var(second, hole)]);
            }
        }
    }
    formula
}

#[test]
fn notifications_match_the_search() {
    let mut rng = Rng(0x9e3779b97f4a7c15);
    for num_vars in [10, 20, 40, 60] {
        for _ in 0..30 {
            let formula = random_3sat(&mut rng, num_vars, num_vars * 43 / 10);
            check_notifications(&formula, num_vars);
        }
    }
    check_notifications(&pigeonhole(6), 42);
}

/// Decides one literal, then leaves decisions to the solver.
struct DecidingPropagator {
    decision: i32,
}

impl ExternalPropagator for DecidingPropagator {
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

    fn cb_check_found_model(&mut self, _model: &[i32]) -> CheckFoundModelOutcome {
        CheckFoundModelOutcome::Accept
    }

    fn cb_decide(&mut self) -> DecideResponse {
        let lit = std::mem::take(&mut self.decision);
        DecideResponse {
            lit: if lit == 0 { None } else { Some(lit) },
            r: CallbackResponse::empty(),
        }
    }
}

#[test]
fn external_decision_is_taken() {
    // The solver's own phase would decide 1 true.
    let propagator = DecidingPropagator { decision: -1 };
    let mut solver = Solver::<DecidingPropagator>::new(&[vec![1, 2]]);
    solver.connect_external_propagator(propagator);
    solver.add_observed_var(1);
    assert!(matches!(solver.solve(), SolveResult::Sat));
    assert_eq!(solver.val(1), -1);
    assert_eq!(solver.val(2), 2);
}

/// Rejects the first model it sees by observing a fresh variable and adding
/// clauses over it.
struct NewVariablePropagator {
    new_var: i32,
    observing_new_var: bool,
    clauses: Vec<Vec<i32>>,
}

impl ExternalPropagator for NewVariablePropagator {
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
        if model.iter().any(|lit| lit.abs() == self.new_var) {
            return CheckFoundModelOutcome::Accept;
        }
        self.observing_new_var = true;
        CheckFoundModelOutcome::Reject(respond(
            std::mem::take(&mut self.clauses),
            vec![self.new_var],
        ))
    }
}

fn solve_with_new_variable(clauses_over_new_var: Vec<Vec<i32>>) -> (SolveResult, [i32; 3]) {
    let mut solver = Solver::<NewVariablePropagator>::new(&[vec![1, 2]]);
    let propagator = NewVariablePropagator {
        new_var: 3,
        observing_new_var: false,
        clauses: clauses_over_new_var,
    };
    solver.connect_external_propagator(propagator);
    solver.add_observed_var(1);
    solver.add_observed_var(2);
    let result = solver.solve();
    let values = [solver.val(1), solver.val(2), solver.val(3)];
    (result, values)
}

#[test]
fn new_variable_from_callback_is_sat() {
    let (result, values) = solve_with_new_variable(vec![vec![3], vec![-3, -1]]);
    assert!(matches!(result, SolveResult::Sat));
    assert_eq!(values, [-1, 2, 3]);
}

#[test]
fn new_variable_from_callback_is_unsat() {
    let (result, _) = solve_with_new_variable(vec![vec![3], vec![-3, -1], vec![-3, -2]]);
    assert!(matches!(result, SolveResult::Unsat));
}

#[test]
fn unsat_from_external_root_conflict_is_remembered() {
    for held in [vec![], vec![-1]] {
        let propagator = ClausePropagator::new(vec![held], 2, Mode::Lazy);
        let mut solver = Solver::<ClausePropagator>::new(&[vec![1], vec![1, 2]]);
        solver.connect_external_propagator(propagator);
        solver.add_observed_var(1);
        solver.add_observed_var(2);
        assert!(matches!(solver.solve(), SolveResult::Unsat));
        assert!(matches!(solver.solve(), SolveResult::Unsat));
        solver.disconnect_external_propagator();
        assert!(matches!(solver.solve(), SolveResult::Unsat));
    }
}

#[test]
fn new_propagator_is_notified_from_scratch() {
    let first = ClausePropagator::new(vec![], 3, Mode::Lazy);
    let second = ClausePropagator::new(vec![], 3, Mode::Lazy);
    let mut solver = Solver::<ClausePropagator>::new(&[vec![1], vec![2, 3]]);
    solver.connect_external_propagator(first);
    for var in 1..=3 {
        solver.add_observed_var(var);
    }
    assert!(matches!(solver.solve(), SolveResult::Sat));
    solver.connect_external_propagator(second);
    for var in 1..=3 {
        solver.add_observed_var(var);
    }
    assert!(matches!(solver.solve(), SolveResult::Sat));
}

struct LateObserver {
    /// Observe variable 1 from the first model check.
    observe_late: bool,
    values: Vec<i8>,
    assigned_per_level: Vec<Vec<i32>>,
    models_checked: usize,
}

impl LateObserver {
    fn new(observe_late: bool) -> LateObserver {
        LateObserver {
            observe_late,
            values: vec![0; 4],
            assigned_per_level: vec![Vec::new()],
            models_checked: 0,
        }
    }
}

impl ExternalPropagator for LateObserver {
    fn add_observed_var(&mut self, _var: i32) {}

    fn notify_assignment(&mut self, lits: &[i32]) -> CallbackResponse {
        for &lit in lits {
            let var = lit.unsigned_abs() as usize;
            assert_eq!(self.values[var], 0, "notified twice about variable {var}");
            self.values[var] = if lit > 0 { 1 } else { -1 };
            self.assigned_per_level.last_mut().unwrap().push(lit);
        }
        CallbackResponse::empty()
    }

    fn notify_new_decision_level(&mut self) -> CallbackResponse {
        self.assigned_per_level.push(Vec::new());
        CallbackResponse::empty()
    }

    fn notify_backtrack(&mut self, new_level: usize) -> CallbackResponse {
        assert!(new_level + 1 < self.assigned_per_level.len());
        for lit in self.assigned_per_level.drain(new_level + 1..).flatten() {
            self.values[lit.unsigned_abs() as usize] = 0;
        }
        CallbackResponse::empty()
    }

    fn cb_check_found_model(&mut self, model: &[i32]) -> CheckFoundModelOutcome {
        for &lit in model {
            let value = self.values[lit.unsigned_abs() as usize];
            assert_eq!(
                if lit > 0 { value } else { -value },
                1,
                "{lit} was not notified"
            );
        }
        self.models_checked += 1;
        if std::mem::take(&mut self.observe_late) {
            CheckFoundModelOutcome::Reject(respond(Vec::new(), vec![1]))
        } else {
            CheckFoundModelOutcome::Accept
        }
    }
}

#[test]
fn root_fixed_variable_observed_late_is_notified() {
    let mut solver = Solver::<LateObserver>::new(&[vec![1], vec![2, 3]]);
    let propagator = LateObserver::new(true);
    solver.connect_external_propagator(propagator);
    solver.add_observed_var(2);
    solver.add_observed_var(3);
    assert!(matches!(solver.solve(), SolveResult::Sat));
    let propagator = solver.disconnect_external_propagator().unwrap();
    assert_eq!(propagator.models_checked, 2);
    assert_eq!(propagator.values[1], 1);

    // The same, observed between solves.
    let propagator = LateObserver::new(false);
    let mut solver = Solver::<LateObserver>::new(&[vec![1], vec![2, 3]]);
    solver.connect_external_propagator(propagator);
    solver.add_observed_var(2);
    solver.add_observed_var(3);
    assert!(matches!(solver.solve(), SolveResult::Sat));
    solver.add_observed_var(1);
    assert!(matches!(solver.solve(), SolveResult::Sat));
    let propagator = solver.disconnect_external_propagator().unwrap();
    assert_eq!(propagator.models_checked, 2);
    assert_eq!(propagator.values[1], 1);
}

/// Adds unit clauses only once their variable is assigned, so a unit whose
/// literal is already true arrives above the root. Tracks the notified
/// assignment and checks it against the solver's models.
struct LateUnits {
    units: Vec<i32>,
    added: Vec<bool>,
    pending_clauses: Vec<Vec<i32>>,
    values: Vec<i8>,
    assigned_per_level: Vec<Vec<i32>>,
    /// Units added while their literal was already true above the root.
    elevated: usize,
    /// Only such units are pending, so nothing should backtrack before the
    /// next decision or model check.
    expect_no_backtrack: bool,
    /// A pending unit is falsified, which does send the solver to the root.
    may_backtrack: bool,
}

impl LateUnits {
    fn new(units: Vec<i32>, num_vars: usize) -> LateUnits {
        LateUnits {
            added: vec![false; units.len()],
            units,
            pending_clauses: Vec::new(),
            values: vec![0; num_vars + 1],
            assigned_per_level: vec![Vec::new()],
            elevated: 0,
            expect_no_backtrack: false,
            may_backtrack: false,
        }
    }

    fn value(&self, lit: i32) -> i8 {
        let value = self.values[lit.unsigned_abs() as usize];
        if lit > 0 { value } else { -value }
    }

    fn clear_expectations(&mut self) {
        self.expect_no_backtrack = false;
        self.may_backtrack = false;
    }
}

impl ExternalPropagator for LateUnits {
    fn add_observed_var(&mut self, _var: i32) {}

    fn notify_assignment(&mut self, lits: &[i32]) -> CallbackResponse {
        for &lit in lits {
            let var = lit.unsigned_abs() as usize;
            assert_eq!(self.values[var], 0, "notified twice about variable {var}");
            self.values[var] = if lit > 0 { 1 } else { -1 };
            self.assigned_per_level.last_mut().unwrap().push(lit);
        }
        // True units first, then at most one false unit: the solver stops at a false unit for
        // conflict analysis, so nothing in the response is left for after the backtrack.
        let level = self.assigned_per_level.len() - 1;
        let mut falsified = None;
        for index in 0..self.units.len() {
            let unit = self.units[index];
            if self.added[index] || self.value(unit) == 0 {
                continue;
            }
            if self.value(unit) < 0 {
                falsified.get_or_insert(index);
                continue;
            }
            self.added[index] = true;
            self.pending_clauses.push(vec![unit]);
            if level > 0 {
                self.elevated += 1;
                self.expect_no_backtrack = true;
            }
        }
        if let Some(index) = falsified {
            self.added[index] = true;
            self.pending_clauses.push(vec![self.units[index]]);
            self.may_backtrack = true;
        }
        respond(std::mem::take(&mut self.pending_clauses), Vec::new())
    }

    fn notify_new_decision_level(&mut self) -> CallbackResponse {
        self.clear_expectations();
        self.assigned_per_level.push(Vec::new());
        CallbackResponse::empty()
    }

    fn notify_backtrack(&mut self, new_level: usize) -> CallbackResponse {
        assert!(
            !self.expect_no_backtrack || self.may_backtrack,
            "a unit clause whose literal was already true caused a backtrack"
        );
        self.clear_expectations();
        assert!(new_level + 1 < self.assigned_per_level.len());
        for lit in self.assigned_per_level.drain(new_level + 1..).flatten() {
            self.values[lit.unsigned_abs() as usize] = 0;
        }
        CallbackResponse::empty()
    }

    fn cb_check_found_model(&mut self, model: &[i32]) -> CheckFoundModelOutcome {
        self.clear_expectations();
        assert_eq!(model.len(), self.values.len() - 1);
        for &lit in model {
            assert_eq!(self.value(lit), 1, "model literal {lit} was not notified");
        }
        // False units held back from earlier responses.
        let held: Vec<usize> = (0..self.units.len())
            .filter(|&index| !self.added[index] && self.value(self.units[index]) < 0)
            .collect();
        let falsified: Vec<Vec<i32>> = held
            .into_iter()
            .map(|index| {
                self.added[index] = true;
                vec![self.units[index]]
            })
            .collect();
        if falsified.is_empty() {
            CheckFoundModelOutcome::Accept
        } else {
            CheckFoundModelOutcome::Reject(respond(falsified, Vec::new()))
        }
    }
}

/// A unit clause whose literal is already true above the root is fixed at
/// level 0 in place: the solver does not backtrack, keeps the literal through
/// later backjumps, and notifies it again after each one.
#[test]
fn unit_already_true_above_root_is_fixed_without_backtracking() {
    let mut rng = Rng(0x2545f4914f6cdd1d);
    let mut num_satisfiable = 0;
    let mut num_unsatisfiable = 0;
    let mut num_elevated = 0;
    for num_vars in [10, 20, 40, 60] {
        for _ in 0..30 {
            let formula = random_3sat(&mut rng, num_vars, num_vars * 4);
            let units: Vec<i32> = (0..num_vars / 10)
                .map(|_| {
                    let var = rng.below(num_vars as u64) as i32 + 1;
                    if rng.below(2) == 0 { var } else { -var }
                })
                .collect();
            let propagator = LateUnits::new(units.clone(), num_vars);
            let mut solver = Solver::<LateUnits>::new(&formula);
            solver.connect_external_propagator(propagator);
            for var in 1..=num_vars as i32 {
                solver.add_observed_var(var);
            }
            let result = solver.solve();

            let mut full = formula.clone();
            full.extend(units.iter().map(|&unit| vec![unit]));
            match (result, solve(&full)) {
                (SolveResult::Sat, Outcome::Sat(_)) => {
                    for clause in &full {
                        assert!(
                            clause_satisfied(&solver, clause),
                            "clause {clause:?} falsified"
                        );
                    }
                    num_satisfiable += 1;
                }
                (SolveResult::Unsat, Outcome::Unsat) => num_unsatisfiable += 1,
                _ => panic!("result differs from the plain solve"),
            }
            let propagator = solver.disconnect_external_propagator().unwrap();
            num_elevated += propagator.elevated;
        }
    }
    assert!(
        num_satisfiable > 10 && num_unsatisfiable > 10,
        "{num_satisfiable} sat, {num_unsatisfiable} unsat"
    );
    assert!(
        num_elevated > 50,
        "only {num_elevated} units arrived already true"
    );
}

/// Decides `decision` first, and once `trigger` is notified, sends `clauses` as
/// external clauses.
struct ClausesAfterTrigger {
    decision: i32,
    trigger: i32,
    triggered: bool,
    clauses: Vec<Vec<i32>>,
}

impl ExternalPropagator for ClausesAfterTrigger {
    fn add_observed_var(&mut self, _var: i32) {}

    fn notify_assignment(&mut self, lits: &[i32]) -> CallbackResponse {
        if lits.contains(&self.trigger) {
            self.triggered = true;
        }
        CallbackResponse::empty()
    }

    fn notify_new_decision_level(&mut self) -> CallbackResponse {
        CallbackResponse::empty()
    }

    fn notify_backtrack(&mut self, _new_level: usize) -> CallbackResponse {
        CallbackResponse::empty()
    }

    fn cb_check_found_model(&mut self, _model: &[i32]) -> CheckFoundModelOutcome {
        CheckFoundModelOutcome::Accept
    }

    fn cb_decide(&mut self) -> DecideResponse {
        let lit = std::mem::take(&mut self.decision);
        DecideResponse {
            lit: if lit == 0 { None } else { Some(lit) },
            r: CallbackResponse::empty(),
        }
    }

    fn cb_propagate(&mut self) -> PropagateResponse {
        let clauses = if self.triggered {
            std::mem::take(&mut self.clauses)
        } else {
            Vec::new()
        };
        PropagateResponse {
            lit: None,
            r: respond(clauses, Vec::new()),
        }
    }
}

fn solve_with_clauses_after_trigger(
    formula: &[Vec<i32>],
    decision: i32,
    trigger: i32,
    clauses: Vec<Vec<i32>>,
) -> SolveResult {
    let propagator = ClausesAfterTrigger {
        decision,
        trigger,
        triggered: false,
        clauses,
    };
    let mut solver = Solver::<ClausesAfterTrigger>::new(formula);
    solver.connect_external_propagator(propagator);
    for var in 1..=4 {
        solver.add_observed_var(var);
    }
    let result = solver.solve();
    let propagator = solver.disconnect_external_propagator().unwrap();
    assert!(propagator.triggered, "the external clauses were never sent");
    result
}

#[test]
fn unassigned_external_unit_above_root_is_assigned_at_root() {
    // Deciding 3 opens level 1 with 1 unassigned; the unit [1] is then
    // assigned at level 0 without backjumping, and refutes the formula.
    let result = solve_with_clauses_after_trigger(
        &[vec![-1, 2], vec![-1, -2], vec![3, 4]],
        3,
        3,
        vec![vec![1]],
    );
    assert!(matches!(result, SolveResult::Unsat));
}

#[test]
fn true_external_unit_above_root_is_elevated() {
    // Deciding 1 makes the unit [1] true at level 1; it is elevated to level 0
    // in place, and the clauses after it refute the formula.
    let result = solve_with_clauses_after_trigger(
        &[vec![3, 4]],
        1,
        1,
        vec![vec![1], vec![-1, 2], vec![-1, -2]],
    );
    assert!(matches!(result, SolveResult::Unsat));
}

#[test]
fn falsified_external_unit_above_root_is_assigned_at_root() {
    // Deciding -1 falsifies the unit [1] at level 1; undoing level 1 and
    // assigning 1 at level 0 refutes the formula.
    let result = solve_with_clauses_after_trigger(
        &[vec![-1, 2], vec![-1, -2], vec![3, 4]],
        -1,
        -1,
        vec![vec![1]],
    );
    assert!(matches!(result, SolveResult::Unsat));
}

#[test]
#[should_panic(expected = "connect a propagator before observing variables")]
fn observing_without_a_propagator_is_rejected() {
    let mut solver = PlainSolver::new(&[vec![1, 2], vec![-1]]);
    solver.add_observed_var(2);
}

#[test]
#[should_panic(expected = "-2 is not a variable")]
fn observing_a_negative_literal_is_rejected() {
    let propagator = ClausePropagator::new(vec![], 2, Mode::Lazy);
    let mut solver = Solver::<ClausePropagator>::new(&[vec![1, 2], vec![-1]]);
    solver.connect_external_propagator(propagator);
    solver.add_observed_var(-2);
}

/// Accepts every model (at most 1000 times), and adds `clause` as one external clause.
struct AcceptOnce {
    models_checked: usize,
    clause: Vec<i32>,
    given: bool,
}

impl ExternalPropagator for AcceptOnce {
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

    fn cb_check_found_model(&mut self, _model: &[i32]) -> CheckFoundModelOutcome {
        self.models_checked += 1;
        assert!(
            self.models_checked <= 1000,
            "solve asked to check an accepted model again"
        );
        CheckFoundModelOutcome::Accept
    }

    fn cb_propagate(&mut self) -> PropagateResponse {
        let clauses = if self.given || self.clause.is_empty() {
            Vec::new()
        } else {
            self.given = true;
            vec![self.clause.clone()]
        };
        PropagateResponse {
            lit: None,
            r: respond(clauses, Vec::new()),
        }
    }
}

/// Solve `formula` observing `observed`, with a propagator that adds `clause`; return the result
/// and the values of variables 1 to 6.
fn solve_accepting(
    formula: &[Vec<i32>],
    observed: &[i32],
    clause: Vec<i32>,
) -> (SolveResult, Vec<i32>) {
    let propagator = AcceptOnce {
        models_checked: 0,
        clause,
        given: false,
    };
    let mut solver = Solver::<AcceptOnce>::new(formula);
    solver.connect_external_propagator(propagator);
    for &var in observed {
        solver.add_observed_var(var);
    }
    let result = solver.solve();
    let values = (1..=6).map(|var| solver.val(var)).collect();
    (result, values)
}

#[test]
fn unused_variables_below_an_observed_one_are_sat() {
    assert!(matches!(
        solve_accepting(&[vec![3]], &[3], vec![]).0,
        SolveResult::Sat
    ));
    assert!(matches!(
        solve_accepting(&[vec![1], vec![3]], &[1], vec![]).0,
        SolveResult::Sat
    ));
    assert!(matches!(
        solve_accepting(&[vec![1, 2]], &[5], vec![]).0,
        SolveResult::Sat
    ));
}

#[test]
fn external_clause_over_new_variables_is_satisfied() {
    let (result, values) = solve_accepting(&[vec![1], vec![1, 2]], &[1, 2, 5, 6], vec![-1, 5, 6]);
    assert!(matches!(result, SolveResult::Sat));
    assert!(
        values[4] == 5 || values[5] == 6,
        "clause (-1 5 6) is false: {values:?}"
    );
}

/// Holds back clauses, and explains a rejected model with a forgettable clause: the first held
/// clause the model falsifies.
struct PropExplainer {
    held: Vec<Vec<i32>>,
}

impl ExternalPropagator for PropExplainer {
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
            .held
            .iter()
            .find(|clause| clause.iter().all(|lit| model.contains(&-lit)));
        match falsified {
            Some(clause) => CheckFoundModelOutcome::Reject(CallbackResponse {
                new_external_clauses: vec![ExternalClause {
                    lits: clause.clone(),
                    forgettable: true,
                }],
                new_observed_vars: Vec::new(),
            }),
            None => CheckFoundModelOutcome::Accept,
        }
    }
}

/// Solve `given` with `held` explaining rejected models, and check the result against a plain
/// solve of both together.
fn check_explained_by_forgettable_clauses(
    given: &[Vec<i32>],
    held: Vec<Vec<i32>>,
    num_vars: usize,
) -> bool {
    let formula: Vec<Vec<i32>> = given.iter().chain(held.iter()).cloned().collect();
    let propagator = PropExplainer { held };
    let mut solver = Solver::<PropExplainer>::new(given);
    solver.connect_external_propagator(propagator);
    for var in 1..=num_vars as i32 {
        solver.add_observed_var(var);
    }
    match (solver.solve(), solve(&formula)) {
        (SolveResult::Sat, Outcome::Sat(_)) => {
            for clause in &formula {
                assert!(
                    clause_satisfied(&solver, clause),
                    "clause {clause:?} falsified"
                );
            }
            true
        }
        (SolveResult::Unsat, Outcome::Unsat) => false,
        _ => panic!("result differs from the plain solve"),
    }
}

#[test]
fn rejection_explained_by_a_forgettable_clause_is_accepted() {
    assert!(check_explained_by_forgettable_clauses(
        &[vec![1, 2, 3]],
        vec![vec![-1, -2], vec![-1, -3], vec![-2, -3]],
        3
    ));
    let mut rng = Rng(0x2545f4914f6cdd1d);
    let mut num_satisfiable = 0;
    for _ in 0..50 {
        let num_vars = 20;
        let formula = random_3sat(&mut rng, num_vars, num_vars * 43 / 10);
        let (given, held): (Vec<_>, Vec<_>) = formula
            .into_iter()
            .enumerate()
            .partition(|(index, _)| index % 2 == 0);
        let given: Vec<Vec<i32>> = given.into_iter().map(|(_, clause)| clause).collect();
        let held: Vec<Vec<i32>> = held.into_iter().map(|(_, clause)| clause).collect();
        if check_explained_by_forgettable_clauses(&given, held, num_vars) {
            num_satisfiable += 1;
        }
    }
    assert!(num_satisfiable > 5 && num_satisfiable < 45);
}
