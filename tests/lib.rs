// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

use sunstone::internal::{CdclOutcome, parse_dimacs, run_cdcl_search};
use sunstone::solver::{Outcome, solve};

/// A clause is satisfied by `model` (variable-indexed) if some literal is true.
fn clause_ok(clause: &[i32], model: &[bool]) -> bool {
    clause.iter().any(|&l| {
        let v = l.unsigned_abs() as usize;
        v < model.len() && (if l > 0 { model[v] } else { !model[v] })
    })
}

fn assert_sat(formula: &[Vec<i32>]) {
    match solve(formula) {
        Outcome::Sat(model) => {
            for c in formula {
                assert!(
                    clause_ok(c, &model),
                    "clause {:?} not satisfied by {:?}",
                    c,
                    model
                );
            }
        }
        other => panic!("expected Sat, got {:?}", tag(&other)),
    }
}

fn assert_unsat(formula: &[Vec<i32>]) {
    match solve(formula) {
        Outcome::Unsat => {}
        other => panic!("expected Unsat, got {:?}", tag(&other)),
    }
}

fn tag(o: &Outcome) -> &'static str {
    match o {
        Outcome::Sat(_) => "Sat",
        Outcome::Unsat => "Unsat",
        Outcome::Unknown => "Unknown",
    }
}

#[test]
fn empty_clause_unsat() {
    // The empty-clause shortcut: immediate refutation before any search.
    assert_unsat(&[vec![]]);
}

#[test]
fn chain_implication_unsat() {
    // x1, x1->x2, x2->x3, x3->x4, and not x4: a level-0 propagation refutation.
    assert_unsat(&[vec![1], vec![-1, 2], vec![-2, 3], vec![-3, 4], vec![-4]]);
}

/// Deterministic xorshift PRNG for reproducible random instances.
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
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

/// Random 3-SAT at a given clause/var ratio. Returns clauses over `vars`.
fn random_3sat(vars: usize, clauses: usize, seed: u64) -> Vec<Vec<i32>> {
    let mut rng = Rng(seed);
    let mut out = Vec::with_capacity(clauses);
    for _ in 0..clauses {
        let mut c = Vec::with_capacity(3);
        while c.len() < 3 {
            let v = (rng.below(vars as u64) + 1) as i32;
            let l = if rng.below(2) == 0 { v } else { -v };
            if !c.contains(&l) && !c.contains(&-l) {
                c.push(l);
            }
        }
        out.push(c);
    }
    out
}

#[test]
fn random_3sat_underconstrained_sat() {
    // Low ratio: almost always satisfiable. Any answer must be sound, and a
    // SAT claim must carry a model that actually satisfies the formula.
    for seed in 1..=20u64 {
        let f = random_3sat(20, 40, seed);
        match solve(&f) {
            Outcome::Sat(model) => {
                for c in &f {
                    assert!(clause_ok(c, &model), "seed {}: bad model", seed);
                }
            }
            Outcome::Unsat => panic!("seed {}: claimed UNSAT on likely-SAT instance", seed),
            Outcome::Unknown => {}
        }
    }
}

#[test]
fn random_3sat_overconstrained() {
    // High ratio: often unsatisfiable. Both answers must be sound.
    for seed in 1..=20u64 {
        let f = random_3sat(8, 60, seed);
        if let Outcome::Sat(model) = solve(&f) {
            for c in &f {
                assert!(clause_ok(c, &model), "seed {}: bad model", seed);
            }
        }
    }
}

/// Pigeonhole PHP(holes+1, holes): holes+1 pigeons, `holes` holes, each pigeon
/// in some hole, no two pigeons share a hole. Always UNSAT. Variable
/// x(p,h) = pigeon p in hole h, encoded as p*holes + h + 1.
fn pigeonhole(holes: usize) -> Vec<Vec<i32>> {
    let pigeons = holes + 1;
    let var = |p: usize, h: usize| (p * holes + h + 1) as i32;
    let mut f = Vec::new();
    for p in 0..pigeons {
        f.push((0..holes).map(|h| var(p, h)).collect());
    }
    for h in 0..holes {
        for p1 in 0..pigeons {
            for p2 in (p1 + 1)..pigeons {
                f.push(vec![-var(p1, h), -var(p2, h)]);
            }
        }
    }
    f
}

#[test]
fn pigeonhole_php_unsat() {
    // Exponentially hard UNSAT: exercises conflict analysis, clause learning,
    // and clause deletion. Each must be proven UNSAT by the verified checker.
    for holes in 2..=5 {
        assert_unsat(&pigeonhole(holes));
    }
}

#[test]
fn dimacs_parse_and_solve() {
    let text = "c sample cnf\np cnf 3 3\n1 -3 0\n2 3 -1 0\n-2 0\n";
    let f = parse_dimacs(text).expect("valid DIMACS");
    assert_eq!(f, vec![vec![1, -3], vec![2, 3, -1], vec![-2]]);
    assert_sat(&f);
}

#[test]
fn stress_large_php_unsat() {
    use std::time::Instant;
    for holes in 6..=7 {
        let f = pigeonhole(holes);
        let t = Instant::now();
        let r = solve(&f);
        let ms = t.elapsed().as_secs_f64() * 1000.0;
        eprintln!(
            "PHP holes={} clauses={} -> {} in {:.1} ms",
            holes,
            f.len(),
            tag(&r),
            ms
        );
        assert!(matches!(r, Outcome::Unsat), "PHP {} not Unsat", holes);
    }
}

#[test]
fn stress_large_random_3sat() {
    use std::time::Instant;
    // Averaged benchmark over several seeds per size at the 4.26 phase
    // transition, so micro-optimizations are judged on signal not noise.
    for vars in [100usize, 150, 200] {
        let clauses = (vars as f64 * 4.26) as usize;
        let seeds: u64 = 5;
        let mut total_ms = 0.0;
        let (mut sat, mut unsat, mut unknown) = (0, 0, 0);
        for seed in 1..=seeds {
            let f = random_3sat(vars, clauses, seed * 1000 + vars as u64);
            let t = Instant::now();
            let r = solve(&f);
            total_ms += t.elapsed().as_secs_f64() * 1000.0;
            match r {
                Outcome::Sat(model) => {
                    for c in &f {
                        assert!(clause_ok(c, &model), "vars {}: bad model", vars);
                    }
                    sat += 1;
                }
                Outcome::Unsat => unsat += 1,
                Outcome::Unknown => unknown += 1,
            }
        }
        eprintln!(
            "3-SAT vars={} clauses={} seeds={} mean={:.1} ms (sat={} unsat={} unknown={})",
            vars,
            clauses,
            seeds,
            total_ms / seeds as f64,
            sat,
            unsat,
            unknown
        );
    }
}

#[test]
fn literal_zero_or_min_is_unknown() {
    // Not a formula `solve` accepts: each has a literal 0 or `i32::MIN`.
    for f in [
        vec![vec![1, 0]],
        vec![vec![i32::MIN]],
        vec![vec![1], vec![-1, i32::MIN]],
    ] {
        assert!(matches!(solve(&f), Outcome::Unknown), "{f:?}");
        assert!(matches!(run_cdcl_search(&f), CdclOutcome::Unknown), "{f:?}");
    }
}
