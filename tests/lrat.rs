// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! The LRAT file written by `LratWriter` is accepted by the verified `check_lrup`.

use sunstone::lrat::LratWriter;
use sunstone::{LrupStep, Outcome, check_lrup, solve_with_tracer};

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

/// Parse LRAT text, checking that added clauses are numbered on from the `num_inputs` inputs.
fn parse_lrat(text: &str, num_inputs: usize) -> (Vec<LrupStep>, usize) {
    let mut steps = Vec::new();
    let mut next_id = num_inputs as i64 + 1;
    let mut deletions = 0;
    for line in text.lines() {
        let tokens: Vec<i64> = line
            .split_whitespace()
            .filter(|t| *t != "d")
            .map(|t| t.parse().unwrap())
            .collect();
        let (&id, rest) = tokens.split_first().unwrap();
        assert_eq!(rest.last(), Some(&0), "line not 0-terminated: {line}");
        if line.split_whitespace().nth(1) == Some("d") {
            for &d in &rest[..rest.len() - 1] {
                steps.push(LrupStep::Delete { id: d });
                deletions += 1;
            }
        } else {
            assert_eq!(id, next_id, "clause IDs not sequential: {line}");
            next_id += 1;
            let zero = rest.iter().position(|&t| t == 0).unwrap();
            steps.push(LrupStep::Add {
                clause: rest[..zero].iter().map(|&l| l as i32).collect(),
                antecedents: rest[zero + 1..rest.len() - 1].to_vec(),
            });
        }
    }
    (steps, deletions)
}

#[test]
fn written_lrat_proofs_check() {
    let mut deletions = 0;
    for holes in 3..=8 {
        let f = php(holes);
        let mut writer = LratWriter::new(Vec::new());
        let outcome = solve_with_tracer(&f, Some(&mut writer));
        assert!(matches!(outcome, Outcome::Unsat), "php({holes}) not UNSAT");
        let text = String::from_utf8(writer.finish().unwrap()).unwrap();
        let (steps, d) = parse_lrat(&text, f.len());
        assert!(check_lrup(&f, &steps), "php({holes}): LRAT proof rejected");
        deletions += d;
    }
    assert!(deletions > 0, "no deletions exercised");
}
