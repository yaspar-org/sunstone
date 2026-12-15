// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

use std::fs::File;
use std::io::BufWriter;
use std::path::PathBuf;
use std::process::ExitCode;

use clap::Parser;
use sunstone::internal::parse_dimacs;
use sunstone::lrat::LratWriter;
use sunstone::{Outcome, Tracer, solve_with_tracer};

/// Solve a CNF file.
#[derive(Parser)]
#[command(version, about)]
struct Args {
    /// path to CNF file
    cnf: PathBuf,
    /// path to write proof to (LRAT)
    proof: Option<PathBuf>,
}

fn main() -> ExitCode {
    let args = Args::parse();

    let input = match std::fs::read_to_string(&args.cnf) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("{}: {e}", args.cnf.display());
            return ExitCode::FAILURE;
        }
    };
    let formula = match parse_dimacs(&input) {
        Ok(f) => f,
        Err(e) => {
            eprintln!("{}: {e}", args.cnf.display());
            return ExitCode::FAILURE;
        }
    };
    let mut writer = match &args.proof {
        Some(path) => match File::create(path) {
            Ok(file) => Some(LratWriter::new(BufWriter::new(file))),
            Err(e) => {
                eprintln!("{}: {e}", path.display());
                return ExitCode::FAILURE;
            }
        },
        None => None,
    };

    let outcome = solve_with_tracer(&formula, writer.as_mut().map(|w| w as &mut dyn Tracer));

    if let (Some(writer), Some(path)) = (writer, &args.proof)
        && let Err(e) = writer.finish()
    {
        eprintln!("{}: {e}", path.display());
        return ExitCode::FAILURE;
    }

    match outcome {
        Outcome::Sat(model) => {
            println!("s SATISFIABLE");
            let mut line = String::from("v");
            for (v, &value) in model.iter().enumerate().skip(1) {
                let lit = if value { v as i64 } else { -(v as i64) };
                line.push_str(&format!(" {lit}"));
            }
            println!("{line} 0");
            ExitCode::from(10)
        }
        Outcome::Unsat => {
            println!("s UNSATISFIABLE");
            ExitCode::from(20)
        }
        Outcome::Unknown => {
            println!("s UNKNOWN");
            ExitCode::from(0)
        }
    }
}
