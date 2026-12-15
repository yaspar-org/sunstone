# Sunstone

An incremental SAT solver written in Rust with soundness conditions checked using [Verus](https://github.com/verus-lang/verus).

Currently a work-in-progress-- see "What is verified" below.

## Solving a single formula

```bash
cargo run --release -- formula.cnf.            # solve a DIMACS CNF file
cargo run --release -- formula.cnf proof.lrat  # also write an LRAT proof if UNSAT
```

The solver prints `s SATISFIABLE` with a `v` line, `s UNSATISFIABLE`, or `s UNKNOWN`.
Exit code will be 10, 20 or 0 respectively.

## Incremental interface

Sunstone exposes an IPASIR interface and has support for external propagators (IPASIR-UP).
It also has a [CaDiCaL](https://github.com/arminbiere/cadical)-style proof tracer and terminator. 

```rust
use sunstone::{PlainSolver, SolveResult};

let mut solver = PlainSolver::new(&[vec![1, 2], vec![-1, 2]]);
solver.assume(-2);
match solver.solve() {
SolveResult::Sat => println!("2 = {}", solver.val(2)),
SolveResult::Unsat => println!("-2 failed: {}", solver.failed(-2)),
SolveResult::Unknown => {}
}
```

## Verifying

You don't need to run Verus to use Sunstone, but if you want to run verification:

1. Download a [Verus release](https://github.com/verus-lang/verus/releases). Get one that matches your architecture and also matches the `vstd` version in `Cargo.toml`.
2. Unzip the download and put the directory on your `PATH`. On macOS, you will need to run the provided `macos_allow_gatekeeper.sh`.
2. Use the Rust toolchain that `verus --version` states.
3. Run `cargo verus verify`

## What is verified

More details will be added in a separate document. In short:

* **Non-incremental use**. Verus proves correct any SAT or UNSAT result provided by sunstone. Every proof step the solver sends to a tracer is a valid LRUP step.
* **Incremental use**. Verus proves correct the basic IPASIR interface. With an external propagator connected, Verus proves correct the IPASIR-UP interface, assuming the propagator meets the `ExternalPropagator` contract.
* **Proof checking**. `check_lrup` is a verified LRUP proof checker: if it accepts a proof, the formula is unsatisfiable.

Not verified: the DIMACS parser, the command-line output, and the LRAT writer.

In no setting do we prove termination, so you may sometimes fail to get a result.

## Acknowledgements

Sunstone's implementation is our own, but we follow other solvers in a few places:

* The proof tracer and terminator traits closely follow the Tracer and Terminator classes of [CaDiCaL](https://github.com/arminbiere/cadical).
* The external propagator interface (mostly) follows the conventions of [IPASIR-UP](https://doi.org/10.4230/LIPIcs.SAT.2023.8), which was first implemented in CaDiCaL.
* Failed-assumption cores are computed with a standard technique that is implemented in [MiniSat](https://github.com/niklasso/minisat) and also in CaDiCaL.

CaDiCaL and MiniSat are both released under the MIT license.

## Security

See [CONTRIBUTING](CONTRIBUTING.md#security-issue-notifications) for more information.

## License

This project is licensed under the Apache-2.0 License.

