// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Sunstone: an incremental SAT solver with support for user propagators. Soundness is proven using
//! Verus. Models and proof certificates can also be produced when needed. See the README for more.

#![cfg_attr(verus_keep_ghost, feature(allocator_ext))]

pub mod incremental;
pub mod internal;
pub mod ipasir;
pub mod ipasir_up;
pub mod lrat;
pub mod lrup_proof_checker;
pub mod model_checker;
pub mod proof;
pub mod proof_log;
pub mod solver;
pub mod specs;
pub mod stats;
pub mod tracer;

pub use incremental::{
    CallbackResponse, CheckFoundModelOutcome, DecideResponse, ExternalClause, ExternalPropagator,
    NoPropagator, PlainSolver, PropagateResponse, SolveResult, Solver, Terminator,
};
pub use lrup_proof_checker::{LrupStep, check_lrup};
pub use proof_log::Proof;
pub use solver::{Outcome, solve, solve_with_tracer};
pub use stats::{Segment, Stats};
pub use tracer::Tracer;
pub use vstd::prelude::{Ghost, Seq};
