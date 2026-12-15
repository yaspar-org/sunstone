// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! The specs the solver is verified against: what a proof means, and the contracts assumed for
//! `std`. The satisfiability and protocol specs are those of the `ipasir-spec` crate.

pub mod proof_semantics;
pub(crate) mod standard_library;

pub use ipasir_spec::protocol;

pub mod satisfiability {
    #[cfg(verus_keep_ghost)]
    pub use super::proof_semantics::{abs_i32, abs_lit};
    pub use ipasir_spec::satisfiability::*;
}
