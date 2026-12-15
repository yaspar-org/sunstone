// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

#[allow(unused_imports)]
use crate::proof_log::ProofStep;
use crate::tracer::Tracer;
use std::io::{self, Write};
use vstd::prelude::*;

verus! {

/// Writes the derived clauses and deletions it is sent as an LRAT proof.
#[verifier::external_body]
#[verifier::reject_recursive_types(W)]
pub struct LratWriter<W> {
    out: W,
    last_id: i64,
    error: Option<io::Error>,
}

/// `std::io::Error` is opaque to Verus.
#[verifier::external_type_specification]
#[verifier::external_body]
#[allow(unreachable_pub, dead_code)]
pub struct ExIoError(io::Error);

/// `std::io::Write` is opaque to Verus. Only the writer's unverified methods use it.
#[verifier::external_trait_specification]
#[allow(unreachable_pub)]
pub trait ExWrite {
    type ExternalTraitSpecificationFor: Write;

    fn write(&mut self, buf: &[u8]) -> io::Result<usize>;
    fn flush(&mut self) -> io::Result<()>;
}

} // verus!

impl<W: Write> LratWriter<W> {
    pub fn new(out: W) -> Self {
        Self {
            out,
            last_id: 0,
            error: None,
        }
    }

    pub fn finish(mut self) -> io::Result<W> {
        if let Some(e) = self.error.take() {
            return Err(e);
        }
        self.out.flush()?;
        Ok(self.out)
    }

    fn write_line(&mut self, f: impl FnOnce(&mut W) -> io::Result<()>) {
        if self.error.is_none()
            && let Err(e) = f(&mut self.out)
        {
            self.error = Some(e);
        }
    }
}

impl<W: Write> LratWriter<W> {
    fn note_id(&mut self, id: i64) {
        self.last_id = self.last_id.max(id);
    }

    fn write_derived(&mut self, id: i64, clause: &[i32], antecedents: &[i64]) {
        self.note_id(id);
        self.write_line(|out| {
            write!(out, "{id}")?;
            for lit in clause {
                write!(out, " {lit}")?;
            }
            write!(out, " 0")?;
            for ant in antecedents {
                write!(out, " {ant}")?;
            }
            writeln!(out, " 0")
        });
    }

    fn write_delete(&mut self, id: i64) {
        let last_id = self.last_id;
        // delete lines need an index too so we just use whatever the last id was
        self.write_line(|out| writeln!(out, "{last_id} d {id} 0"));
    }

    fn unsupported(&mut self, id: i64, what: &str) {
        self.note_id(id);
        if self.error.is_none() {
            self.error = Some(io::Error::new(
                io::ErrorKind::Unsupported,
                format!("{what} cannot be written as LRAT"),
            ));
        }
    }
}

verus! {

// The writer is not verified: it is assumed to meet the `Tracer` contract, that `received` grows by
// exactly the step it is sent.
impl<W: Write> Tracer for LratWriter<W> {
    uninterp spec fn received(&self) -> Seq<ProofStep>;

    #[verifier::external_body]
    fn add_original_clause(&mut self, id: i64, _redundant: bool, _clause: &[i32], _restored: bool) {
        self.note_id(id);
    }

    #[verifier::external_body]
    fn add_derived_clause(&mut self, id: i64, _redundant: bool, _witness: i32, clause: &[i32], antecedents: &[i64]) {
        self.write_derived(id, clause, antecedents);
    }

    #[verifier::external_body]
    fn add_equisat_clause(&mut self, id: i64, _clause: &[i32], _witness: &[i32]) {
        self.unsupported(id, "an equisatisfiable clause");
    }

    #[verifier::external_body]
    fn delete_clause(&mut self, id: i64, _redundant: bool, _clause: &[i32]) {
        self.write_delete(id);
    }

    #[verifier::external_body]
    fn weaken_minus(&mut self, _id: i64, _clause: &[i32]) {}

    #[verifier::external_body]
    fn strengthen(&mut self, _id: i64) {}

    #[verifier::external_body]
    fn finalize_clause(&mut self, _id: i64, _clause: &[i32]) {}

    #[verifier::external_body]
    fn add_assumption(&mut self, _lit: i32) {}

    #[verifier::external_body]
    fn add_constraint(&mut self, _clause: &[i32]) {}

    #[verifier::external_body]
    fn reset_assumptions(&mut self) {}

    #[verifier::external_body]
    fn add_assumption_clause(&mut self, _id: i64, _clause: &[i32], _antecedents: &[i64]) {}

    #[verifier::external_body]
    fn conclude_sat(&mut self, _conclusion_type: i32, _model: &[i32]) {}

    #[verifier::external_body]
    fn conclude_unsat(&mut self, _conclusion_type: i32, _clause_ids: &[i64]) {}

    #[verifier::external_body]
    fn conclude_unknown(&mut self, _trail: &[i32]) {}
}

} // verus!
