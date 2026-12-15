// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Proof tracer. Modeled after CaDiCaL's Tracer.

use crate::proof_log::Proof;
use vstd::prelude::*;

verus! {

#[allow(unused_imports)]
use crate::proof::consistency::*;
#[allow(unused_imports)]
use crate::proof::equisat::*;
#[allow(unused_imports)]
use crate::specs::proof_semantics::*;
#[allow(unused_imports)]
use crate::proof::rup::*;
#[allow(unused_imports)]
use crate::proof_log::ProofStep;
#[allow(unused_imports)]
use crate::proof_log::*;
#[allow(unused_imports)]
use crate::specs::satisfiability::*;

// These are conclusion types sent to conclude_unsat.
// These match cadical's values for compatibility reasons.
/// The clauses are unsatisfiable on their own.
pub const CONFLICT: i32 = 1;
/// The clauses are unsatisfiable under the assumptions.
pub const ASSUMPTIONS: i32 = 2;
// pub const CONSTRAINT: i32 = 4; // not used yet

/// Proof tracer. It records events related to the proof throughout solving
pub trait Tracer {
    /// Every step this tracer has been sent
    spec fn received(&self) -> Seq<ProofStep>;

    /// An input clause was added, maybe from add_clause or by a user propatator. For now redundant
    /// and restored are always false. These are used by cadical, and we may use them in the future.
    fn add_original_clause(&mut self, id: i64, redundant: bool, clause: &[i32], restored: bool)
        requires
            original_ok(old(self).received(), id as int, view_clause(clause@)),
        ensures
            final(self).received() == old(self).received().push(ProofStep::Original { clause: view_clause(clause@) });

    /// A clause was derived. The "antecedents" are IDs fo the clauses that justify this addition.
    /// For now, witness is always zero but this may change in the future.
    fn add_derived_clause(
        &mut self,
        id: i64,
        redundant: bool,
        witness: i32,
        clause: &[i32],
        antecedents: &[i64],
    )
        requires
            derived_ok(old(self).received(), id as int, view_clause(clause@), antecedents@),
        ensures
            final(self).received() == old(self).received().push(
                ProofStep::Add { clause: view_clause(clause@), antecedents: antecedents@ },
            );

    /// (Not yet used). A clause was added that preserves satisfiability, but is not necessarily
    /// implied.
    fn add_equisat_clause(&mut self, id: i64, clause: &[i32], witness: &[i32])
        requires
            equisat_ok(old(self).received(), id as int, view_clause(clause@), view_clause(witness@)),
        ensures
            final(self).received() == old(self).received().push(
                ProofStep::AddEquisat { clause: view_clause(clause@), witness: view_clause(witness@) },
            );

    /// A clause was marked as deleted
    fn delete_clause(&mut self, id: i64, redundant: bool, clause: &[i32])
        requires
            deletion_ok(old(self).received(), id as int, view_clause(clause@)),
        ensures
            final(self).received() == old(self).received().push(ProofStep::Delete { id });

    /// (Not yet used)
    fn weaken_minus(&mut self, id: i64, clause: &[i32])
        requires
            false;

    /// (Not yet used)
    fn strengthen(&mut self, id: i64)
        requires
            false;

    /// (Not yet used)
    fn finalize_clause(&mut self, id: i64, clause: &[i32])
        requires
            false;

    /// (Not yet used)
    fn add_assumption(&mut self, lit: i32)
        requires
            false;

    /// (Not yet used)
    fn add_constraint(&mut self, clause: &[i32])
        requires
            false;

    /// (Not yet used)
    fn reset_assumptions(&mut self)
        requires
            false;

    /// The assumptions of a solve failed, and the solver derived "clause" which is the negations of
    /// the failed assumptions. The values for "id" and "antecedents" are the same as in
    /// add_derived_clause.
    fn add_assumption_clause(&mut self, id: i64, clause: &[i32], antecedents: &[i64])
        requires
            derived_ok(old(self).received(), id as int, view_clause(clause@), antecedents@),
        ensures
            final(self).received() == old(self).received().push(
                ProofStep::Add { clause: view_clause(clause@), antecedents: antecedents@ },
            );

    /// solve ended in sat, and provides a model.
    fn conclude_sat(&mut self, conclusion_type: i32, model: &[i32])
        ensures
            final(self).received() == old(self).received().push(ProofStep::ConcludeSat { model: model@ });

    /// solve ended in unsat. If conclusion_type is CONFLICT then clause_ids has just the id for the
    /// empty clause. If it is ASSUMPTIONS then it's the ID of the clause sent to
    /// add_assumption_clause.
    fn conclude_unsat(&mut self, conclusion_type: i32, clause_ids: &[i64])
        requires
            step_valid(old(self).received(), ProofStep::ConcludeUnsat { conclusion_type, ids: clause_ids@ }),
        ensures
            final(self).received() == old(self).received().push(
                ProofStep::ConcludeUnsat { conclusion_type, ids: clause_ids@ },
            );

    /// solve ended without an actual answer
    fn conclude_unknown(&mut self, trail: &[i32])
        ensures
            final(self).received() == old(self).received().push(ProofStep::ConcludeUnknown);
}

/// No literal of `c` is `0` or `i32::MIN`.
pub open spec fn literals_only(c: Clause) -> bool {
    forall|k: int| 0 <= k < c.len() ==> #[trigger] c[k] != 0 && c[k] != i32::MIN
}

/// What `add_original_clause` is guaranteed: `id` is the next clause ID (one more than the number
/// of clauses sent), `clause` has only literals, and the step is well formed (no variable of
/// `clause` is touched).
pub open spec fn original_ok(r: Seq<ProofStep>, id: int, clause: Clause) -> bool {
    &&& id == proof_clauses(r).len() + 1
    &&& literals_only(clause)
    &&& step_valid(r, ProofStep::Original { clause })
}

/// What `add_derived_clause` is guaranteed: `id` is the next clause ID, and the step is well
/// formed (a proper LRUP step whose ants are all live).
pub open spec fn derived_ok(r: Seq<ProofStep>, id: int, clause: Clause, ants: Seq<i64>) -> bool {
    &&& id == proof_clauses(r).len() + 1
    &&& step_valid(r, ProofStep::Add { clause, antecedents: ants })
}

/// What `add_equisat_clause` is guaranteed: `id` is the next clause ID, `clause` has only
/// literals, and the step is well formed (`extension_ok` against the live clauses).
pub open spec fn equisat_ok(r: Seq<ProofStep>, id: int, clause: Clause, witness: Seq<int>) -> bool {
    &&& id == proof_clauses(r).len() + 1
    &&& literals_only(clause)
    &&& step_valid(r, ProofStep::AddEquisat { clause, witness })
}

/// What `delete_clause` is guaranteed: the step is well formed (clause `id` is live), and `clause`
/// has the literals of clause `id`.
pub open spec fn deletion_ok(r: Seq<ProofStep>, id: int, clause: Clause) -> bool {
    &&& step_valid(r, ProofStep::Delete { id: id as i64 })
    &&& same_lits(clause, proof_clauses(r)[id - 1])
}

/// ProofRecorder is what's passed around in the solver, and is responsible for two things.
/// First, it writes our own internal proof. Second, it carries any Tracer defined by the user and
/// sends it each step of that proof.
pub(crate) struct ProofRecorder<'a> {
    proof: Proof,
    tracer: Option<&'a mut dyn Tracer>,
    /// Some step has been recorded.
    recorded: bool,
}

impl<'a> ProofRecorder<'a> {
    /// A recorder with an empty proof. A tracer must not have been sent anything yet.
    pub(crate) fn new(tracer: Option<&'a mut dyn Tracer>) -> (r: Self)
        requires
            tracer matches Some(t) ==> t.received().len() == 0,
        ensures
            r.steps() == Seq::<ProofStep>::empty(),
            !r.late_inputs(),
            r.no_touched(),
            r.trace_ok(),
    {
        let r = Self {
            proof: Proof::new(),
            tracer,
            recorded: false,
        };
        proof {
            lemma_empty_proof();
            if let Some(ref t) = r.tracer {
                assert(t.received() =~= Seq::<ProofStep>::empty());
            }
        }
        r
    }

    /// Whether nothing has been recorded yet.
    pub(crate) fn nothing_recorded(&self) -> (r: bool)
        requires
            self.trace_ok(),
        ensures
            r == (self.steps() == Seq::<ProofStep>::empty()),
    {
        proof {
            if !self.recorded {
                assert(self.steps() =~= Seq::<ProofStep>::empty());
            } else {
                assert(self.steps().len() > 0);
            }
        }
        !self.recorded
    }

    /// Connect `tracer`, before anything is recorded.
    pub(crate) fn connect(&mut self, tracer: &'a mut dyn Tracer)
        requires
            old(self).trace_ok(),
            old(self).steps() == Seq::<ProofStep>::empty(),
            tracer.received().len() == 0,
        ensures
            final(self).steps() == old(self).steps(),
            final(self).late_inputs() == old(self).late_inputs(),
            final(self).no_touched() == old(self).no_touched(),
            final(self).trace_ok(),
    {
        proof { assert(tracer.received() =~= Seq::<ProofStep>::empty()); }
        self.tracer = Some(tracer);
    }

    /// Stop sending steps to the tracer.
    pub(crate) fn disconnect(&mut self)
        requires
            old(self).trace_ok(),
        ensures
            final(self).steps() == old(self).steps(),
            final(self).late_inputs() == old(self).late_inputs(),
            final(self).no_touched() == old(self).no_touched(),
            final(self).trace_ok(),
    {
        self.tracer = None;
    }

    /// The proof's invariant: every model of the inputs extends to a model of the live clauses,
    /// changing only touched variables, and with `no_touched` no variable is touched. Does no
    /// work; it only brings the invariant into scope for the caller.
    pub(crate) fn certify(&self)
        ensures
            models_extend(
                originals(self.steps()),
                proof_clauses(self.steps()),
                proof_dead(self.steps()),
                proof_touched(self.steps()),
            ),
            self.no_touched() ==> forall|v: int| !proof_touched(self.steps()).contains(v),
    {
        self.proof.certify();
    }

    /// Move the recorded proof out, leaving an empty one.
    pub(crate) fn take_proof(&mut self) -> (proof: Proof)
        ensures
            proof.steps_view() == old(self).steps(),
            proof.late_inputs() == old(self).late_inputs(),
    {
        let mut proof = Proof::new();
        core::mem::swap(&mut self.proof, &mut proof);
        proof
    }

    pub(crate) fn add_original(&mut self, id: i64, clause: &[i32])
        requires
            old(self).no_touched(),
            old(self).trace_ok(),
            id as int == proof_clauses(old(self).steps()).len() + 1,
            literals_only(view_clause(clause@)),
        ensures
            pushed_clause(final(self).steps(), old(self).steps(), view_clause(clause@), true),
            proof_clauses(old(self).steps()).len() == originals(old(self).steps()).len()
                ==> final(self).late_inputs() == old(self).late_inputs(),
            final(self).no_touched(),
            final(self).trace_ok(),
    {
        let ghost steps0 = self.proof.steps_view();
        proof { assert(untouched_clause(proof_touched(steps0), view_clause(clause@))); }
        self.proof.add_original(Ghost(view_clause(clause@)));
        self.recorded = true;
        proof { lemma_push_sets(steps0, self.proof.steps_view().last()); }
        if let Some(tracer) = &mut self.tracer {
            tracer.add_original_clause(id, false, clause, false);
        }
    }

    pub(crate) fn add_rup(
        &mut self,
        id: i64,
        redundant: bool,
        clause: &[i32],
        antecedents: &[i64],
    )
        requires
            old(self).no_touched(),
            old(self).trace_ok(),
            id as int == proof_clauses(old(self).steps()).len() + 1,
            step_valid(
                old(self).steps(),
                ProofStep::Add { clause: view_clause(clause@), antecedents: antecedents@ },
            ),
        ensures
            pushed_clause(final(self).steps(), old(self).steps(), view_clause(clause@), false),
            inputs_kept_from(final(self), old(self)),
            final(self).no_touched(),
            final(self).trace_ok(),
    {
        let ghost steps0 = self.proof.steps_view();
        self.proof.add_derived_lrup(Ghost(view_clause(clause@)), Ghost(antecedents@));
        self.recorded = true;
        proof { lemma_push_sets(steps0, self.proof.steps_view().last()); }
        if let Some(tracer) = &mut self.tracer {
            tracer.add_derived_clause(id, redundant, 0, clause, antecedents);
        }
    }

    /// Record the negations of a failed-assumption core, `clause`, derived from `antecedents`.
    pub(crate) fn add_assumption_rup(&mut self, id: i64, clause: &[i32], antecedents: &[i64])
        requires
            old(self).no_touched(),
            old(self).trace_ok(),
            id as int == proof_clauses(old(self).steps()).len() + 1,
            step_valid(
                old(self).steps(),
                ProofStep::Add { clause: view_clause(clause@), antecedents: antecedents@ },
            ),
        ensures
            pushed_clause(final(self).steps(), old(self).steps(), view_clause(clause@), false),
            inputs_kept_from(final(self), old(self)),
            final(self).no_touched(),
            final(self).trace_ok(),
    {
        let ghost steps0 = self.proof.steps_view();
        self.proof.add_derived_lrup(Ghost(view_clause(clause@)), Ghost(antecedents@));
        self.recorded = true;
        proof { lemma_push_sets(steps0, self.proof.steps_view().last()); }
        if let Some(tracer) = &mut self.tracer {
            tracer.add_assumption_clause(id, clause, antecedents);
        }
    }

    pub(crate) fn delete(&mut self, id: i64, redundant: bool, clause: &[i32])
        requires
            old(self).no_touched(),
            old(self).trace_ok(),
            step_valid(old(self).steps(), ProofStep::Delete { id }),
            same_lits(view_clause(clause@), proof_clauses(old(self).steps())[id - 1]),
        ensures
            final(self).steps() == old(self).steps().push(ProofStep::Delete { id }),
            final(self).late_inputs() == old(self).late_inputs(),
            final(self).no_touched(),
            final(self).trace_ok(),
    {
        let ghost steps0 = self.proof.steps_view();
        self.proof.delete(Ghost(id));
        self.recorded = true;
        proof { lemma_push_sets(steps0, self.proof.steps_view().last()); }
        if let Some(tracer) = &mut self.tracer {
            tracer.delete_clause(id, redundant, clause);
        }
    }

    /// Record a conclusion in the proof. It adds no clause and touches no variable.
    fn record_conclusion(&mut self, Ghost(step): Ghost<ProofStep>)
        requires
            is_conclusion(step),
            step_valid(old(self).steps(), step),
            old(self).no_touched(),
        ensures
            final(self).steps() == old(self).steps().push(step),
            final(self).late_inputs() == old(self).late_inputs(),
            final(self).no_touched(),
            final(self).tracer == old(self).tracer,
            final(self).recorded,
    {
        let ghost steps0 = self.proof.steps_view();
        self.proof.conclude(Ghost(step));
        self.recorded = true;
        proof { lemma_push_sets(steps0, step); }
    }

    /// Report a model: `model[v]` is the value of variable `v` (index 0 unused).
    pub(crate) fn conclude_sat(&mut self, model: &[bool])
        requires
            old(self).no_touched(),
            old(self).trace_ok(),
        ensures
            pushed_conclusion(final(self).steps(), old(self).steps()),
            proof_clauses(final(self).steps()) == proof_clauses(old(self).steps()),
            inputs_kept_from(final(self), old(self)),
            final(self).no_touched(),
            final(self).trace_ok(),
    {
        let signed_model = signed_lits(model);
        let ghost step = ProofStep::ConcludeSat { model: signed_model@ };
        let ghost steps0 = self.proof.steps_view();
        self.record_conclusion(Ghost(step));
        proof { lemma_push_step(steps0, step); }
        if let Some(tracer) = &mut self.tracer {
            tracer.conclude_sat(0, &signed_model);
        }
    }

    /// Report the refutation: `empty_id` is a live empty clause.
    pub(crate) fn conclude_unsat(&mut self, empty_id: i64)
        requires
            old(self).no_touched(),
            old(self).trace_ok(),
            live(old(self).steps(), empty_id as int),
            proof_clauses(old(self).steps())[empty_id - 1].len() == 0,
        ensures
            pushed_conclusion(final(self).steps(), old(self).steps()),
            proof_clauses(final(self).steps()) == proof_clauses(old(self).steps()),
            inputs_kept_from(final(self), old(self)),
            forall|id: int| live(old(self).steps(), id) ==> live(final(self).steps(), id),
            final(self).no_touched(),
            final(self).trace_ok(),
    {
        let ids = [empty_id];
        let ghost step = ProofStep::ConcludeUnsat { conclusion_type: CONFLICT, ids: ids@ };
        let ghost steps0 = self.proof.steps_view();
        self.record_conclusion(Ghost(step));
        proof {
            lemma_push_step(steps0, step);
            lemma_live_push_conclusion(steps0, step);
        }
        if let Some(tracer) = &mut self.tracer {
            tracer.conclude_unsat(CONFLICT, &ids);
        }
    }

    /// Report that the assumptions failed: `core_id` is a live clause, the negations of the failed
    /// assumptions, or `None` when they contain a literal and its negation.
    pub(crate) fn conclude_assumptions(&mut self, core_id: Option<i64>)
        requires
            old(self).no_touched(),
            old(self).trace_ok(),
            core_id matches Some(id) ==> live(old(self).steps(), id as int),
        ensures
            pushed_conclusion(final(self).steps(), old(self).steps()),
            proof_clauses(final(self).steps()) == proof_clauses(old(self).steps()),
            inputs_kept_from(final(self), old(self)),
            forall|id: int| live(old(self).steps(), id) ==> live(final(self).steps(), id),
            final(self).no_touched(),
            final(self).trace_ok(),
    {
        let ids: Vec<i64> = match core_id {
            Some(id) => vec![id],
            None => Vec::new(),
        };
        let ghost step = ProofStep::ConcludeUnsat { conclusion_type: ASSUMPTIONS, ids: ids@ };
        let ghost steps0 = self.proof.steps_view();
        proof {
            if let Some(id) = core_id {
                assert(ids@[0] == id);
                assert(untouched_clause(proof_touched(steps0), proof_clauses(steps0)[id - 1]));
            }
        }
        self.record_conclusion(Ghost(step));
        proof {
            lemma_push_step(steps0, step);
            lemma_live_push_conclusion(steps0, step);
        }
        if let Some(tracer) = &mut self.tracer {
            tracer.conclude_unsat(ASSUMPTIONS, &ids);
        }
    }

    pub(crate) fn conclude_unknown(&mut self, trail: &[i32])
        requires
            old(self).no_touched(),
            old(self).trace_ok(),
        ensures
            pushed_conclusion(final(self).steps(), old(self).steps()),
            proof_clauses(final(self).steps()) == proof_clauses(old(self).steps()),
            inputs_kept_from(final(self), old(self)),
            final(self).no_touched(),
            final(self).trace_ok(),
    {
        let ghost step = ProofStep::ConcludeUnknown;
        let ghost steps0 = self.proof.steps_view();
        self.record_conclusion(Ghost(step));
        proof { lemma_push_step(steps0, step); }
        if let Some(tracer) = &mut self.tracer {
            tracer.conclude_unknown(trail);
        }
    }
}

/// The literals `-v` or `v` for variables `1..model.len()`, by the value `model[v]`. Variables
/// past `i32::MAX` have no literal and are left out.
fn signed_lits(model: &[bool]) -> Vec<i32> {
    let mut lits: Vec<i32> = Vec::new();
    let mut var: usize = 1;
    while var < model.len() && var <= 0x7fff_ffff
        invariant
            1 <= var,
        decreases model.len() - var,
    {
        let lit = var as i32;
        lits.push(if model[var] { lit } else { -lit });
        var += 1;
    }
    lits
}

} // verus!

verus! {

/// `steps` is `steps0` with one more step, a conclusion.
pub(crate) open spec fn pushed_conclusion(steps: Seq<ProofStep>, steps0: Seq<ProofStep>) -> bool {
    &&& steps == steps0.push(steps.last())
    &&& is_conclusion(steps.last())
}

/// The original clauses and the late-input flag are unchanged since `rec0`.
pub(crate) open spec fn inputs_kept_from(rec: &ProofRecorder<'_>, rec0: &ProofRecorder<'_>) -> bool {
    &&& originals(rec.steps()) == originals(rec0.steps())
    &&& rec.late_inputs() == rec0.late_inputs()
}

impl<'a> ProofRecorder<'a> {
    /// The steps of the proof being recorded.
    pub(crate) closed spec fn steps(&self) -> Seq<ProofStep> {
        self.proof.steps_view()
    }

    /// Inputs were recorded after derived clauses.
    pub(crate) closed spec fn late_inputs(&self) -> bool {
        self.proof.late_inputs()
    }

    /// No equisatisfiable clause has been recorded, so no variable is touched. The solver records
    /// none.
    pub(crate) closed spec fn no_touched(&self) -> bool {
        forall|v: int| !proof_touched(self.proof.steps_view()).contains(v)
    }

    /// A connected tracer has been sent exactly the steps of the proof, and a step has been
    /// recorded exactly when the proof is not empty.
    pub(crate) closed spec fn trace_ok(&self) -> bool {
        &&& self.tracer matches Some(t) ==> t.received() == self.proof.steps_view()
        &&& self.recorded == (self.proof.steps_view().len() > 0)
    }
}

/// Recording a conclusion keeps every live clause live.
pub(crate) proof fn lemma_live_push_conclusion(steps: Seq<ProofStep>, step: ProofStep)
    requires
        is_conclusion(step),
    ensures
        forall|id: int| #[trigger] live(steps, id) ==> live(steps.push(step), id),
{
    lemma_push_step(steps, step);
    assert forall|id: int| #[trigger] live(steps, id) implies live(steps.push(step), id) by {
        lemma_is_deleted_push(steps, step, id);
    }
}

/// The input clauses sent up to `i` are a prefix of all the input clauses sent.
pub proof fn lemma_originals_take(r: Seq<ProofStep>, i: int)
    requires
        0 <= i <= r.len(),
    ensures
        originals(r.take(i)).len() <= originals(r).len(),
        forall|k: int| 0 <= k < originals(r.take(i)).len() ==>
            #[trigger] originals(r.take(i))[k] == originals(r)[k],
    decreases r.len() - i,
{
    if i == r.len() {
        assert(r.take(i) =~= r);
    } else {
        lemma_originals_take(r, i + 1);
        let q = r.take(i + 1);
        assert(q.drop_last() =~= r.take(i));
        assert forall|k: int| 0 <= k < originals(r.take(i)).len() implies
            #[trigger] originals(r.take(i))[k] == originals(q)[k] by {
            match q.last() {
                ProofStep::Original { .. } => {},
                _ => {},
            }
        }
    }
}

/// A model of all the input clauses sent is a model of those sent up to `i`.
proof fn lemma_originals_take_sat(r: Seq<ProofStep>, i: int, a: Assignment)
    requires
        0 <= i <= r.len(),
        formula_satisfied(a, originals(r)),
    ensures
        formula_satisfied(a, originals(r.take(i))),
{
    lemma_originals_take(r, i);
    let f = originals(r.take(i));
    let g = originals(r);
    assert forall|k: int| 0 <= k < f.len() implies clause_satisfied(a, #[trigger] f[k]) by {
        assert(f[k] == g[k]);
        assert(clause_satisfied(a, g[k]));
    }
}

/// A stream whose steps were each well formed when sent, and which was sent `conclude_unsat` of
/// type `CONFLICT`, refutes its input clauses: they have no model. A verified tracer can apply this
/// to its `received()`.
pub proof fn lemma_received_refutes(r: Seq<ProofStep>, i: int)
    requires
        proof_valid(r),
        0 <= i < r.len(),
        r[i] matches ProofStep::ConcludeUnsat { conclusion_type, .. } && conclusion_type == CONFLICT,
    ensures
        !is_satisfiable(originals(r)),
{
    let p = r.take(i);
    assert(step_valid(p, r[i]));
    lemma_proof_valid_take(r, i);
    lemma_proof_valid_extends(p);
    if let ProofStep::ConcludeUnsat { ids, .. } = r[i] {
        lemma_models_extend_refutes(originals(p), proof_clauses(p), proof_dead(p), proof_touched(p), ids[0] as int);
    }
    assert forall|a: Assignment| !formula_satisfied(a, originals(r)) by {
        if formula_satisfied(a, originals(r)) {
            lemma_originals_take_sat(r, i, a);
        }
    }
}

/// A stream whose steps were each well formed when sent, and which was sent
/// `conclude_unsat(ASSUMPTIONS, [id])`, gives the clause `id` as a consequence of its input
/// clauses: every model of them satisfies it. That clause is the negations of the failed
/// assumptions, so every model falsifies one of them. A verified tracer can apply this to its
/// `received()`.
pub proof fn lemma_received_core(r: Seq<ProofStep>, i: int)
    requires
        proof_valid(r),
        0 <= i < r.len(),
        r[i] matches ProofStep::ConcludeUnsat { conclusion_type, ids } && conclusion_type == ASSUMPTIONS && ids.len() == 1,
    ensures
        r[i] matches ProofStep::ConcludeUnsat { ids, .. } && {
            let c = proof_clauses(r.take(i))[ids[0] - 1];
            &&& 1 <= ids[0] <= proof_clauses(r.take(i)).len()
            &&& forall|a: Assignment| formula_satisfied(a, originals(r)) ==> #[trigger] clause_satisfied(a, c)
        },
{
    let p = r.take(i);
    assert(step_valid(p, r[i]));
    lemma_proof_valid_take(r, i);
    lemma_proof_valid_extends(p);
    if let ProofStep::ConcludeUnsat { ids, .. } = r[i] {
        let id = ids[0] as int;
        let c = proof_clauses(p)[id - 1];
        lemma_models_extend_clause(originals(p), proof_clauses(p), proof_dead(p), proof_touched(p), id);
        assert forall|a: Assignment| formula_satisfied(a, originals(r)) implies #[trigger] clause_satisfied(a, c) by {
            lemma_originals_take_sat(r, i, a);
        }
    }
}

} // verus!
