// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

use vstd::prelude::*;

verus! {

#[allow(unused_imports)]
use crate::specs::satisfiability::*;
#[allow(unused_imports)]
use crate::proof::equisat::*;
#[allow(unused_imports)]
use crate::specs::proof_semantics::*;
#[allow(unused_imports)]
use crate::proof::consistency::*;
#[allow(unused_imports)]
use crate::proof::extension::*;
#[allow(unused_imports)]
use crate::proof::rup::*;

/// One step of the proof. Clause IDs are implicit: clause `id` is the `id`-th clause added.
pub ghost enum ProofStep {
    /// An input clause.
    Original { clause: Clause },
    /// A clause derived by a proper LRUP step whose ants are `antecedents` (clause IDs).
    Add { clause: Clause, antecedents: Seq<i64> },
    /// A clause that keeps the live clauses satisfiable, justified by a witness.
    AddEquisat { clause: Clause, witness: Seq<int> },
    /// Clause `id` is deleted.
    Delete { id: i64 },
    /// The solve found a model; `model` is its literals.
    ConcludeSat { model: Seq<i32> },
    /// The solve found the clauses unsatisfiable (`conclusion_type` is `CONFLICT`), or unsatisfiable
    /// under the assumptions (`ASSUMPTIONS`); `ids` names the clause that shows it.
    ConcludeUnsat { conclusion_type: i32, ids: Seq<i64> },
    /// The solve stopped without an answer.
    ConcludeUnknown,
}

pub struct Proof {
    log: Ghost<Log>,
}

/// The data of a `Proof`, without its invariant, so methods can change it freely.
#[allow(dead_code)]
ghost struct Log {
    steps: Seq<ProofStep>,
    /// A derived clause has been recorded.
    derived: bool,
    /// An input clause was recorded after a derived one (incremental use).
    late: bool,
}

impl Log {
    spec fn wf(&self) -> bool {
        proof_wf(self.steps, self.derived, self.late)
    }
}

impl Proof {
    pub closed spec fn steps_view(&self) -> Seq<ProofStep> {
        self.log@.steps
    }

    /// An input clause arrived after a derived clause, so the proof no longer starts with the
    /// formula.
    pub closed spec fn late_inputs(&self) -> bool {
        self.log@.late
    }

    #[verifier::type_invariant]
    closed spec fn wf(&self) -> bool {
        self.log@.wf()
    }

    #[allow(clippy::new_without_default)]
    pub fn new() -> (proof: Proof)
        ensures
            proof.steps_view() == Seq::<ProofStep>::empty(),
            !proof.late_inputs(),
    {
        let ghost log = Log { steps: Seq::empty(), derived: false, late: false };
        proof {
            lemma_empty_proof();
            assert(Seq::<Clause>::empty().subrange(0, 0) =~= Seq::<Clause>::empty());
        }
        Proof { log: Ghost(log) }
    }

    /// Move the data out, leaving an empty proof.
    fn take(&mut self) -> (log: Ghost<Log>)
        ensures
            log@ == old(self).log@,
            log@.wf(),
    {
        let mut proof = Proof::new();
        core::mem::swap(self, &mut proof);
        proof { use_type_invariant(&proof); }
        proof.log
    }

    fn put(&mut self, log: Ghost<Log>)
        requires
            log@.wf(),
        ensures
            final(self).log@ == log@,
    {
        let mut proof = Proof { log };
        core::mem::swap(self, &mut proof);
    }

    /// Record an input clause. None of its variables may have been changed by an equisatisfiable
    /// step.
    pub fn add_original(&mut self, Ghost(c): Ghost<Clause>)
        requires
            step_valid(old(self).steps_view(), ProofStep::Original { clause: c }),
        ensures
            final(self).add_original_post(old(self), c),
    {
        let Ghost(log) = self.take();
        let ghost before = log.steps;
        let ghost after = Log {
            steps: before.push(ProofStep::Original { clause: c }),
            derived: log.derived,
            late: log.late || log.derived,
        };
        proof {
            lemma_push_step(before, ProofStep::Original { clause: c });
            lemma_proof_valid_push(before, ProofStep::Original { clause: c });
            let f = originals(before);
            let cl = proof_clauses(before);
            if !log.derived && !log.late {
                // only inputs so far, so the clauses are exactly the inputs
                assert(cl =~= f);
                assert(cl.push(c).subrange(0, f.push(c).len() as int) =~= cl.push(c));
            }
        }
        self.put(Ghost(after));
    }

    /// Record a clause derived from `antecedents`: a proper LRUP step against the clauses recorded
    /// so far, whose ants are all live clauses.
    pub fn add_derived_lrup(&mut self, Ghost(c): Ghost<Clause>, Ghost(antecedents): Ghost<Seq<i64>>)
        requires
            step_valid(old(self).steps_view(), ProofStep::Add { clause: c, antecedents }),
        ensures
            final(self).add_derived_lrup_post(old(self), c),
            final(self).steps_view() == old(self).steps_view().push(ProofStep::Add { clause: c, antecedents }),
    {
        let Ghost(log) = self.take();
        let ghost before = log.steps;
        let ghost after = Log {
            steps: before.push(ProofStep::Add { clause: c, antecedents }),
            derived: true,
            late: log.late,
        };
        proof {
            lemma_push_step(before, ProofStep::Add { clause: c, antecedents });
            lemma_proof_valid_push(before, ProofStep::Add { clause: c, antecedents });
            if !log.late {
                lemma_push_starts_with(originals(before), proof_clauses(before), c);
            }
        }
        self.put(Ghost(after));
    }

    /// Record a clause that keeps the live clauses equisatisfiable, justified by `witness`
    /// (`extension_ok`). The variables of the witness become touched.
    pub fn add_equisat(&mut self, Ghost(c): Ghost<Clause>, Ghost(w): Ghost<Seq<int>>)
        requires
            step_valid(old(self).steps_view(), ProofStep::AddEquisat { clause: c, witness: w }),
        ensures
            final(self).add_equisat_post(old(self), c, w),
    {
        let Ghost(log) = self.take();
        let ghost before = log.steps;
        let ghost after = Log {
            steps: before.push(ProofStep::AddEquisat { clause: c, witness: w }),
            derived: true,
            late: log.late,
        };
        proof {
            lemma_push_step(before, ProofStep::AddEquisat { clause: c, witness: w });
            lemma_proof_valid_push(before, ProofStep::AddEquisat { clause: c, witness: w });
            if !log.late {
                lemma_push_starts_with(originals(before), proof_clauses(before), c);
            }
        }
        self.put(Ghost(after));
    }

    /// Record that clause `id` was deleted.
    pub fn delete(&mut self, Ghost(id): Ghost<i64>)
        requires
            step_valid(old(self).steps_view(), ProofStep::Delete { id }),
        ensures
            final(self).delete_post(old(self), id),
    {
        let Ghost(log) = self.take();
        let ghost before = log.steps;
        let ghost after = Log {
            steps: before.push(ProofStep::Delete { id }),
            derived: log.derived,
            late: log.late,
        };
        proof {
            lemma_push_step(before, ProofStep::Delete { id });
            lemma_proof_valid_push(before, ProofStep::Delete { id });
        }
        self.put(Ghost(after));
    }

    /// Record a conclusion. It adds no clause.
    pub fn conclude(&mut self, Ghost(step): Ghost<ProofStep>)
        requires
            is_conclusion(step),
            step_valid(old(self).steps_view(), step),
        ensures
            final(self).steps_view() == old(self).steps_view().push(step),
            proof_clauses(final(self).steps_view()) == proof_clauses(old(self).steps_view()),
            originals(final(self).steps_view()) == originals(old(self).steps_view()),
            final(self).late_inputs() == old(self).late_inputs(),
    {
        let Ghost(log) = self.take();
        let ghost before = log.steps;
        let ghost after = Log { steps: before.push(step), derived: log.derived, late: log.late };
        proof {
            lemma_push_step(before, step);
            lemma_proof_valid_push(before, step);
        }
        self.put(Ghost(after));
    }

    /// The proof's invariant (`proof_wf`): every step was well formed when recorded, so every model
    /// of the inputs extends to a model of the live clauses, changing only touched variables; and
    /// unless inputs arrived late the clauses start with the inputs. Does no work; it only brings
    /// the invariant into scope for the caller.
    pub fn certify(&self)
        ensures
            proof_valid(self.steps_view()),
            !self.late_inputs() ==> starts_with(originals(self.steps_view()), proof_clauses(self.steps_view())),
            models_extend(
                originals(self.steps_view()),
                proof_clauses(self.steps_view()),
                proof_dead(self.steps_view()),
                proof_touched(self.steps_view()),
            ),
    {
        proof {
            use_type_invariant(self);
            lemma_proof_valid_extends(self.steps_view());
        }
    }
}

/// `steps` is `steps0` with one more step: an original clause `c` when `original`, else an
/// added clause `c`.
pub open spec fn pushed_clause(steps: Seq<ProofStep>, steps0: Seq<ProofStep>, c: Clause, original: bool) -> bool {
    &&& steps == steps0.push(steps.last())
    &&& if original { steps.last() is Original } else { steps.last() is Add }
    &&& clause_of(steps.last()) == c
}

impl Proof {
    /// What `add_original` guarantees, from `old`: one more step, the original clause `c`, which
    /// is also the next input and the next proof clause; the late-input flag is unchanged when
    /// no derived clause came before.
    pub open spec fn add_original_post(&self, old: &Proof, c: Clause) -> bool {
        &&& proof_clauses(self.steps_view()) == proof_clauses(old.steps_view()).push(c)
        &&& originals(self.steps_view()) == originals(old.steps_view()).push(c)
        &&& pushed_clause(self.steps_view(), old.steps_view(), c, true)
        &&& proof_clauses(old.steps_view()).len() == originals(old.steps_view()).len()
            ==> self.late_inputs() == old.late_inputs()
    }

    /// What `add_derived_lrup` guarantees, from `old`: one more step, the added clause `c`, which
    /// is the next proof clause; the inputs and the late-input flag are unchanged.
    pub open spec fn add_derived_lrup_post(&self, old: &Proof, c: Clause) -> bool {
        &&& proof_clauses(self.steps_view()) == proof_clauses(old.steps_view()).push(c)
        &&& originals(self.steps_view()) == originals(old.steps_view())
        &&& self.late_inputs() == old.late_inputs()
        &&& pushed_clause(self.steps_view(), old.steps_view(), c, false)
    }

    /// What `add_equisat` guarantees, from `old`: one more step, the clause `c` with the witness
    /// `w`, which is the next proof clause; the inputs and the late-input flag are unchanged.
    pub open spec fn add_equisat_post(&self, old: &Proof, c: Clause, w: Seq<int>) -> bool {
        &&& proof_clauses(self.steps_view()) == proof_clauses(old.steps_view()).push(c)
        &&& originals(self.steps_view()) == originals(old.steps_view())
        &&& self.late_inputs() == old.late_inputs()
        &&& self.steps_view() == old.steps_view().push(ProofStep::AddEquisat { clause: c, witness: w })
    }

    /// What `delete` guarantees, from `old`: one more step, the deletion of `id`, with the proof
    /// clauses, the inputs and the late-input flag unchanged.
    pub open spec fn delete_post(&self, old: &Proof, id: i64) -> bool {
        &&& proof_clauses(self.steps_view()) == proof_clauses(old.steps_view())
        &&& originals(self.steps_view()) == originals(old.steps_view())
        &&& self.late_inputs() == old.late_inputs()
        &&& self.steps_view() == old.steps_view().push(ProofStep::Delete { id })
    }
}

} // verus!

impl Default for Proof {
    fn default() -> Self {
        Self::new()
    }
}
