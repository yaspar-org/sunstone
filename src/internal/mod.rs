// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

pub(crate) mod add_clause;
pub(crate) mod analyze;
pub(crate) mod assignment;
pub(crate) mod assume;
pub(crate) mod clausedb;
pub(crate) mod decide;
pub(crate) mod dimacs;
pub(crate) mod external_propagate;
pub(crate) mod heap;
pub(crate) mod incremental;
pub(crate) mod msort;
pub(crate) mod propagate;
pub(crate) mod reduce;
pub(crate) mod search;
pub(crate) mod watch;

pub use dimacs::{DimacsError, parse_dimacs};
pub use search::{
    BOUNDED_CONFLICT_BUDGET, run_cdcl_search, run_cdcl_search_recording,
    run_cdcl_search_with_budget, run_cdcl_search_with_budget_and_tracer,
    run_cdcl_search_with_tracer,
};

use crate::proof_log::Proof;
pub use crate::specs::protocol::SearchState;
use crate::stats::Stats;
use crate::tracer::ProofRecorder;
use assignment::Assignment;
use clausedb::ClauseDb;
use heap::VarOrder;
use incremental::IncrementalState;
use search::Schedule;
pub(crate) use watch::Watch;

verus! {
/// Encode literal `l` (nonzero i32) as an array index: var*2 + sign bit.
#[inline]
pub(crate) fn lit_index(l: i32) -> (i: usize)
    requires
        l > i32::MIN,
    ensures
        i as int == lit_index_spec(l as int),
{
    let v = l.unsigned_abs() as usize;
    proof { lemma_lit_index_bits(v); }
    (v << 1) | (l < 0) as usize
}

/// Reason for an assignment: a decision, or the clause index that forced it.
#[derive(Clone, Copy)]
pub(crate) enum Reason {
    Decision,
    Clause(usize),
}
} // verus!

verus! {
pub enum CdclOutcome {
    /// Model indexed by variable (index 0 unused); `model[v]` is v's value.
    Sat(Vec<bool>),
    /// The formula was refuted; contains the recorded proof.
    Unsat(Proof),
    /// Search budget exhausted; no claim.
    Unknown,
}

pub(crate) struct Internal {
    /// Clause database (arena-backed): original, learned and external clauses,
    /// in the order added.
    pub clauses: ClauseDb,
    /// Next globally unique proof ID; retained across incremental solves.
    pub next_clause_id: i64,
    pub num_vars: usize,
    /// Literal values, decision levels, reasons and the trail.
    pub assignment: Assignment,
    /// Watch lists: watches[lit_index(l)] holds clauses watching l, each with a
    /// cached blocking literal.
    pub watches: Vec<Vec<Watch>>,
    /// VSIDS activity per variable and the bump increment.
    pub activity: Vec<f64>,
    pub bump: f64,
    /// Variable-selection max-heap keyed by activity.
    pub order: VarOrder,
    /// Saved polarity per variable (phase saving).
    pub phase: Vec<bool>,
    /// Whether each variable is used: it occurs in a clause or an assumption, or is observed.
    /// Only used variables are decided.
    pub used: Vec<bool>,
    /// Counters and runtimes for this solver, cumulative over its solves.
    pub stats: Stats,
    /// Bookkeeping for when to do restarts, learned clause reduction
    pub schedule: Schedule,
    /// Variable-indexed generation stamps ("seen" marks), O(1) reset per pass.
    pub seen_stamp: Vec<u32>,
    pub seen_gen: u32,
    /// Clause that conflicted during root propagation while adding; `run`
    /// turns it into a refutation.
    pub root_conflict: Option<usize>,
    /// Indices of the learned clauses that haven't been deleted, in the order they were learned.
    pub learned: Vec<usize>,
    /// Propagation cursor: `trail[..propagated]` has been propagated.
    pub propagated: usize,
    /// Assumptions, failed core, and external-propagator bookkeeping.
    pub incremental: IncrementalState,
    /// The IPASIR-UP state inside `SOLVING` (ghost).
    pub search_state: Ghost<SearchState>,
}
} // verus!

verus! {
impl Internal {
    pub(crate) fn new(formula: &[Vec<i32>], recorder: &mut ProofRecorder<'_>) -> (s: Internal)
        requires
            new_pre(formula@, old(recorder)),
        ensures
            s.new_post(formula@, final(recorder)),
            s.used_set() == formula_vars(view(formula@)),
            formula@.len() == 0 ==> trail_view(&s.assignment) == Seq::<int>::empty(),
            formula@.len() == 0 ==> final(recorder).steps() == old(recorder).steps(),
            s.incremental.failed_core@.len() == 0,
            s.observed_used(),
            s.observed_set() == ISet::<int>::empty(),
    {
        let mut num_vars = 0usize;
        let mut num_lits = 0usize;
        for c in it: formula
            invariant
                num_vars < 0x8000_0000,
                well_formed(view(formula@)),
        {
            num_lits = num_lits.wrapping_add(c.len());
            let ghost i = it.index();
            proof { assert(view(formula@)[i] == view_clause(c@)); }
            for &l in it2: c
                invariant
                    count_vars_inv(formula@, i, c@, num_vars as int),
            {
                proof { lemma_input_lit(formula@, i, c@, it2.index() as int, l); }
                num_vars = num_vars.max(l.unsigned_abs() as usize);
            }
        }
        let mut s = Internal::empty(num_vars, formula.len(), num_lits);
        proof {
            lemma_nothing_recorded(formula@);
            assert(s.used_set() =~= formula_vars(view(formula@.subrange(0, 0))));
        }
        for c in it: formula
            invariant
                s.new_loop_inv(formula@, recorder, it.index() as int),
                s.used_set() == formula_vars(view(formula@.subrange(0, it.index() as int))),
                formula@.len() == 0 ==> trail_view(&s.assignment) == Seq::<int>::empty(),
                formula@.len() == 0 ==> recorder.steps() == old(recorder).steps(),
                s.incremental.failed_core@.len() == 0,
                s.observed_used(),
                s.observed_set() == ISet::<int>::empty(),
        {
            let ghost i = it.index();
            proof { lemma_input_clause(formula@, i, c@); }
            s.add_clause(c, recorder);
            proof {
                assert(c@ == formula@[i]@);
                lemma_lit_vars_view(c@);
                lemma_formula_vars_push(formula@, i);
            }
        }
        proof { assert(formula@.subrange(0, formula@.len() as int) =~= formula@); }
        s
    }

    /// Empty solver sized for `num_vars`; clauses installed via `add_clause`.
    fn empty(num_vars: usize, num_clauses: usize, num_lits: usize) -> (s: Internal)
        requires
            num_vars < 0x8000_0000,
        ensures
            s.empty_post(num_vars as int),
            s.observed_used(),
            s.observed_set() == ISet::<int>::empty(),
    {
        proof { lemma_shl1((num_vars + 1) as usize); }
        let s = Internal {
            clauses: ClauseDb::with_capacity(num_clauses.wrapping_mul(2), num_lits.wrapping_mul(2)),
            next_clause_id: 1,
            num_vars,
            assignment: Assignment::new(num_vars),
            watches: vec![Vec::new(); (num_vars + 1) << 1],
            activity: vec![0.0; num_vars + 1],
            bump: 1.0,
            order: VarOrder::new(num_vars),
            phase: vec![true; num_vars + 1],
            used: vec![false; num_vars + 1],
            stats: Stats::new(),
            schedule: Schedule::new(),
            seen_stamp: vec![0; num_vars + 1],
            seen_gen: 0,
            root_conflict: None,
            learned: Vec::new(),
            propagated: 0,
            incremental: IncrementalState::new(num_vars),
            search_state: Ghost(SearchState::Bcp),
        };
        proof {
            s.lemma_inv_empty();
            lemma_empty_complete(watch_lists(s.watches@), trail_levels(&s.assignment));
        }
        s
    }

    #[verifier::loop_isolation(false)]
    pub(crate) fn init_variables(&mut self, new_max_var: usize)
        requires
            old(self).cdcl_invariant(),
            new_max_var < 0x8000_0000,
        ensures
            final(self).init_variables_post(old(self), new_max_var as int),
            final(self).incremental.assumptions == old(self).incremental.assumptions,
            final(self).incremental.failed_core == old(self).incremental.failed_core,
            old(self).watches_complete() ==> final(self).watches_complete(),
            final(self).notif_kept(old(self)),
            final(self).observed_grew(old(self)),
            final(self).observed_set() == old(self).observed_set(),
    {
        if new_max_var <= self.num_vars {
            proof { external_propagate::lemma_notif_refl(self); }
            return;
        }
        let ghost pre_grow = *self;
        let size = new_max_var + 1;
        proof {
            lemma_shl1(size);
            lemma_decision_heap_slots(&self.order, self.num_vars + 1);
        }
        self.assignment.grow_to(new_max_var);
        self.watches.resize(size << 1, Vec::new());
        self.activity.resize(size, 0.0);
        self.phase.resize(size, true);
        self.used.resize(size, false);
        self.seen_stamp.resize(size, 0);
        self.incremental.grow_to(new_max_var);
        proof { assert(self.observed_set() =~= pre_grow.observed_set()); }
        self.order.embiggen(new_max_var);
        let ghost after_grow = *self;
        for var in self.num_vars + 1..=new_max_var
            invariant
                self.decision_heap_fill_inv(&after_grow, &pre_grow, size as int),
                forall|u: int| #[trigger] in_decision_heap(&after_grow.order, u) ==> in_decision_heap(&self.order, u),
                forall|u: int| pre_grow.num_vars < u < var ==> #[trigger] in_decision_heap(&self.order, u),
        {
            proof { lemma_decision_heap_slots(&self.order, size as int); }
            let ghost o_pre = self.order;
            self.order.insert(var, &self.activity);
            proof { lemma_heap_filled(&after_grow.order, &o_pre, &self.order, pre_grow.num_vars as int, var as int); }
        }
        self.num_vars = new_max_var;
        proof {
            lemma_used_grown(&pre_grow, self);
            lemma_init_decision_heap(&pre_grow, &after_grow, self);
            lemma_init_variables(&pre_grow, self);
            if pre_grow.watches_complete() {
                lemma_init_complete(&pre_grow, self);
            }
            pre_grow.lemma_notif_vars(self);
            assert(self.observed_set() =~= pre_grow.observed_set());
        }
    }

    /// Mark `var` used, and put it in the decision heap when it is not assigned.
    pub(crate) fn mark_used(&mut self, var: usize)
        requires
            old(self).cdcl_invariant(),
            1 <= var <= old(self).num_vars,
        ensures
            final(self).cdcl_invariant(),
            *final(self) == (Internal { used: final(self).used, order: final(self).order, ..*old(self) }),
            final(self).used_set() == old(self).used_set().insert(var as int),
            forall|v: int| #[trigger] old(self).is_used(v) ==> final(self).is_used(v),
            final(self).preserved_from(old(self)),
            old(self).watches_complete() ==> final(self).watches_complete(),
    {
        proof { lemma_decision_heap_slots(&self.order, self.num_vars + 1); }
        if self.used[var] {
            proof {
                self.lemma_preserved_refl();
                assert(self.used_set() =~= old(self).used_set().insert(var as int));
            }
            return;
        }
        self.used.set(var, true);
        if self.assignment.var_unset(var) {
            self.order.insert(var, &self.activity);
        }
        proof { old(self).lemma_marked_used(self, var as int); }
    }

    /// Value of `lit` outside the solver: `lit`, `-lit`, or 0 if unassigned or
    /// out of range (or not a literal).
    pub(crate) fn val(&self, lit: i32) -> (r: i32)
        requires
            self.parts_ok(),
        ensures
            trail_view(&self.assignment).contains(lit as int) && lit != 0 ==> r == lit,
            trail_view(&self.assignment).contains(-(lit as int)) && lit != 0 && lit != i32::MIN ==> r == -lit,
            !trail_view(&self.assignment).contains(lit as int) && !trail_view(&self.assignment).contains(-(lit as int)) ==> r == 0,
    {
        proof { lemma_asg_facts(&self.assignment); }
        if lit == 0 || lit == i32::MIN || lit.unsigned_abs() as usize > self.num_vars {
            proof { self.lemma_lit_out_of_range(lit as int); }
            return 0;
        }
        match self.assignment.value(lit) {
            1 => lit,
            -1 => {
                proof { self.lemma_not_both(lit as int); }
                -lit
            },
            _ => 0,
        }
    }

    /// Whether `lit` is a literal whose variable was assigned by a decision.
    pub(crate) fn is_decision(&self, lit: i32) -> (r: bool)
        requires
            self.parts_ok(),
        ensures
            r <==> lit != 0 && lit != i32::MIN
                && on_trail(&self.assignment, abs_lit(lit as int))
                && level_view(&self.assignment, abs_lit(lit as int)) > 0
                && reason_view(&self.assignment, abs_lit(lit as int)) is Decision,
    {
        proof { lemma_asg_facts(&self.assignment); }
        if lit == 0 || lit == i32::MIN || lit.unsigned_abs() as usize > self.num_vars {
            proof { self.lemma_lit_out_of_range(lit as int); }
            return false;
        }
        let var = lit.unsigned_abs() as usize;
        if self.assignment.var_unset(var) || self.assignment.level_of(var) == 0 {
            return false;
        }
        match self.assignment.reason_of(var) {
            Reason::Decision => true,
            Reason::Clause(_) => false,
        }
    }

    /// Assign `lit` true, saving its polarity for phase saving.
    pub(crate) fn assign(&mut self, lit: i32, reason: Reason)
        requires
            old(self).assign_pre(lit as int, reason),
        ensures
            final(self).assigned_from(old(self), lit as int),
            old(self).unassigned_in_decision_heap_except(abs_lit(lit as int)) ==> final(self).unassigned_in_decision_heap(),
            final(self).assumptions_placed_kept(old(self)),
            trail_levels(&final(self).assignment).last() == cur_level_view(&old(self).assignment),
    {
        self.phase[lit.unsigned_abs() as usize] = lit > 0;
        self.assignment.assign(lit, reason);
        proof { old(self).lemma_assigned(self, lit as int, reason); }
    }

    /// Assign lit implied by clause ci. It gets assigned at the max level of all the other literals
    /// in ci (because of chronological backtracking this may be less than the current level).
    #[verifier::loop_isolation(false)]
    pub(crate) fn assign_lit_as_implied_by(&mut self, lit: i32, ci: usize)
        requires
            old(self).implied_pre(lit as int, ci as int),
        ensures
            final(self).used == old(self).used,
            final(self).assigned_from(old(self), lit as int),
            old(self).unassigned_in_decision_heap_except(abs_lit(lit as int)) ==> final(self).unassigned_in_decision_heap(),
            final(self).assumptions_placed_kept(old(self)),
            trail_levels(&final(self).assignment).last() == 0 || exists|m: int|
                #[trigger] db_view(&old(self).clauses)[ci as int].lits.contains(m) && m != lit
                && level_view(&old(self).assignment, abs_lit(m)) == trail_levels(&final(self).assignment).last(),
    {
        debug_check_unassigned(&self.assignment, lit);
        proof { lemma_asg_facts(&self.assignment); }
        let mut level = 0;
        for k in 0..self.clauses.clause_len(ci)
            invariant
                self.implied_level_inv(old(self), lit as int, ci as int, k as int, level as int),
        {
            let other = self.clauses.lit(ci, k);
            proof { old(self).lemma_clause_lit(ci as int, k as int); }
            if other != lit {
                debug_check_false(&self.assignment, other, ci, lit);
                proof { old(self).lemma_other_level(lit as int, ci as int, other as int); }
                level = level.max(self.assignment.level_of(other.unsigned_abs() as usize));
            }
        }
        self.phase[lit.unsigned_abs() as usize] = lit > 0;
        self.assignment.assign_at_level(lit, level, Reason::Clause(ci));
        proof { old(self).lemma_implied_assigned(self, lit as int, ci, level as int); }
    }

    /// Allocate a proof clause ID that is never reused, including across
    /// incremental solve calls.
    pub(crate) fn fresh_clause_id(&mut self) -> (id: i64)
        ensures
            final(self).clause_id_taken_from(old(self), id as int),
    {
        let id = self.next_clause_id;
        let next = self.next_clause_id.checked_add(1);
        if next.is_none() {
            crate::specs::standard_library::die("exhausted proof clause IDs");
        }
        self.next_clause_id = next.unwrap();
        id
    }

    /// Watch the first two literals of clause `ci`, and track it if it was learned.
    pub(crate) fn watch_clause(&mut self, ci: usize, clause: &[i32], learned: bool)
        requires
            old(self).watch_clause_pre(ci as int, clause@),
            learned ==> db_view(&old(self).clauses)[ci as int].learned,
        ensures
            final(self).used == old(self).used,
            final(self).watched_from(old(self)),
            final(self).incremental == old(self).incremental,
            final(self).propagated == old(self).propagated,
            final(self).watches@.len() == old(self).watches@.len(),
            forall|x: int, c: int| 2 <= x < final(self).watches@.len() ==>
                #[trigger] watch_count(watch_lists(final(self).watches@)[x], c)
                    == watch_count(watch_lists(old(self).watches@)[x], c)
                    + if c == ci && clause@.len() >= 2 { occ2(view_clause(clause@), lit_of_index(x)) } else { 0 },
    {
        if clause.len() >= 2 {
            let l0 = clause[0];
            let l1 = clause[1];
            let binary = clause.len() == 2;
            proof { old(self).lemma_watchable(ci as int); }
            let w0 = Watch::new(l1, ci, binary);
            let w1 = Watch::new(l0, ci, binary);
            let ghost pre_first_push = self.watches@;
            self.watches[lit_index(l0)].push(w0);
            let ghost pre_second_push = self.watches@;
            self.watches[lit_index(l1)].push(w1);
            proof {
                old(self).lemma_watched_new(pre_first_push, pre_second_push, self.watches@, ci as int, w0, w1);
                lemma_watched_counts(pre_first_push, pre_second_push, self.watches@, ci as int, view_clause(clause@), w0, w1);
            }
        }
        if learned {
            count_learned(&mut self.stats);
            self.learned.push(ci);
        }
    }
}
} // verus!

/// Count one learned clause.
pub(crate) fn count_learned(stats: &mut Stats) {
    stats.learned_clauses += 1;
}

/// Debug builds check that an implied literal is unassigned.
fn debug_check_unassigned(assignment: &Assignment, lit: i32) {
    debug_assert_eq!(assignment.value(lit), 0, "implied literal already assigned");
}

/// Debug builds check that `other`, a literal of the clause `ci` implying `lit`, is false.
fn debug_check_false(assignment: &Assignment, other: i32, ci: usize, lit: i32) {
    debug_assert!(
        assignment.value(other) < 0,
        "clause {ci} has a non-false literal besides {lit}"
    );
}

use vstd::prelude::*;

verus! {
#[allow(unused_imports)]
use crate::proof::consistency::*;
#[allow(unused_imports)]
use crate::proof::equisat::*;
#[allow(unused_imports)]
use crate::specs::proof_semantics::*;
#[allow(unused_imports)]
use crate::specs::satisfiability::*;
#[allow(unused_imports)]
use crate::proof_log::ProofStep;
#[allow(unused_imports)]
use clausedb::*;
#[allow(unused_imports)]
use assignment::*;
#[allow(unused_imports)]
use crate::proof::closure::*;
#[allow(unused_imports)]
use crate::proof::refutation::*;
#[allow(unused_imports)]
use crate::proof::trail::*;
#[allow(unused_imports)]
use heap::*;
#[allow(unused_imports)]
use watch::*;

/// `l` is a literal of the solver's variables (`1..=num_vars`) that can be negated.
pub(crate) open spec fn lit_ok(l: int, num_vars: int) -> bool {
    &&& l != 0
    &&& i32::MIN < l <= i32::MAX
    &&& abs_lit(l) <= num_vars
}

/// Every clause literal is a literal of the solver's variables.
pub(crate) open spec fn clauses_in_range(db: Seq<ClauseEntry>, num_vars: int) -> bool {
    forall|ci: int, m: int| 0 <= ci < db.len() && #[trigger] db[ci].lits.contains(m) ==> lit_ok(m, num_vars)
}

impl Internal {
    /// Everything the search keeps true, apart from the trail invariant and the watches:
    /// the clause DB and assignment are well formed, the per-variable arrays have a slot for each
    /// variable, clause literals are in range, the seen stamps are at most the generation, the
    /// decision heap is well formed, and learned clause indices name learned clauses.
    pub(crate) open spec fn parts_ok(&self) -> bool {
        let n = self.num_vars as int + 1;
        let db = db_view(&self.clauses);
        &&& db_wf(&self.clauses)
        &&& asg_wf(&self.assignment)
        &&& num_vars_view(&self.assignment) == n
        &&& clauses_in_range(db, self.num_vars as int)
        &&& self.watches@.len() == 2 * n
        &&& self.activity@.len() == n
        &&& self.phase@.len() == n
        &&& self.used@.len() == n
        &&& self.vars_used()
        &&& self.seen_stamp@.len() == n
        &&& self.incremental.observed@.len() == n
        &&& forall|v: int| 0 <= v < n ==> self.seen_stamp@[v] <= self.seen_gen
        &&& decision_heap_wf(&self.order, n)
        &&& forall|k: int| 0 <= k < self.learned@.len() ==>
            #[trigger] self.learned@[k] < db.len() && db[self.learned@[k] as int].learned
    }

    /// Variable `v` is used: it occurs in a clause or an assumption, or is observed.
    pub(crate) open spec fn is_used(&self, v: int) -> bool {
        0 <= v < self.used@.len() && self.used@[v]
    }

    /// The used variables.
    pub(crate) open spec fn used_set(&self) -> ISet<int> {
        ISet::new(|v: int| 1 <= v && self.is_used(v))
    }

    /// Every literal of a clause and every literal on the trail is of a used variable.
    pub(crate) open spec fn vars_used(&self) -> bool {
        let db = db_view(&self.clauses);
        let t = trail_view(&self.assignment);
        &&& forall|ci: int, m: int| 0 <= ci < db.len() && #[trigger] db[ci].lits.contains(m) ==> self.is_used(abs_lit(m))
        &&& forall|j: int| 0 <= j < t.len() ==> self.is_used(abs_lit(#[trigger] t[j]))
    }

    /// The trail invariant, with level starts `ls`.
    pub(crate) open spec fn trail_inv_with(&self, ls: Seq<int>) -> bool {
        let a = &self.assignment;
        trail_inv(trail_view(a), trail_reasons(a), trail_levels(a), ls, db_view(&self.clauses))
    }

    /// The search invariant: as `cdcl_invariant_without_heap`, and every unassigned variable is in
    /// the decision heap.
    pub(crate) open spec fn cdcl_invariant(&self) -> bool {
        &&& self.cdcl_invariant_without_heap()
        &&& self.unassigned_in_decision_heap()
    }

    /// The parts, the trail invariant and the watches: the search invariant except the decision
    /// heap, which a decision breaks until it is placed.
    pub(crate) open spec fn cdcl_invariant_without_heap(&self) -> bool {
        &&& self.parts_ok()
        &&& self.trail_inv_with(level_start_view(&self.assignment))
        &&& watches_ok(watch_lists(self.watches@), db_view(&self.clauses))
    }

    /// Every unassigned variable other than `x` is in the decision heap.
    pub(crate) open spec fn unassigned_in_decision_heap_except(&self, x: int) -> bool {
        forall|v: int| 1 <= v <= self.num_vars && v != x && self.is_used(v) && !on_trail(&self.assignment, v)
            ==> #[trigger] in_decision_heap(&self.order, v)
    }

    /// Every unassigned variable is in the decision heap.
    pub(crate) open spec fn unassigned_in_decision_heap(&self) -> bool {
        self.unassigned_in_decision_heap_except(0)
    }

    /// The assumptions `a` before `next_assumption` are on the trail, assumption `i` at a level
    /// up to `i + 1`, and until every assumption is placed, the current level is at most
    /// `next_assumption`.
    pub(crate) open spec fn assumptions_placed(&self, a: Seq<i32>) -> bool {
        let na = self.incremental.next_assumption as int;
        let t = trail_view(&self.assignment);
        let lv = trail_levels(&self.assignment);
        &&& na <= a.len()
        &&& na == a.len() || cur_level_view(&self.assignment) <= na
        &&& forall|i: int| 0 <= i < na ==> #[trigger] assumption_placed_at(t, lv, a[i] as int, i)
    }

    /// Every list of assumptions placed in `old` is placed here.
    pub(crate) open spec fn assumptions_placed_kept(&self, old: &Internal) -> bool {
        forall|a: Seq<i32>| #[trigger] old.assumptions_placed(a) ==> self.assumptions_placed(a)
    }

    /// The watches are complete (`watch_complete`) for the trail and the propagation cursor.
    pub(crate) open spec fn watches_complete(&self) -> bool {
        let a = &self.assignment;
        watch_complete(
            watch_lists(self.watches@),
            db_view(&self.clauses),
            trail_view(a),
            trail_levels(a),
            level_start_view(a),
            self.propagated as int,
        )
    }

    /// Without a root conflict, the watches are complete.
    pub(crate) open spec fn watches_complete_unless_refuted(&self) -> bool {
        self.root_conflict is None ==> self.watches_complete()
    }

    /// Propagation has reached the end of the trail.
    pub(crate) open spec fn propagated_to_trail_end(&self) -> bool {
        self.propagated == trail_view(&self.assignment).len()
    }

    /// Clause `c` is neither watched nor the reason of a trail position, so deleting it changes
    /// nothing the search relies on.
    pub(crate) open spec fn unused(&self, c: int) -> bool {
        &&& unwatched(watch_lists(self.watches@), c)
        &&& forall|i: int| 0 <= i < trail_reasons(&self.assignment).len() ==> #[trigger] trail_reasons(&self.assignment)[i] != c
    }

    /// Clause `ci` would propagate `lit`: it is live, it contains `lit`, and every other literal is
    /// false.
    pub(crate) open spec fn implied_by(&self, lit: int, ci: int) -> bool {
        let db = db_view(&self.clauses);
        &&& 0 <= ci < db.len()
        &&& !db[ci].deleted
        &&& db[ci].lits.contains(lit)
        &&& forall|m: int| #[trigger] db[ci].lits.contains(m) && m != lit ==>
            trail_view(&self.assignment).contains(-m)
    }

    /// Only the assignment and the saved phases differ from `old`.
    pub(crate) open spec fn same_except_trail(&self, old: &Internal) -> bool {
        &&& self.clauses == old.clauses
        &&& self.watches == old.watches
        &&& self.next_clause_id == old.next_clause_id
        &&& self.num_vars == old.num_vars
        &&& self.learned == old.learned
        &&& self.seen_stamp == old.seen_stamp
        &&& self.seen_gen == old.seen_gen
        &&& self.root_conflict == old.root_conflict
        &&& self.used == old.used
        &&& self.order == old.order
        &&& self.activity == old.activity
        &&& self.propagated == old.propagated
        &&& self.incremental == old.incremental
        &&& self.search_state == old.search_state
    }

    /// The trail, its levels and reasons, and the level starts are those of `old`.
    /// At the current level of `old`, the trail, the propagation cursor and the next assumption are
    /// those of `old`.
    pub(crate) open spec fn same_trail_unless_backjumped(&self, old: &Internal) -> bool {
        cur_level_view(&self.assignment) == cur_level_view(&old.assignment) ==> {
            &&& self.same_trail(old)
            &&& self.propagated == old.propagated
            &&& self.incremental.next_assumption == old.incremental.next_assumption
        }
    }

    pub(crate) open spec fn same_trail(&self, old: &Internal) -> bool {
        &&& trail_view(&self.assignment) == trail_view(&old.assignment)
        &&& trail_levels(&self.assignment) == trail_levels(&old.assignment)
        &&& trail_reasons(&self.assignment) == trail_reasons(&old.assignment)
        &&& level_start_view(&self.assignment) == level_start_view(&old.assignment)
    }
}

/// Literal `l` is on the trail `t` at a level (`lv`) up to `i + 1`.
pub(crate) open spec fn assumption_placed_at(t: Seq<int>, lv: Seq<int>, l: int, i: int) -> bool {
    exists|k: int| 0 <= k < t.len() && #[trigger] t[k] == l && lv[k] <= i + 1
}

/// The variables of the literals `lits`.
pub(crate) open spec fn lit_vars(lits: Seq<i32>) -> ISet<int> {
    ISet::new(|v: int| exists|k: int| 0 <= k < lits.len() && abs_lit(lits[k] as int) == v)
}

impl Internal {
    /// The clause DB is consistent with the proof `rec` is recording, and the next clause ID is
    /// the next proof clause's.
    pub(crate) open spec fn proof_consistent(&self, rec: &ProofRecorder<'_>) -> bool {
        &&& db_wf(&self.clauses)
        &&& consistent(db_view(&self.clauses), rec.steps())
        &&& self.next_clause_id as int == proof_clauses(rec.steps()).len() + 1
        &&& rec.no_touched()
        &&& rec.trace_ok()
    }

    /// The trail is well formed: it is sound against the clause DB (literals nonzero, variables
    /// distinct, each position a decision or a propagation whose reason is unit by earlier
    /// positions), every trail variable has a slot in the assignment, literals can be negated, a
    /// decision comes before every other position of its level, and the trail fits a `u32`.
    pub(crate) open spec fn trail_ok(&self) -> bool {
        let trail = trail_view(&self.assignment);
        let reasons = trail_reasons(&self.assignment);
        let levels = trail_levels(&self.assignment);
        &&& trail_sound(trail, reasons, db_view(&self.clauses))
        &&& trail.len() <= u32::MAX
        &&& forall|j: int| 0 <= j < trail.len() ==> {
            &&& abs_lit(#[trigger] trail[j]) < num_vars_view(&self.assignment)
            &&& i32::MIN < trail[j]
        }
        &&& forall|i: int, j: int| 0 <= i < trail.len() && 0 <= j < trail.len()
            && #[trigger] reasons[i] == -1 && #[trigger] levels[j] == levels[i] ==> i <= j
    }
}

// The named conditions of the functions above, and the lemmas their bodies call.

/// Counting the variables of clause `i` (`c`) of the well-formed `formula`: the count
/// `num_vars` fits a solver variable.
#[verifier::inline]
pub(crate) open spec fn count_vars_inv(formula: Seq<Vec<i32>>, i: int, c: Seq<i32>, num_vars: int) -> bool {
    &&& num_vars < 0x8000_0000
    &&& well_formed(view(formula))
    &&& view(formula)[i] == view_clause(c)
    &&& 0 <= i < formula.len()
}

/// `new`'s precondition: no literal is 0 or `i32::MIN`, nothing is recorded yet, no variable is
/// touched, and a connected tracer has been sent the proof.
pub(crate) open spec fn new_pre(f: Seq<Vec<i32>>, rec: &ProofRecorder<'_>) -> bool {
    &&& well_formed(view(f))
    &&& rec.steps() == Seq::<ProofStep>::empty()
    &&& !rec.late_inputs()
    &&& rec.no_touched()
    &&& rec.trace_ok()
}

/// Vector `vs1` is `vs0` with `w` appended to list `x`.
pub(crate) open spec fn pushed_watch(vs0: Seq<Vec<Watch>>, vs1: Seq<Vec<Watch>>, x: int, w: Watch) -> bool {
    &&& 0 <= x < vs0.len()
    &&& vs1.len() == vs0.len()
    &&& vs1[x]@ == vs0[x]@.push(w)
    &&& forall|z: int| 0 <= z < vs0.len() && z != x ==> vs1[z] == vs0[z]
}

impl Internal {
    /// `new`'s promise: the invariant holds, the clause DB is consistent with the proof, the proof's
    /// inputs are exactly `f`, none came late, and the solver is at the root.
    pub(crate) open spec fn new_post(&self, f: Seq<Vec<i32>>, rec: &ProofRecorder<'_>) -> bool {
        &&& self.cdcl_invariant()
        &&& self.watches_complete_unless_refuted()
        &&& self.proof_consistent(rec)
        &&& originals(rec.steps()) == view(f)
        &&& !rec.late_inputs()
        &&& self.at_root()
        &&& self.incremental.assumptions@.len() == 0
    }

    /// While `new` adds input clause `i`: as `new_post` for the first `i` clauses, with nothing
    /// derived yet (as many proof clauses as inputs).
    #[verifier::inline]
    pub(crate) open spec fn new_loop_inv(&self, f: Seq<Vec<i32>>, rec: &ProofRecorder<'_>, i: int) -> bool {
        &&& self.cdcl_invariant()
        &&& self.watches_complete_unless_refuted()
        &&& self.proof_consistent(rec)
        &&& self.at_root()
        &&& well_formed(view(f))
        &&& originals(rec.steps()) == view(f.subrange(0, i))
        &&& proof_clauses(rec.steps()).len() == originals(rec.steps()).len()
        &&& !rec.late_inputs()
        &&& self.incremental.assumptions@.len() == 0
    }

    /// `empty`'s promise: the invariant holds for `n` variables, with no clauses, an empty trail at
    /// the root, the first clause ID next, and no root conflict.
    pub(crate) open spec fn empty_post(&self, n: int) -> bool {
        &&& self.cdcl_invariant()
        &&& self.watches_complete()
        &&& self.num_vars == n
        &&& db_view(&self.clauses) == Seq::<ClauseEntry>::empty()
        &&& trail_view(&self.assignment) == Seq::<int>::empty()
        &&& level_start_view(&self.assignment) == Seq::<int>::empty()
        &&& cur_level_view(&self.assignment) == 0
        &&& self.next_clause_id == 1
        &&& self.root_conflict is None
        &&& self.incremental.assumptions@.len() == 0
        &&& self.incremental.failed_core@.len() == 0
        &&& forall|v: int| !#[trigger] self.is_used(v)
    }

    /// `init_variables`'s promise: the invariant holds for at least `m` variables, and the clause
    /// DB, the trail, the next ID and the root conflict are those of `old`.
    pub(crate) open spec fn init_variables_post(&self, old: &Internal, m: int) -> bool {
        &&& self.cdcl_invariant()
        &&& self.num_vars == if m <= old.num_vars { old.num_vars as int } else { m }
        &&& self.clauses == old.clauses
        &&& self.same_trail(old)
        &&& self.next_clause_id == old.next_clause_id
        &&& self.root_conflict == old.root_conflict
        &&& self.used_set() == old.used_set()
        &&& forall|v: int| #[trigger] self.is_used(v) == old.is_used(v)
        &&& self.search_state == old.search_state
        &&& self.incremental.next_assumption == old.incremental.next_assumption
        &&& self.propagated == old.propagated
        &&& old.watches_complete() ==> self.watches_complete()
    }

    /// While `init_variables` inserts the new variables into the decision heap: only the decision
    /// heap changed since `s1`, and it stays well formed for `size` slots.
    #[verifier::inline]
    pub(crate) open spec fn decision_heap_fill_inv(&self, s1: &Internal, s0: &Internal, size: int) -> bool {
        &&& decision_heap_wf(&self.order, size)
        &&& *self == (Internal { order: self.order, ..*s1 })
        &&& s1.activity@.len() == size
        &&& s1.num_vars == s0.num_vars
    }

    /// `assign`'s precondition: `lit` is an unassigned literal of the solver's variables, and
    /// - for a decision, its level was just opened (its start is the trail length) and the trail
    ///   invariant holds for the levels before it;
    /// - for a propagation, the trail invariant holds and the reason clause implies `lit`.
    pub(crate) open spec fn assign_pre(&self, lit: int, reason: Reason) -> bool {
        &&& self.parts_ok()
        &&& lit_ok(lit, self.num_vars as int)
        &&& self.is_used(abs_lit(lit))
        &&& !on_trail(&self.assignment, abs_lit(lit))
        &&& match reason {
            Reason::Decision => {
                let ls = level_start_view(&self.assignment);
                &&& ls.len() >= 1
                &&& ls.last() == trail_view(&self.assignment).len()
                &&& self.trail_inv_with(ls.drop_last())
            },
            Reason::Clause(ci) => {
                &&& self.trail_inv_with(level_start_view(&self.assignment))
                &&& self.implied_by(lit, ci as int)
            },
        }
    }

    /// `assign_lit_as_implied_by`'s precondition: the trail invariant holds, and clause `ci`
    /// implies the unassigned literal `lit` of the solver's variables.
    pub(crate) open spec fn implied_pre(&self, lit: int, ci: int) -> bool {
        &&& self.parts_ok()
        &&& self.trail_inv_with(level_start_view(&self.assignment))
        &&& lit_ok(lit, self.num_vars as int)
        &&& !on_trail(&self.assignment, abs_lit(lit))
        &&& self.implied_by(lit, ci)
    }

    /// Both assigning functions' promise: `lit` was appended to the trail, the parts and the trail
    /// invariant hold, the level starts are unchanged, and only the assignment and the phases
    /// differ from `old`.
    pub(crate) open spec fn assigned_from(&self, old: &Internal, lit: int) -> bool {
        &&& self.parts_ok()
        &&& self.trail_inv_with(level_start_view(&self.assignment))
        &&& self.same_except_trail(old)
        &&& trail_view(&self.assignment) == trail_view(&old.assignment).push(lit)
        &&& trail_levels(&self.assignment) == trail_levels(&old.assignment).push(trail_levels(&self.assignment).last())
        &&& level_start_view(&self.assignment) == level_start_view(&old.assignment)
    }

    /// While `assign_lit_as_implied_by` computes the level: nothing changed since `s0`, the level so
    /// far is at most the current one, and it is at least the level of every other literal among
    /// the first `k` of clause `ci`.
    #[verifier::inline]
    pub(crate) open spec fn implied_level_inv(&self, s0: &Internal, lit: int, ci: int, k: int, level: int) -> bool {
        let lits = db_view(&self.clauses)[ci].lits;
        &&& *self == *s0
        &&& level <= cur_level_view(&self.assignment)
        &&& forall|t: int| 0 <= t < k && lits[t] != lit ==>
            level_view(&self.assignment, abs_lit(#[trigger] lits[t])) <= level
        &&& level == 0 || exists|t: int| 0 <= t < k && lits[t] != lit
            && level_view(&self.assignment, abs_lit(#[trigger] lits[t])) == level
    }

    /// `fresh_clause_id`'s promise: `id` was the next ID, the counter moved past it, and nothing
    /// else changed.
    pub(crate) open spec fn clause_id_taken_from(&self, old: &Internal, id: int) -> bool {
        &&& id == old.next_clause_id
        &&& self.next_clause_id == id + 1
        &&& *self == (Internal { next_clause_id: self.next_clause_id, ..*old })
    }

    /// `watch_clause`'s precondition: the invariant holds, clause `ci` of the DB has the literals
    /// `clause`, and no watch names it yet.
    pub(crate) open spec fn watch_clause_pre(&self, ci: int, clause: Seq<i32>) -> bool {
        &&& self.cdcl_invariant()
        &&& 0 <= ci < db_view(&self.clauses).len()
        &&& !db_view(&self.clauses)[ci].deleted
        &&& db_view(&self.clauses)[ci].lits == view_clause(clause)
        &&& forall|x: int, p: int| 0 <= x < self.watches@.len() && 0 <= p < self.watches@[x]@.len()
            ==> (#[trigger] self.watches@[x]@[p]).spec_clause() < ci
    }

    /// `watch_clause`'s promise: the invariant holds, and the clause DB, the assignment, the next
    /// ID, the variables and the root conflict are those of `old`.
    pub(crate) open spec fn watched_from(&self, old: &Internal) -> bool {
        &&& self.cdcl_invariant()
        &&& self.clauses == old.clauses
        &&& self.assignment == old.assignment
        &&& self.next_clause_id == old.next_clause_id
        &&& self.num_vars == old.num_vars
        &&& self.root_conflict == old.root_conflict
        &&& self.search_state == old.search_state
    }
}

#[allow(unsafe_code)]
pub(crate) assume_specification[ count_learned ](stats: &mut Stats);

#[allow(unsafe_code)]
pub(crate) assume_specification[ debug_check_unassigned ](assignment: &Assignment, lit: i32);

#[allow(unsafe_code)]
pub(crate) assume_specification[ debug_check_false ](assignment: &Assignment, other: i32, ci: usize, lit: i32);
} // verus!

verus! {
/// The array index of literal `l`: twice its variable, plus one if negative.
pub(crate) open spec fn lit_index_spec(l: int) -> int {
    2 * crate::specs::satisfiability::abs_lit(l) + if l < 0 { 1int } else { 0int }
}
} // verus!

// Lemmas for this file are in `src/proof/internal/mod.rs`.
#[allow(unused_imports)]
pub(crate) use crate::proof::internal::*;
