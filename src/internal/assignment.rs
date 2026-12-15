// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! The assignment: literal values, decision levels, reasons and the trail.

use super::heap::VarOrder;
use super::{Reason, lit_index};

verus! {

/// Where a variable sits in the implication graph. Only meaningful while the
/// variable is assigned: freeing a variable clears its values and leaves these
/// fields behind.
#[derive(Clone, Copy)]
struct Var {
    /// Decision level at which the variable was assigned.
    level: u32,
    /// What forced it: a decision, or the clause that propagated it.
    reason: Reason,
}

const UNASSIGNED: Var = Var {
    level: 0,
    reason: Reason::Decision,
};

/// The current partial assignment.
///
/// `vals` is literal-indexed and stores both halves of every variable, so a
/// variable's two literals always carry opposite entries. `vars` is
/// variable-indexed. `trail` lists assigned literals in assignment order, and
/// `level_start[d]` is the trail index where decision level `d + 1` began, so
/// the number of open levels is the current decision level.
pub(crate) struct Assignment {
    /// Literal-indexed truth: +1 true, -1 false, 0 unset.
    vals: Vec<i8>,
    /// Implication-graph position per variable.
    vars: Vec<Var>,
    /// Assignment trail in assignment order.
    trail: Vec<i32>,
    /// Trail index where each decision level began.
    level_start: Vec<usize>,
}

impl Assignment {
    pub(crate) fn new(num_vars: usize) -> (a: Assignment)
        requires
            num_vars < 0x8000_0000,
        ensures
            a.new_post(num_vars as int),
    {
        let size = num_vars + 1;
        proof {
            assert((size << 1usize) == size * 2) by (bit_vector)
                requires size <= 0x8000_0000usize;
        }
        let a = Assignment {
            vals: vec![0i8; size << 1],
            vars: vec![UNASSIGNED; size],
            trail: Vec::with_capacity(num_vars + 1),
            level_start: Vec::new(),
        };
        proof { assert(trail_view(&a) =~= Seq::<int>::empty()); }
        a
    }

    /// Make room for variables up to and including `num_vars`.
    pub(crate) fn grow_to(&mut self, num_vars: usize)
        requires
            old(self).grow_to_pre(num_vars as int),
        ensures
            final(self).grow_to_post(old(self), num_vars as int),
    {
        let size = num_vars + 1;
        proof {
            assert((size << 1usize) == size * 2) by (bit_vector)
                requires size <= 0x8000_0000usize;
        }
        let ghost pre_grow = *self;
        self.vals.resize(size << 1, 0);
        self.vars.resize(size, UNASSIGNED);
        proof { lemma_grow_wf(&pre_grow, self); }
    }

    /// Literal truth: +1 true, -1 false, 0 unset.
    #[inline]
    pub(crate) fn value(&self, lit: i32) -> (r: i8)
        requires
            self.known_lit(lit as int),
        ensures
            self.value_post(lit as int, r),
    {
        proof { lemma_value(self, lit as int); }
        self.vals[lit_index(lit)]
    }

    /// Whether `var` is currently unassigned.
    #[inline]
    pub(crate) fn var_unset(&self, var: usize) -> (r: bool)
        requires
            asg_wf(self),
            1 <= var < num_vars_view(self),
        ensures
            r <==> !on_trail(self, var as int),
    {
        proof { lemma_var_slot(self, var); }
        self.vals[var << 1] == 0
    }

    /// Value of `var` for the model, defaulting unassigned variables to false.
    #[inline]
    pub(crate) fn var_value(&self, var: usize) -> (r: bool)
        requires
            asg_wf(self),
            var < num_vars_view(self),
        ensures
            1 <= var ==> (r <==> trail_view(self).contains(var as int)),
    {
        proof { lemma_var_slot(self, var); }
        self.vals[var << 1] > 0
    }

    /// Decision level at which `var` was assigned.
    #[inline]
    pub(crate) fn level_of(&self, var: usize) -> (l: u32)
        requires
            (var as int) < num_vars_view(self),
        ensures
            l as int == level_view(self, var as int),
    {
        self.vars[var].level
    }

    /// What forced `var`: a decision, or the clause it was propagated from.
    #[inline]
    pub(crate) fn reason_of(&self, var: usize) -> (r: Reason)
        requires
            (var as int) < num_vars_view(self),
        ensures
            r == reason_view(self, var as int),
    {
        self.vars[var].reason
    }

    /// The current decision level; 0 is the root.
    #[inline]
    pub(crate) fn cur_level(&self) -> (l: u32)
        ensures
            l as int == cur_level_view(self),
    {
        self.level_start.len() as u32
    }

    #[inline]
    pub(crate) fn trail(&self) -> (t: &[i32])
        ensures
            view_clause(t@) == trail_view(self),
    {
        &self.trail
    }

    #[inline]
    pub(crate) fn trail_len(&self) -> (n: usize)
        ensures
            n == trail_view(self).len(),
    {
        self.trail.len()
    }

    /// Where the current decision level began on the trail. Requires a level above the root.
    #[inline]
    pub(crate) fn current_level_start(&self) -> (s: usize)
        requires
            cur_level_view(self) > 0,
        ensures
            s as int == level_start_view(self).last(),
    {
        self.level_start[self.level_start.len() - 1]
    }

    /// Open a decision level starting at the current trail position.
    pub(crate) fn open_level(&mut self)
        requires
            asg_wf(old(self)),
            cur_level_view(old(self)) < u32::MAX,
        ensures
            final(self).open_level_post(old(self)),
    {
        self.level_start.push(self.trail.len());
        proof { lemma_open_level_wf(old(self), self); }
    }

    /// Assign `lit` true at the current decision level.
    pub(crate) fn assign(&mut self, lit: i32, reason: Reason)
        requires
            old(self).assign_pre(lit as int),
        ensures
            asg_wf(final(self)),
            assigned(old(self), final(self), lit as int, cur_level_view(old(self)), reason),
    {
        self.assign_at_level(lit, self.cur_level(), reason);
    }

    pub(crate) fn assign_at_level(&mut self, lit: i32, level: u32, reason: Reason)
        requires
            old(self).assign_pre(lit as int),
            level as int <= cur_level_view(old(self)),
        ensures
            asg_wf(final(self)),
            assigned(old(self), final(self), lit as int, level as int, reason),
    {
        let var = lit.unsigned_abs() as usize;
        let ghost pre_assign = *self;
        self.vals.set(lit_index(lit), 1);
        self.vals.set(lit_index(-lit), -1);
        self.vars.set(var, Var { level, reason });
        self.trail.push(lit);
        proof { lemma_assign_wf(&pre_assign, self, lit as int, level as int, reason); }
    }

    /// Keep `var` assigned but move it to level 0, with `reason`. Its trail position stays.
    pub(crate) fn move_to_level_0_with_reason(&mut self, var: usize, reason: Reason)
        requires
            asg_wf(old(self)),
            var < num_vars_view(old(self)),
        ensures
            final(self).moved_to_root(old(self), var as int, reason),
    {
        self.vars.set(var, Var { level: 0, reason });
        proof { lemma_moved_keeps_assignment_wf(old(self), self, var as int); }
    }

    /// Backtrack to new_level. Calls `order.insert(x, activity)` for each x assigned at some level
    /// > new_level.
    ///
    /// The trail might be somewhat out of order, e.g. there could be a literal with level=0 sitting
    /// among the "level 4" part of the trail. In this case we just move these to the end of the trail.
    /// They don't really get unassigned but the idea is that we are thinking of these as "newly assigned."
    /// The value that gets returned tells you where these "newly assigned" literals start, if there
    /// are any (if not, you just get the last index + 1).
    pub(crate) fn backtrack(&mut self, new_level: u32, order: &mut VarOrder, activity: &[f64]) -> (start: usize)
        requires
            old(self).backtrack_pre(old(order), activity@),
        ensures
            final(self).backtrack_post(old(self), final(order), new_level as int, start as int),
            forall|u: int| #[trigger] in_decision_heap(old(order), u) ==> in_decision_heap(final(order), u),
            forall|j: int| 0 <= j < trail_view(old(self)).len() && #[trigger] trail_levels(old(self))[j] > new_level ==>
                in_decision_heap(final(order), abs_lit(trail_view(old(self))[j])),
    {
        if self.cur_level() <= new_level {
            proof { lemma_no_backtrack(self, new_level as int); }
            return self.trail.len();
        }
        let ghost pre_backtrack = *self;
        let start_of_undone_levels = self.level_start[new_level as usize];
        self.level_start.truncate(new_level as usize);
        let mut end_of_reassigned = start_of_undone_levels;
        let ghost mut src: Seq<int> = Seq::new(start_of_undone_levels as nat, |i: int| i);
        let n = self.trail.len();
        proof { lemma_backtrack_start(&pre_backtrack, self, new_level as int, src); }
        for index_in_trail in start_of_undone_levels..n
            invariant
                backtrack_inv(&pre_backtrack, self, new_level as int, start_of_undone_levels as int,
                    index_in_trail as int, end_of_reassigned as int, src),
                n == pre_backtrack.trail@.len(),
                decision_heap_wf(order, num_vars_view(&pre_backtrack)),
                activity@.len() >= num_vars_view(&pre_backtrack),
                forall|u: int| #[trigger] in_decision_heap(old(order), u) ==> in_decision_heap(order, u),
                forall|j: int| start_of_undone_levels <= j < index_in_trail && !kept_at(&pre_backtrack, new_level as int, j) ==>
                    in_decision_heap(order, abs_lit(#[trigger] pre_backtrack.trail@[j] as int)),
        {
            let ghost pre_step = *self;
            proof { lemma_backtrack_read(&pre_backtrack, self, new_level as int, start_of_undone_levels as int, index_in_trail as int, end_of_reassigned as int, src); }
            let lit = self.trail[index_in_trail];
            let var = lit.unsigned_abs() as usize;
            if self.vars[var].level <= new_level {
                self.trail.set(end_of_reassigned, lit);
                end_of_reassigned += 1;
                proof {
                    lemma_backtrack_keep(&pre_backtrack, &pre_step, self, new_level as int, start_of_undone_levels as int,
                        index_in_trail as int, (end_of_reassigned - 1) as int, src);
                    src = src.push(index_in_trail as int);
                }
            } else {
                self.vals.set(lit_index(lit), 0);
                self.vals.set(lit_index(-lit), 0);
                proof { lemma_decision_heap_slots(order, num_vars_view(&pre_backtrack)); }
                let ghost o_pre = *order;
                order.insert(var, activity);
                proof {
                    assert(var as int == abs_lit(pre_backtrack.trail@[index_in_trail as int] as int));
                    assert(!kept_at(&pre_backtrack, new_level as int, index_in_trail as int));
                    lemma_backtrack_drop(&pre_backtrack, &pre_step, self, new_level as int, start_of_undone_levels as int,
                        index_in_trail as int, end_of_reassigned as int, src);
                }
            }
        }
        let ghost pre_truncate = *self;
        self.trail.truncate(end_of_reassigned);
        proof {
            lemma_backtrack_end(&pre_backtrack, &pre_truncate, self, new_level as int, start_of_undone_levels as int,
                end_of_reassigned as int, src);
            lemma_dropped_in_decision_heap(&pre_backtrack, order, new_level as int, start_of_undone_levels as int);
        }
        start_of_undone_levels
    }
}

} // verus!

use vstd::prelude::*;

verus! {

#[allow(unused_imports)]
use crate::proof::refutation::*;
#[allow(unused_imports)]
use super::heap::*;
#[allow(unused_imports)]
use crate::proof::consistency::*;
#[allow(unused_imports)]
use crate::proof::trail::*;
#[allow(unused_imports)]
use crate::specs::satisfiability::*;
#[allow(unused_imports)]
use crate::specs::protocol::*;
#[allow(unused_imports)]
use crate::proof::protocol::*;

/// The trail, as literals, in assignment order.
pub(crate) closed spec fn trail_view(a: &Assignment) -> Seq<int> {
    view_clause(a.trail@)
}

/// How many variables have a slot (variables are `0..num_vars_view`).
pub(crate) closed spec fn num_vars_view(a: &Assignment) -> int {
    a.vars@.len() as int
}

/// What forced variable `var`.
pub(crate) closed spec fn reason_view(a: &Assignment, var: int) -> Reason {
    a.vars@[var].reason
}

/// The decision level at which variable `var` was assigned.
pub(crate) closed spec fn level_view(a: &Assignment, var: int) -> int {
    a.vars@[var].level as int
}

/// The current decision level.
pub(crate) closed spec fn cur_level_view(a: &Assignment) -> int {
    (a.level_start@.len() as u32) as int
}

/// Where each decision level begins on the trail.
pub(crate) closed spec fn level_start_view(a: &Assignment) -> Seq<int> {
    a.level_start@.map_values(|x: usize| x as int)
}

/// Equal level starts give equal current levels.
pub(crate) proof fn lemma_cur_level_of_starts(a: &Assignment, b: &Assignment)
    requires
        level_start_view(a) == level_start_view(b),
    ensures
        cur_level_view(a) == cur_level_view(b),
{
    assert(level_start_view(a).len() == a.level_start@.len());
    assert(level_start_view(b).len() == b.level_start@.len());
}

/// Variable `v` is assigned: some trail literal is `v` or `-v`.
pub(crate) closed spec fn on_trail(a: &Assignment, v: int) -> bool {
    exists|j: int| 0 <= j < a.trail@.len() && abs_lit(#[trigger] a.trail@[j] as int) == v
}

/// Two assignments with the same trail assign the same variables.
pub(crate) proof fn lemma_on_trail_same(a: &Assignment, b: &Assignment, v: int)
    requires
        trail_view(a) == trail_view(b),
    ensures
        on_trail(a, v) == on_trail(b, v),
{
    assert(trail_view(a).len() == a.trail@.len() && trail_view(b).len() == b.trail@.len());
    if on_trail(a, v) {
        let j = choose|j: int| 0 <= j < a.trail@.len() && abs_lit(a.trail@[j] as int) == v;
        assert(trail_view(a)[j] == a.trail@[j] as int && trail_view(b)[j] == b.trail@[j] as int);
    }
    if on_trail(b, v) {
        let j = choose|j: int| 0 <= j < b.trail@.len() && abs_lit(b.trail@[j] as int) == v;
        assert(trail_view(a)[j] == a.trail@[j] as int && trail_view(b)[j] == b.trail@[j] as int);
    }
}

/// A backjump assigns no variable.
pub(crate) proof fn lemma_backjump_shrank(a0: &Assignment, a1: &Assignment, nl: int, v: int)
    requires
        backjumped(a0, a1, nl),
        on_trail(a1, v),
    ensures
        on_trail(a0, v),
{
    let j = choose|j: int| 0 <= j < a1.trail@.len() && abs_lit(a1.trail@[j] as int) == v;
    assert(trail_view(a1).len() == a1.trail@.len() && trail_view(a1)[j] == a1.trail@[j] as int);
    assert(trail_view(a0).contains(trail_view(a1)[j]));
    let k = choose|k: int| 0 <= k < trail_view(a0).len() && trail_view(a0)[k] == trail_view(a1)[j];
    assert(trail_view(a0).len() == a0.trail@.len() && trail_view(a0)[k] == a0.trail@[k] as int);
}

/// The assignment's own invariant:
/// - every variable has two value slots, and there are at most 2^31 variables;
/// - trail literals are nonzero, in range, and on distinct variables;
/// - a trail literal is true and its negation false; unassigned variables have both slots 0;
/// - level starts are increasing and inside the trail, there are at most `u32::MAX` levels;
/// - every trail literal's level is at most the current level, and literals before the start of
///   level `d + 1` have level at most `d`.
pub(crate) closed spec fn asg_wf(a: &Assignment) -> bool {
    let t = a.trail@;
    let n = a.vars@.len();
    let ls = a.level_start@;
    &&& n <= 0x8000_0000
    &&& a.vals@.len() == 2 * n
    &&& ls.len() <= u32::MAX
    &&& forall|j: int| 0 <= j < t.len() ==> {
        &&& #[trigger] t[j] != 0
        &&& t[j] > i32::MIN
        &&& abs_lit(t[j] as int) < n
        &&& a.vals@[super::lit_index_spec(t[j] as int)] == 1
        &&& a.vals@[super::lit_index_spec(-(t[j] as int))] == -1
        &&& a.vars@[abs_lit(t[j] as int)].level <= ls.len()
    }
    &&& forall|i: int, j: int| 0 <= i < t.len() && 0 <= j < t.len() && i != j ==>
        abs_lit(#[trigger] t[i] as int) != abs_lit(#[trigger] t[j] as int)
    &&& forall|v: int| 0 <= v < n && !on_trail(a, v) ==>
        #[trigger] a.vals@[2 * v] == 0 && a.vals@[2 * v + 1] == 0
    &&& forall|d: int| 0 <= d < ls.len() ==> #[trigger] ls[d] <= t.len()
    &&& forall|d: int, e: int| 0 <= d < e < ls.len() ==> #[trigger] ls[d] <= #[trigger] ls[e]
    &&& forall|d: int, j: int| #![trigger ls[d], t[j]] 0 <= d < ls.len() && 0 <= j < ls[d] ==>
        a.vars@[abs_lit(t[j] as int)].level <= d
}

/// `a1` is `a0` with `lit` assigned at `level` for `reason`.
pub(crate) open spec fn assigned(a0: &Assignment, a1: &Assignment, lit: int, level: int, reason: Reason) -> bool {
    &&& trail_view(a1) == trail_view(a0).push(lit)
    &&& num_vars_view(a1) == num_vars_view(a0)
    &&& cur_level_view(a1) == cur_level_view(a0)
    &&& level_start_view(a1) == level_start_view(a0)
    &&& level_view(a1, abs_lit(lit)) == level
    &&& reason_view(a1, abs_lit(lit)) == reason
    &&& forall|v: int| 0 <= v < num_vars_view(a0) && v != abs_lit(lit) ==>
        level_view(a1, v) == level_view(a0, v) && reason_view(a1, v) == reason_view(a0, v)
}

/// `new` is the subsequence of `old` at the increasing positions `src`, which are exactly the
/// positions with `keep`; the first `start` positions are all kept, in place.
pub(crate) open spec fn kept_positions(
    old: Seq<int>,
    new: Seq<int>,
    src: Seq<int>,
    levels: Seq<int>,
    nl: int,
    start: int,
) -> bool {
    &&& src.len() == new.len()
    &&& 0 <= start <= new.len()
    &&& forall|i: int| 0 <= i < new.len() ==> 0 <= #[trigger] src[i] < old.len() && new[i] == old[src[i]]
    &&& forall|i: int, k: int| 0 <= i < k < src.len() ==> #[trigger] src[i] < #[trigger] src[k]
    &&& forall|i: int| 0 <= i < start ==> #[trigger] src[i] == i
    &&& forall|j: int| 0 <= j < old.len() ==> (#[trigger] levels[j] <= nl <==> exists|i: int| 0 <= i < src.len() && #[trigger] src[i] == j)
}

impl Assignment {
    /// What `Assignment::new` guarantees: a well-formed, empty assignment for variables up to
    /// `num_vars`, at the root.
    pub(crate) open spec fn new_post(&self, num_vars: int) -> bool {
        &&& asg_wf(self)
        &&& trail_view(self) == Seq::<int>::empty()
        &&& num_vars_view(self) == num_vars + 1
        &&& cur_level_view(self) == 0
    }

    /// What `grow_to` needs: a well-formed assignment, and a variable count that fits and does
    /// not shrink.
    pub(crate) open spec fn grow_to_pre(&self, num_vars: int) -> bool {
        &&& asg_wf(self)
        &&& num_vars < 0x8000_0000
        &&& num_vars + 1 >= num_vars_view(self)
    }

    /// What `grow_to` guarantees, from `old`: a well-formed assignment for variables up to
    /// `num_vars`, with the same trail, levels and reasons.
    pub(crate) open spec fn grow_to_post(&self, old: &Assignment, num_vars: int) -> bool {
        &&& asg_wf(self)
        &&& trail_view(self) == trail_view(old)
        &&& level_start_view(self) == level_start_view(old)
        &&& num_vars_view(self) == num_vars + 1
        &&& cur_level_view(self) == cur_level_view(old)
        &&& self.vars_kept_from(old)
    }

    /// Every variable of `old` keeps its level and reason.
    pub(crate) open spec fn vars_kept_from(&self, old: &Assignment) -> bool {
        forall|v: int| 0 <= v < num_vars_view(old) ==>
            level_view(self, v) == level_view(old, v) && reason_view(self, v) == reason_view(old, v)
    }

    /// The assignment is well formed and `lit` is a literal of one of its variables.
    pub(crate) open spec fn known_lit(&self, lit: int) -> bool {
        &&& asg_wf(self)
        &&& lit != 0
        &&& lit > i32::MIN
        &&& abs_lit(lit) < num_vars_view(self)
    }

    /// What `value` guarantees: `r` is `1` when `lit` is on the trail, `-1` when its negation is,
    /// and `0` otherwise.
    pub(crate) open spec fn value_post(&self, lit: int, r: i8) -> bool {
        &&& r == 1 <==> trail_view(self).contains(lit)
        &&& r == -1 <==> trail_view(self).contains(-lit)
        &&& r == 0 || r == 1 || r == -1
    }

    /// What `open_level` guarantees, from `old`: the same trail and variables, and a new level
    /// that starts at the end of the trail.
    pub(crate) open spec fn open_level_post(&self, old: &Assignment) -> bool {
        &&& asg_wf(self)
        &&& trail_view(self) == trail_view(old)
        &&& num_vars_view(self) == num_vars_view(old)
        &&& cur_level_view(self) == cur_level_view(old) + 1
        &&& level_start_view(self) == level_start_view(old).push(trail_view(old).len() as int)
        &&& self.vars_kept_from(old)
    }

    /// What the `assign` functions need: `lit` is a known literal whose variable is unassigned.
    pub(crate) open spec fn assign_pre(&self, lit: int) -> bool {
        &&& self.known_lit(lit)
        &&& !on_trail(self, abs_lit(lit))
    }

    /// What `backtrack` needs: a well-formed assignment, a decision heap for its variables, and
    /// an activity per variable.
    pub(crate) open spec fn backtrack_pre(&self, order: &VarOrder, activity: Seq<f64>) -> bool {
        &&& asg_wf(self)
        &&& decision_heap_wf(order, num_vars_view(self))
        &&& activity.len() >= num_vars_view(self)
    }

    /// What `backtrack` guarantees, from `old`: a well-formed assignment and decision heap, and
    /// the trail backtracked to `new_level` with the kept literals from `start` on.
    pub(crate) open spec fn backtrack_post(&self, old: &Assignment, order: &VarOrder, new_level: int, start: int) -> bool {
        &&& asg_wf(self)
        &&& decision_heap_wf(order, num_vars_view(old))
        &&& backtracked(old, self, new_level, start)
    }
}

/// `a1` is `a0` backtracked to `new_level`: when that is below the current level, the levels above
/// it are closed and the trail keeps exactly the literals at levels up to it; the variables' levels
/// and reasons are unchanged. `start` is where the closed levels began.
pub(crate) open spec fn backtracked(a0: &Assignment, a1: &Assignment, new_level: int, start: int) -> bool {
    &&& num_vars_view(a1) == num_vars_view(a0)
    &&& forall|v: int| 0 <= v < num_vars_view(a0) ==>
        level_view(a1, v) == level_view(a0, v) && reason_view(a1, v) == reason_view(a0, v)
    &&& if cur_level_view(a0) <= new_level {
        &&& trail_view(a1) == trail_view(a0)
        &&& level_start_view(a1) == level_start_view(a0)
        &&& start == trail_view(a0).len()
    } else {
        &&& 0 <= new_level < level_start_view(a0).len()
        &&& level_start_view(a1) == level_start_view(a0).subrange(0, new_level)
        &&& cur_level_view(a1) == new_level
        &&& start == level_start_view(a0)[new_level]
        &&& exists|src: Seq<int>| #[trigger] kept_positions(
            trail_view(a0),
            trail_view(a1),
            src,
            trail_levels(a0),
            new_level,
            start,
        )
    }
}

impl Assignment {
    /// What `move_to_level_0_with_reason` guarantees, from `old`: a well-formed assignment with the
    /// same trail and levels, where `var` is now at level 0 with `reason` and every other variable
    /// is unchanged.
    pub(crate) open spec fn moved_to_root(&self, old: &Assignment, var: int, reason: Reason) -> bool {
        &&& asg_wf(self)
        &&& trail_view(self) == trail_view(old)
        &&& level_start_view(self) == level_start_view(old)
        &&& cur_level_view(self) == cur_level_view(old)
        &&& num_vars_view(self) == num_vars_view(old)
        &&& level_view(self, var) == 0
        &&& reason_view(self, var) == reason
        &&& forall|v: int| 0 <= v < num_vars_view(old) && v != var ==>
            level_view(self, v) == level_view(old, v) && reason_view(self, v) == reason_view(old, v)
    }
}

/// Moving variable `var` to level 0 keeps the assignment well formed.
proof fn lemma_moved_keeps_assignment_wf(a0: &Assignment, a1: &Assignment, var: int)
    requires
        asg_wf(a0),
        0 <= var < a0.vars@.len(),
        a1.trail == a0.trail,
        a1.vals == a0.vals,
        a1.level_start == a0.level_start,
        a1.vars@ == a0.vars@.update(var, a1.vars@[var]),
        a1.vars@[var].level == 0,
    ensures
        asg_wf(a1),
{
    assert forall|v: int| 0 <= v < a1.vars@.len() implies on_trail(a1, v) == on_trail(a0, v) by {}
}

/// The decision level of each trail position.
pub(crate) open spec fn trail_levels(a: &Assignment) -> Seq<int> {
    Seq::new(trail_view(a).len(), |i: int| level_view(a, abs_lit(trail_view(a)[i])))
}

/// The clause DB index of a reason, or -1 for a decision.
pub(crate) open spec fn reason_index(r: Reason) -> int {
    match r {
        Reason::Clause(ci) => ci as int,
        Reason::Decision => -1,
    }
}

/// The clause DB index of each trail position's reason.
pub(crate) open spec fn trail_reasons(a: &Assignment) -> Seq<int> {
    Seq::new(
        trail_view(a).len(),
        |i: int| reason_index(reason_view(a, abs_lit(trail_view(a)[i]))),
    )
}

/// Trail literals are `i32` values.
pub(crate) proof fn lemma_trail_i32(a: &Assignment)
    ensures
        forall|j: int| 0 <= j < trail_view(a).len() ==>
            i32::MIN <= #[trigger] trail_view(a)[j] <= i32::MAX,
{
}

/// The assignment facts other modules use: trail literals are nonzero, in range, on distinct
/// variables, at levels up to the current one, and there are at most 2^31 variables.
pub(crate) proof fn lemma_asg_facts(a: &Assignment)
    requires
        asg_wf(a),
    ensures
        num_vars_view(a) <= 0x8000_0000,
        cur_level_view(a) == level_start_view(a).len(),
        forall|j: int| 0 <= j < trail_view(a).len() ==> {
            &&& #[trigger] trail_view(a)[j] != 0
            &&& i32::MIN < trail_view(a)[j] <= i32::MAX
            &&& abs_lit(trail_view(a)[j]) < num_vars_view(a)
            &&& level_view(a, abs_lit(trail_view(a)[j])) <= cur_level_view(a)
        },
        forall|i: int, j: int| 0 <= i < trail_view(a).len() && 0 <= j < trail_view(a).len() && i != j ==>
            abs_lit(#[trigger] trail_view(a)[i]) != abs_lit(#[trigger] trail_view(a)[j]),
        forall|v: int| on_trail(a, v) <==>
            exists|j: int| 0 <= j < trail_view(a).len() && abs_lit(#[trigger] trail_view(a)[j]) == v,
        forall|d: int| 0 <= d < level_start_view(a).len() ==>
            0 <= #[trigger] level_start_view(a)[d] <= trail_view(a).len(),
{
    assert forall|v: int| on_trail(a, v) <==>
        exists|j: int| 0 <= j < trail_view(a).len() && abs_lit(#[trigger] trail_view(a)[j]) == v by {
        if on_trail(a, v) {
            let j = choose|j: int| 0 <= j < a.trail@.len() && abs_lit(#[trigger] a.trail@[j] as int) == v;
            assert(trail_view(a)[j] == a.trail@[j] as int);
        }
        if exists|j: int| 0 <= j < trail_view(a).len() && abs_lit(#[trigger] trail_view(a)[j]) == v {
            let j = choose|j: int| 0 <= j < trail_view(a).len() && abs_lit(#[trigger] trail_view(a)[j]) == v;
            assert(trail_view(a)[j] == a.trail@[j] as int);
        }
    }
}

/// Level starts never decrease.
pub(crate) proof fn lemma_starts_sorted(a: &Assignment)
    requires
        asg_wf(a),
    ensures
        forall|d: int, e: int| 0 <= d < e < level_start_view(a).len() ==>
            #[trigger] level_start_view(a)[d] <= #[trigger] level_start_view(a)[e],
{
    assert forall|d: int, e: int| 0 <= d < e < level_start_view(a).len() implies
        #[trigger] level_start_view(a)[d] <= #[trigger] level_start_view(a)[e] by {
        assert(a.level_start@[d] <= a.level_start@[e]);
    }
}

/// A variable's level is a `u32`.
pub(crate) proof fn lemma_level_u32(a: &Assignment, v: int)
    ensures
        0 <= level_view(a, v) <= u32::MAX,
{
}

/// After assigning `lit`, the trail's levels and reasons gain one position, for `lit`.
pub(crate) proof fn lemma_assigned_seqs(a0: &Assignment, a1: &Assignment, lit: int, level: int, reason: Reason)
    requires
        asg_wf(a0),
        !on_trail(a0, abs_lit(lit)),
        assigned(a0, a1, lit, level, reason),
    ensures
        trail_levels(a1) == trail_levels(a0).push(level),
        trail_reasons(a1) == trail_reasons(a0).push(reason_index(reason)),
{
    lemma_asg_facts(a0);
    let t0 = trail_view(a0);
    assert forall|j: int| 0 <= j < t0.len() implies abs_lit(#[trigger] t0[j]) != abs_lit(lit) by {
        if abs_lit(t0[j]) == abs_lit(lit) {
            assert(on_trail(a0, abs_lit(lit)));
        }
    }
    assert(trail_levels(a1) =~= trail_levels(a0).push(level));
    assert(trail_reasons(a1) =~= trail_reasons(a0).push(reason_index(reason)));
}

/// After backtracking below the current level, the trail's levels and reasons are those of the
/// kept positions.
pub(crate) proof fn lemma_backtracked_seqs(a0: &Assignment, a1: &Assignment, nl: int, start: int, src: Seq<int>)
    requires
        asg_wf(a0),
        backtracked(a0, a1, nl, start),
        cur_level_view(a0) > nl,
        kept_positions(trail_view(a0), trail_view(a1), src, trail_levels(a0), nl, start),
    ensures
        trail_levels(a1) == Seq::new(trail_view(a1).len(), |i: int| trail_levels(a0)[src[i]]),
        trail_reasons(a1) == Seq::new(trail_view(a1).len(), |i: int| trail_reasons(a0)[src[i]]),
{
    let t0 = trail_view(a0);
    let t1 = trail_view(a1);
    lemma_asg_facts(a0);
    assert forall|i: int| 0 <= i < t1.len() implies abs_lit(#[trigger] t1[i]) < num_vars_view(a0) by {
        assert(t1[i] == t0[src[i]]);
    }
    assert(trail_levels(a1) =~= Seq::new(t1.len(), |i: int| trail_levels(a0)[src[i]])) by {
        assert forall|i: int| 0 <= i < t1.len() implies
            #[trigger] trail_levels(a1)[i] == trail_levels(a0)[src[i]] by {
            assert(t1[i] == t0[src[i]]);
        }
    }
    assert(trail_reasons(a1) =~= Seq::new(t1.len(), |i: int| trail_reasons(a0)[src[i]])) by {
        assert forall|i: int| 0 <= i < t1.len() implies
            #[trigger] trail_reasons(a1)[i] == trail_reasons(a0)[src[i]] by {
            assert(t1[i] == t0[src[i]]);
        }
    }
}

/// The trail holds distinct variables of `1..num_vars_view`, so with `v` unassigned it has room
/// for one more: its length plus two is at most `num_vars_view`.
pub(crate) proof fn lemma_trail_room(a: &Assignment, v: int)
    requires
        asg_wf(a),
        1 <= v < num_vars_view(a),
        !on_trail(a, v),
    ensures
        trail_view(a).len() + 2 <= num_vars_view(a),
{
    lemma_asg_facts(a);
    let t = trail_view(a);
    let vars = t.map_values(|l: int| abs_lit(l));
    assert(vars.no_duplicates()) by {
        assert forall|i: int, j: int| 0 <= i < vars.len() && 0 <= j < vars.len() && i != j implies
            vars[i] != vars[j] by {
            assert(abs_lit(t[i]) != abs_lit(t[j]));
        }
    }
    vars.unique_seq_to_set();
    let s = vars.to_set().insert(0).insert(v);
    assert(!vars.to_set().contains(0)) by {
        if vars.to_set().contains(0) {
            let k = choose|k: int| 0 <= k < vars.len() && vars[k] == 0;
            assert(t[k] != 0);
        }
    }
    assert(!vars.to_set().contains(v)) by {
        if vars.to_set().contains(v) {
            let k = choose|k: int| 0 <= k < vars.len() && vars[k] == v;
            assert(on_trail(a, v));
        }
    }
    assert forall|j: int| #[trigger] s.contains(j) implies 0 <= j < num_vars_view(a) by {
        if vars.to_set().contains(j) {
            let k = choose|k: int| 0 <= k < vars.len() && vars[k] == j;
        }
    }
    crate::proof::analysis::lemma_positions_len(s, num_vars_view(a));
}

/// The trail is shorter than `num_vars_view` (variable 0 is never on it).
pub(crate) proof fn lemma_trail_short(a: &Assignment)
    requires
        asg_wf(a),
        num_vars_view(a) >= 1,
    ensures
        trail_view(a).len() < num_vars_view(a),
{
    lemma_asg_facts(a);
    let t = trail_view(a);
    let vars = t.map_values(|l: int| abs_lit(l));
    assert(vars.no_duplicates()) by {
        assert forall|i: int, j: int| 0 <= i < vars.len() && 0 <= j < vars.len() && i != j implies
            vars[i] != vars[j] by {
            assert(abs_lit(t[i]) != abs_lit(t[j]));
        }
    }
    vars.unique_seq_to_set();
    let s = vars.to_set().insert(0);
    assert(!vars.to_set().contains(0)) by {
        if vars.to_set().contains(0) {
            let k = choose|k: int| 0 <= k < vars.len() && vars[k] == 0;
            assert(t[k] != 0);
        }
    }
    assert forall|j: int| #[trigger] s.contains(j) implies 0 <= j < num_vars_view(a) by {
        if vars.to_set().contains(j) {
            let k = choose|k: int| 0 <= k < vars.len() && vars[k] == j;
        }
    }
    crate::proof::analysis::lemma_positions_len(s, num_vars_view(a));
}

/// A literal neither true nor false is on an unassigned variable.
pub(crate) proof fn lemma_unset(a: &Assignment, l: int)
    requires
        asg_wf(a),
        l != 0,
        !trail_view(a).contains(l),
        !trail_view(a).contains(-l),
    ensures
        !on_trail(a, abs_lit(l)),
{
    lemma_asg_facts(a);
    let t = trail_view(a);
    if on_trail(a, abs_lit(l)) {
        let j = choose|j: int| 0 <= j < t.len() && abs_lit(#[trigger] t[j]) == abs_lit(l);
        if t[j] == l {
            assert(t.contains(l));
        } else {
            assert(t[j] == -l);
            assert(t.contains(-l));
        }
    }
}

/// `a1` is `a0` backjumped to `nl`: variable levels are unchanged, the current level is at most
/// `nl`, the literals at levels up to `nl` stay on the trail, the variables of those above it are
/// unassigned, and every literal left on the trail was on it before.
pub(crate) open spec fn backjumped(a0: &Assignment, a1: &Assignment, nl: int) -> bool {
    let t0 = trail_view(a0);
    let t1 = trail_view(a1);
    &&& num_vars_view(a1) == num_vars_view(a0)
    &&& forall|v: int| 0 <= v < num_vars_view(a0) ==> #[trigger] level_view(a1, v) == level_view(a0, v)
    &&& cur_level_view(a1) == if cur_level_view(a0) <= nl { cur_level_view(a0) } else { nl }
    &&& forall|j: int| 0 <= j < t0.len() && #[trigger] trail_levels(a0)[j] <= nl ==> t1.contains(t0[j])
    &&& forall|j: int| 0 <= j < t0.len() && #[trigger] trail_levels(a0)[j] > nl ==> !on_trail(a1, abs_lit(t0[j]))
    &&& forall|i: int| 0 <= i < t1.len() ==> t0.contains(#[trigger] t1[i])
}

/// Backtracking keeps the trail invariant and backjumps the assignment.
pub(crate) proof fn lemma_backjump_inv(a0: &Assignment, a1: &Assignment, nl: int, start: int, db: Seq<ClauseEntry>)
    requires
        asg_wf(a0),
        asg_wf(a1),
        0 <= nl,
        backtracked(a0, a1, nl, start),
        trail_inv(trail_view(a0), trail_reasons(a0), trail_levels(a0), level_start_view(a0), db),
    ensures
        trail_inv(trail_view(a1), trail_reasons(a1), trail_levels(a1), level_start_view(a1), db),
        backjumped(a0, a1, nl),
{
    let t0 = trail_view(a0);
    let t1 = trail_view(a1);
    lemma_asg_facts(a0);
    lemma_asg_facts(a1);
    if cur_level_view(a0) <= nl {
        assert(trail_levels(a1) =~= trail_levels(a0));
        assert(trail_reasons(a1) =~= trail_reasons(a0));
        assert forall|j: int| 0 <= j < t0.len() && #[trigger] trail_levels(a0)[j] <= nl implies t1.contains(t0[j]) by {
            assert(t1[j] == t0[j]);
        }
        assert forall|i: int| 0 <= i < t1.len() implies t0.contains(#[trigger] t1[i]) by {
            assert(t0[i] == t1[i]);
        }
    } else {
        let src = choose|src: Seq<int>| #[trigger] kept_positions(t0, t1, src, trail_levels(a0), nl, start);
        lemma_backtracked_seqs(a0, a1, nl, start, src);
        crate::proof::trail::lemma_trail_inv_backtrack(
            t0, trail_reasons(a0), trail_levels(a0), level_start_view(a0), db, nl, t1, src, start,
        );
        assert forall|j: int| 0 <= j < t0.len() && #[trigger] trail_levels(a0)[j] <= nl implies t1.contains(t0[j]) by {
            let i = choose|i: int| 0 <= i < src.len() && #[trigger] src[i] == j;
            assert(t1[i] == t0[j]);
        }
        assert forall|j: int| 0 <= j < t0.len() && #[trigger] trail_levels(a0)[j] > nl implies !on_trail(a1, abs_lit(t0[j])) by {
            if on_trail(a1, abs_lit(t0[j])) {
                let i = choose|i: int| 0 <= i < t1.len() && abs_lit(#[trigger] t1[i]) == abs_lit(t0[j]);
                assert(t1[i] == t0[src[i]]);
                if src[i] != j {
                    assert(abs_lit(t0[src[i]]) != abs_lit(t0[j]));
                }
                assert(exists|k: int| 0 <= k < src.len() && #[trigger] src[k] == j);
            }
        }
        assert forall|i: int| 0 <= i < t1.len() implies t0.contains(#[trigger] t1[i]) by {
            assert(t1[i] == t0[src[i]]);
        }
    }
}

/// `lit_index_spec` is one-to-one on nonzero literals, and names one of the variable's two slots.
proof fn lemma_index(x: int, y: int)
    requires
        x != 0,
        y != 0,
    ensures
        super::lit_index_spec(x) == super::lit_index_spec(y) <==> x == y,
        super::lit_index_spec(x) == 2 * abs_lit(x) || super::lit_index_spec(x) == 2 * abs_lit(x) + 1,
        super::lit_index_spec(x) != super::lit_index_spec(-x),
        abs_lit(-x) == abs_lit(x),
{
}

/// The value slot of literal `l` says whether it or its negation is on the trail.
proof fn lemma_value(a: &Assignment, l: int)
    requires
        asg_wf(a),
        l != 0,
        abs_lit(l) < num_vars_view(a),
    ensures
        0 <= super::lit_index_spec(l) < a.vals@.len(),
        a.vals@[super::lit_index_spec(l)] == 1 <==> trail_view(a).contains(l),
        a.vals@[super::lit_index_spec(l)] == -1 <==> trail_view(a).contains(-l),
        a.vals@[super::lit_index_spec(l)] == 0 || a.vals@[super::lit_index_spec(l)] == 1 || a.vals@[super::lit_index_spec(l)] == -1,
{
    let t = a.trail@;
    lemma_index(l, l);
    if on_trail(a, abs_lit(l)) {
        let j = choose|j: int| 0 <= j < t.len() && abs_lit(#[trigger] t[j] as int) == abs_lit(l);
        assert(trail_view(a)[j] == t[j] as int);
        assert forall|k: int| 0 <= k < t.len() && k != j implies abs_lit(#[trigger] t[k] as int) != abs_lit(l) by {}
        lemma_index(t[j] as int, l);
        lemma_index(-(t[j] as int), l);
        if t[j] as int == l {
            assert(trail_view(a).contains(l));
            assert(!trail_view(a).contains(-l)) by {
                if trail_view(a).contains(-l) {
                    let k = choose|k: int| 0 <= k < trail_view(a).len() && trail_view(a)[k] == -l;
                    assert(t[k] as int == -l);
                }
            }
        } else {
            assert(t[j] as int == -l);
            assert(trail_view(a).contains(-l));
            assert(!trail_view(a).contains(l)) by {
                if trail_view(a).contains(l) {
                    let k = choose|k: int| 0 <= k < trail_view(a).len() && trail_view(a)[k] == l;
                    assert(t[k] as int == l);
                }
            }
        }
    } else {
        assert(a.vals@[2 * abs_lit(l)] == 0 && a.vals@[2 * abs_lit(l) + 1] == 0);
        assert(!trail_view(a).contains(l)) by {
            if trail_view(a).contains(l) {
                let k = choose|k: int| 0 <= k < trail_view(a).len() && trail_view(a)[k] == l;
                assert(abs_lit(t[k] as int) == abs_lit(l));
            }
        }
        assert(!trail_view(a).contains(-l)) by {
            if trail_view(a).contains(-l) {
                let k = choose|k: int| 0 <= k < trail_view(a).len() && trail_view(a)[k] == -l;
                assert(abs_lit(t[k] as int) == abs_lit(l));
            }
        }
    }
}

/// A positive literal `v` or its negation is on the trail exactly when `v` is assigned.
pub(crate) proof fn lemma_on_trail_contains(a: &Assignment, v: int)
    requires
        v > 0,
    ensures
        on_trail(a, v) <==> (trail_view(a).contains(v) || trail_view(a).contains(-v)),
{
    let t = a.trail@;
    if on_trail(a, v) {
        let j = choose|j: int| 0 <= j < t.len() && abs_lit(#[trigger] t[j] as int) == v;
        assert(trail_view(a)[j] == t[j] as int);
    }
    if trail_view(a).contains(v) {
        let k = choose|k: int| 0 <= k < trail_view(a).len() && trail_view(a)[k] == v;
        assert(abs_lit(t[k] as int) == v);
    }
    if trail_view(a).contains(-v) {
        let k = choose|k: int| 0 <= k < trail_view(a).len() && trail_view(a)[k] == -v;
        assert(abs_lit(t[k] as int) == v);
    }
}

proof fn lemma_grow_wf(a0: &Assignment, a1: &Assignment)
    requires
        asg_wf(a0),
        a1.trail@ == a0.trail@,
        a1.level_start@ == a0.level_start@,
        a1.vars@.len() >= a0.vars@.len(),
        a1.vars@.len() <= 0x8000_0000,
        a1.vals@.len() == 2 * a1.vars@.len(),
        forall|v: int| 0 <= v < a0.vars@.len() ==> #[trigger] a1.vars@[v] == a0.vars@[v],
        forall|i: int| 0 <= i < a0.vals@.len() ==> #[trigger] a1.vals@[i] == a0.vals@[i],
        forall|i: int| a0.vals@.len() <= i < a1.vals@.len() ==> #[trigger] a1.vals@[i] == 0,
    ensures
        asg_wf(a1),
{
    let t = a0.trail@;
    assert forall|j: int| 0 <= j < t.len() implies
        a1.vals@[super::lit_index_spec(#[trigger] t[j] as int)] == 1 && a1.vals@[super::lit_index_spec(-(t[j] as int))] == -1 by {
        lemma_index(t[j] as int, t[j] as int);
    }
    assert forall|v: int| 0 <= v < a1.vars@.len() && !on_trail(a1, v) implies
        #[trigger] a1.vals@[2 * v] == 0 && a1.vals@[2 * v + 1] == 0 by {
        if v < a0.vars@.len() {
            assert(!on_trail(a0, v));
        }
    }
}

proof fn lemma_open_level_wf(a0: &Assignment, a1: &Assignment)
    requires
        asg_wf(a0),
        (a0.level_start@.len() as u32) < u32::MAX,
        a1.trail@ == a0.trail@,
        a1.vars@ == a0.vars@,
        a1.vals@ == a0.vals@,
        a1.level_start@.len() == a0.level_start@.len() + 1,
        forall|d: int| 0 <= d < a0.level_start@.len() ==> #[trigger] a1.level_start@[d] == a0.level_start@[d],
        a1.level_start@[a0.level_start@.len() as int] as int == a0.trail@.len(),
    ensures
        asg_wf(a1),
        level_start_view(a1) == level_start_view(a0).push(trail_view(a0).len() as int),
        trail_view(a1) == trail_view(a0),
{
    assert(a0.level_start@.len() < u32::MAX);
    assert forall|j: int| 0 <= j < a1.trail@.len() implies
        a1.vars@[abs_lit(#[trigger] a1.trail@[j] as int)].level <= a1.level_start@.len() by {}
    assert forall|d: int, j: int| #![trigger a1.level_start@[d], a1.trail@[j]]
        0 <= d < a1.level_start@.len() && 0 <= j < a1.level_start@[d] implies
        a1.vars@[abs_lit(a1.trail@[j] as int)].level <= d by {
        if d == a0.level_start@.len() as int {
            assert(a0.vars@[abs_lit(a0.trail@[j] as int)].level <= a0.level_start@.len());
        }
    }
    assert forall|v: int| 0 <= v < a1.vars@.len() && !on_trail(a1, v) implies
        #[trigger] a1.vals@[2 * v] == 0 && a1.vals@[2 * v + 1] == 0 by {
        assert(!on_trail(a0, v)) by {
            if on_trail(a0, v) {
                let j = choose|j: int| 0 <= j < a0.trail@.len() && abs_lit(#[trigger] a0.trail@[j] as int) == v;
                assert(a1.trail@[j] == a0.trail@[j]);
            }
        }
    }
    let l0 = a0.level_start@;
    let l1 = a1.level_start@;
    assert forall|d: int| 0 <= d < l1.len() implies #[trigger] l1[d] <= a1.trail@.len() by {
        if d < l0.len() {
            assert(l1[d] == l0[d]);
        }
    }
    assert forall|d: int, e: int| 0 <= d < e < l1.len() implies #[trigger] l1[d] <= #[trigger] l1[e] by {
        if e < l0.len() {
            assert(l1[d] == l0[d] && l1[e] == l0[e]);
        } else {
            assert(l1[d] == l0[d]);
            assert(l0[d] <= a0.trail@.len());
        }
    }
    assert forall|j: int| 0 <= j < a1.trail@.len() implies
        a1.vars@[abs_lit(#[trigger] a1.trail@[j] as int)].level <= l1.len() by {
        assert(a0.vars@[abs_lit(a0.trail@[j] as int)].level <= l0.len());
    }
    assert(asg_wf(a1));
    assert(trail_view(a1).len() == a0.trail@.len());
    assert(level_start_view(a1) =~= level_start_view(a0).push(trail_view(a0).len() as int)) by {
        assert(level_start_view(a1).len() == l0.len() + 1);
        assert forall|d: int| 0 <= d < l1.len() implies
            #[trigger] level_start_view(a1)[d] == level_start_view(a0).push(trail_view(a0).len() as int)[d] by {
            if d < l0.len() {
                assert(l1[d] == l0[d]);
            }
        }
    }
}

proof fn lemma_assign_wf(a0: &Assignment, a1: &Assignment, lit: int, level: int, reason: Reason)
    requires
        asg_wf(a0),
        lit != 0,
        lit > i32::MIN,
        lit <= i32::MAX,
        abs_lit(lit) < a0.vars@.len(),
        !on_trail(a0, abs_lit(lit)),
        0 <= level <= cur_level_view(a0),
        level <= u32::MAX,
        a1.vals@ == a0.vals@.update(super::lit_index_spec(lit), 1i8).update(super::lit_index_spec(-lit), -1i8),
        a1.vars@ == a0.vars@.update(abs_lit(lit), Var { level: level as u32, reason }),
        a1.trail@ == a0.trail@.push(lit as i32),
        a1.level_start@ == a0.level_start@,
    ensures
        asg_wf(a1),
        assigned(a0, a1, lit, level, reason),
{
    let t0 = a0.trail@;
    let t1 = a1.trail@;
    let x = abs_lit(lit);
    lemma_index(lit, lit);
    assert(cur_level_view(a0) == a0.level_start@.len());
    assert forall|j: int| 0 <= j < t0.len() implies abs_lit(#[trigger] t0[j] as int) != x by {
        if abs_lit(t0[j] as int) == x {
            assert(on_trail(a0, x));
        }
    }
    assert forall|j: int| 0 <= j < t1.len() implies {
        &&& #[trigger] t1[j] != 0
        &&& t1[j] > i32::MIN
        &&& abs_lit(t1[j] as int) < a1.vars@.len()
        &&& a1.vals@[super::lit_index_spec(t1[j] as int)] == 1
        &&& a1.vals@[super::lit_index_spec(-(t1[j] as int))] == -1
        &&& a1.vars@[abs_lit(t1[j] as int)].level <= a1.level_start@.len()
    } by {
        if j < t0.len() {
            let y = t0[j] as int;
            assert(abs_lit(y) != x);
            lemma_index(y, lit);
            lemma_index(y, -lit);
            lemma_index(-y, lit);
            lemma_index(-y, -lit);
        }
    }
    assert forall|i: int, j: int| 0 <= i < t1.len() && 0 <= j < t1.len() && i != j implies
        abs_lit(#[trigger] t1[i] as int) != abs_lit(#[trigger] t1[j] as int) by {
        if i < t0.len() && j < t0.len() {
        } else if i < t0.len() {
            assert(abs_lit(t0[i] as int) != x);
        } else {
            assert(abs_lit(t0[j] as int) != x);
        }
    }
    assert forall|v: int| 0 <= v < a1.vars@.len() && !on_trail(a1, v) implies
        #[trigger] a1.vals@[2 * v] == 0 && a1.vals@[2 * v + 1] == 0 by {
        assert(v != x) by {
            let j = t0.len() as int;
            assert(0 <= j < t1.len() && abs_lit(t1[j] as int) == x);
            if v == x {
                assert(on_trail(a1, v));
            }
        }
        assert(!on_trail(a0, v)) by {
            if on_trail(a0, v) {
                let j = choose|j: int| 0 <= j < t0.len() && abs_lit(#[trigger] t0[j] as int) == v;
                assert(t1[j] == t0[j]);
            }
        }
        lemma_index(-lit, -lit);
        assert(super::lit_index_spec(lit) != 2 * v && super::lit_index_spec(lit) != 2 * v + 1);
        assert(super::lit_index_spec(-lit) != 2 * v && super::lit_index_spec(-lit) != 2 * v + 1);
        assert(a1.vals@[2 * v] == a0.vals@[2 * v]);
        assert(a1.vals@[2 * v + 1] == a0.vals@[2 * v + 1]);
    }
    assert forall|d: int, j: int| #![trigger a1.level_start@[d], t1[j]]
        0 <= d < a1.level_start@.len() && 0 <= j < a1.level_start@[d] implies
        a1.vars@[abs_lit(t1[j] as int)].level <= d by {
        assert(a1.level_start@[d] <= t0.len());
        assert(t1[j] == t0[j]);
        assert(abs_lit(t0[j] as int) != x);
    }
    assert(trail_view(a1) =~= trail_view(a0).push(lit));
}

proof fn lemma_no_backtrack(a: &Assignment, new_level: int)
    requires
        asg_wf(a),
        cur_level_view(a) <= new_level,
    ensures
        backtracked(a, a, new_level, trail_view(a).len() as int),
{
}

/// Every position of `a0` at a level above `nl` is at or after `start` (the start of level `nl + 1`),
/// so when the variables of those positions not kept are in the heap, every one above `nl` is.
proof fn lemma_dropped_in_decision_heap(a0: &Assignment, order: &VarOrder, nl: int, start: int)
    requires
        asg_wf(a0),
        0 <= nl < a0.level_start@.len(),
        start == a0.level_start@[nl],
        forall|j: int| start <= j < a0.trail@.len() && !kept_at(a0, nl, j) ==>
            in_decision_heap(order, abs_lit(#[trigger] a0.trail@[j] as int)),
    ensures
        forall|j: int| 0 <= j < trail_view(a0).len() && #[trigger] trail_levels(a0)[j] > nl ==>
            in_decision_heap(order, abs_lit(trail_view(a0)[j])),
{
    assert forall|j: int| 0 <= j < trail_view(a0).len() && #[trigger] trail_levels(a0)[j] > nl implies
        in_decision_heap(order, abs_lit(trail_view(a0)[j])) by {
        assert(trail_view(a0)[j] == a0.trail@[j] as int);
        if j < start {
            assert(a0.vars@[abs_lit(a0.trail@[j] as int)].level <= nl);
        }
    }
}

/// Original trail position `j` is at a level up to `nl`, so backtracking to `nl` keeps it.
pub(crate) closed spec fn kept_at(a0: &Assignment, nl: int, j: int) -> bool {
    a0.vars@[abs_lit(a0.trail@[j] as int)].level <= nl
}

/// The loop state of `backtrack`, after processing positions `start..idx` of the original trail
/// `a0` into `a`: the kept ones are compacted into `start..end`, the rest are cleared.
pub(crate) closed spec fn backtrack_inv(
    a0: &Assignment,
    a: &Assignment,
    nl: int,
    start: int,
    idx: int,
    end: int,
    src: Seq<int>,
) -> bool {
    let t0 = a0.trail@;
    let t = a.trail@;
    &&& asg_wf(a0)
    &&& 0 <= nl < a0.level_start@.len()
    &&& start == a0.level_start@[nl]
    &&& a.vars@ == a0.vars@
    &&& a.level_start@ == a0.level_start@.subrange(0, nl)
    &&& t.len() == t0.len()
    &&& a.vals@.len() == a0.vals@.len()
    &&& start <= end <= idx <= t0.len()
    &&& forall|k: int| idx <= k < t0.len() ==> #[trigger] t[k] == t0[k]
    &&& src.len() == end
    &&& forall|i: int| 0 <= i < end ==> 0 <= #[trigger] src[i] < idx && t[i] == t0[src[i]]
    &&& forall|i: int, k: int| 0 <= i < k < end ==> #[trigger] src[i] < #[trigger] src[k]
    &&& forall|i: int| 0 <= i < start ==> #[trigger] src[i] == i
    &&& forall|j: int| 0 <= j < idx ==> (#[trigger] kept_at(a0, nl, j) <==> exists|i: int| 0 <= i < end && #[trigger] src[i] == j)
    &&& forall|j: int| 0 <= j < t0.len() && (j >= idx || kept_at(a0, nl, j)) ==>
        a.vals@[super::lit_index_spec(#[trigger] t0[j] as int)] == 1 && a.vals@[super::lit_index_spec(-(t0[j] as int))] == -1
    &&& forall|j: int| 0 <= j < idx && !kept_at(a0, nl, j) ==>
        a.vals@[2 * abs_lit(#[trigger] t0[j] as int)] == 0 && a.vals@[2 * abs_lit(t0[j] as int) + 1] == 0
    &&& forall|v: int| 0 <= v < a0.vars@.len() && !on_trail(a0, v) ==>
        #[trigger] a.vals@[2 * v] == 0 && a.vals@[2 * v + 1] == 0
}

proof fn lemma_backtrack_start(a0: &Assignment, a: &Assignment, nl: int, src: Seq<int>)
    requires
        asg_wf(a0),
        (a0.level_start@.len() as u32) > nl,
        nl >= 0,
        a.vars@ == a0.vars@,
        a.vals@ == a0.vals@,
        a.trail@ == a0.trail@,
        a.level_start@ == a0.level_start@.subrange(0, nl),
        src == Seq::new(a0.level_start@[nl] as nat, |i: int| i),
    ensures
        backtrack_inv(a0, a, nl, a0.level_start@[nl] as int, a0.level_start@[nl] as int,
            a0.level_start@[nl] as int, src),
{
    let t0 = a0.trail@;
    let start = a0.level_start@[nl] as int;
    assert(nl < a0.level_start@.len());
    assert forall|j: int| 0 <= j < start implies
        (kept_at(a0, nl, j) <==> exists|i: int| 0 <= i < start && #[trigger] src[i] == j) by {
        assert(src[j] == j);
        assert(a0.vars@[abs_lit(t0[j] as int)].level <= nl);
    }
}

proof fn lemma_backtrack_read(a0: &Assignment, a: &Assignment, nl: int, start: int, idx: int, end: int, src: Seq<int>)
    requires
        backtrack_inv(a0, a, nl, start, idx, end, src),
        idx < a0.trail@.len(),
    ensures
        a.trail@[idx] == a0.trail@[idx],
        a0.trail@[idx] != 0,
        a0.trail@[idx] > i32::MIN,
        abs_lit(a0.trail@[idx] as int) < a.vars@.len(),
        end < a.trail@.len(),
        a.vals@.len() == 2 * a.vars@.len(),
{
}

proof fn lemma_backtrack_keep(a0: &Assignment, a1: &Assignment, a: &Assignment, nl: int, start: int, idx: int, end: int, src: Seq<int>)
    requires
        backtrack_inv(a0, a1, nl, start, idx, end, src),
        idx < a0.trail@.len(),
        a0.vars@[abs_lit(a0.trail@[idx] as int)].level <= nl,
        a.trail@ == a1.trail@.update(end, a0.trail@[idx]),
        a.vars@ == a1.vars@,
        a.vals@ == a1.vals@,
        a.level_start@ == a1.level_start@,
    ensures
        backtrack_inv(a0, a, nl, start, idx + 1, end + 1, src.push(idx)),
{
    let t0 = a0.trail@;
    let s2 = src.push(idx);
    assert forall|j: int| 0 <= j < idx + 1 implies
        (kept_at(a0, nl, j) <==> exists|i: int| 0 <= i < end + 1 && #[trigger] s2[i] == j) by {
        if j < idx {
            if exists|i: int| 0 <= i < end + 1 && #[trigger] s2[i] == j {
                let i = choose|i: int| 0 <= i < end + 1 && s2[i] == j;
                assert(i < end);
                assert(src[i] == j);
            }
            if exists|i: int| 0 <= i < end && #[trigger] src[i] == j {
                let i = choose|i: int| 0 <= i < end && src[i] == j;
                assert(s2[i] == j);
            }
        } else {
            assert(s2[end] == idx);
        }
    }
    assert forall|i: int| 0 <= i < end + 1 implies 0 <= #[trigger] s2[i] < idx + 1 && a.trail@[i] == t0[s2[i]] by {
        if i < end {
            assert(src[i] < idx);
        }
    }
}

proof fn lemma_backtrack_drop(a0: &Assignment, a1: &Assignment, a: &Assignment, nl: int, start: int, idx: int, end: int, src: Seq<int>)
    requires
        backtrack_inv(a0, a1, nl, start, idx, end, src),
        idx < a0.trail@.len(),
        !(a0.vars@[abs_lit(a0.trail@[idx] as int)].level <= nl),
        a.vals@ == a1.vals@.update(super::lit_index_spec(a0.trail@[idx] as int), 0i8)
            .update(super::lit_index_spec(-(a0.trail@[idx] as int)), 0i8),
        a.trail@ == a1.trail@,
        a.vars@ == a1.vars@,
        a.level_start@ == a1.level_start@,
    ensures
        backtrack_inv(a0, a, nl, start, idx + 1, end, src),
{
    let t0 = a0.trail@;
    let x = t0[idx] as int;
    lemma_index(x, x);
    assert forall|j: int| 0 <= j < t0.len() && (j >= idx + 1 || kept_at(a0, nl, j)) implies
        a.vals@[super::lit_index_spec(#[trigger] t0[j] as int)] == 1 && a.vals@[super::lit_index_spec(-(t0[j] as int))] == -1 by {
        assert(j != idx);
        let y = t0[j] as int;
        assert(abs_lit(y) != abs_lit(x));
        lemma_index(y, x);
        lemma_index(y, -x);
        lemma_index(-y, x);
        lemma_index(-y, -x);
    }
    assert forall|j: int| 0 <= j < idx + 1 && !kept_at(a0, nl, j) implies
        a.vals@[2 * abs_lit(#[trigger] t0[j] as int)] == 0 && a.vals@[2 * abs_lit(t0[j] as int) + 1] == 0 by {
        if j < idx {
            let y = t0[j] as int;
            assert(abs_lit(y) != abs_lit(x));
        }
    }
    assert forall|v: int| 0 <= v < a0.vars@.len() && !on_trail(a0, v) implies
        #[trigger] a.vals@[2 * v] == 0 && a.vals@[2 * v + 1] == 0 by {
        assert(abs_lit(x) != v) by {
            if abs_lit(x) == v {
                assert(0 <= idx < t0.len() && abs_lit(t0[idx] as int) == v);
                assert(on_trail(a0, v));
            }
        }
        lemma_index(-x, -x);
        assert(a.vals@[2 * v] == a1.vals@[2 * v]);
        assert(a.vals@[2 * v + 1] == a1.vals@[2 * v + 1]);
    }
    assert forall|j: int| 0 <= j < idx + 1 implies
        (kept_at(a0, nl, j) <==> exists|i: int| 0 <= i < end && #[trigger] src[i] == j) by {
        if j == idx {
            if exists|i: int| 0 <= i < end && #[trigger] src[i] == j {
                let i = choose|i: int| 0 <= i < end && src[i] == j;
                assert(src[i] < idx);
            }
        }
    }
}

/// At the end of the backtrack loop, a variable that was unassigned before is still unassigned.
proof fn lemma_backtrack_end_unset(a0: &Assignment, a2: &Assignment, nl: int, start: int, end: int, src: Seq<int>)
    requires
        backtrack_inv(a0, a2, nl, start, a0.trail@.len() as int, end, src),
    ensures
        forall|v: int| 0 <= v < a0.vars@.len() && !on_trail(a0, v) ==>
            #[trigger] a2.vals@[2 * v] == 0 && a2.vals@[2 * v + 1] == 0,
{
}

proof fn lemma_backtrack_end(a0: &Assignment, a2: &Assignment, a: &Assignment, nl: int, start: int, end: int, src: Seq<int>)
    requires
        backtrack_inv(a0, a2, nl, start, a0.trail@.len() as int, end, src),
        a.trail@ == a2.trail@.subrange(0, end),
        a.vars@ == a2.vars@,
        a.vals@ == a2.vals@,
        a.level_start@ == a2.level_start@,
    ensures
        asg_wf(a),
        backtracked(a0, a, nl, start),
{
    let t0 = a0.trail@;
    let t = a.trail@;
    assert(cur_level_view(a0) == a0.level_start@.len());
    assert(a.level_start@.len() == nl);
    // trail literals of `a` are kept literals of `a0`
    assert forall|j: int| 0 <= j < t.len() implies {
        &&& #[trigger] t[j] != 0
        &&& t[j] > i32::MIN
        &&& abs_lit(t[j] as int) < a.vars@.len()
        &&& a.vals@[super::lit_index_spec(t[j] as int)] == 1
        &&& a.vals@[super::lit_index_spec(-(t[j] as int))] == -1
        &&& a.vars@[abs_lit(t[j] as int)].level <= a.level_start@.len()
    } by {
        assert(t[j] == t0[src[j]]);
        assert(exists|i: int| 0 <= i < end && #[trigger] src[i] == src[j]);
        assert(kept_at(a0, nl, src[j]));
    }
    assert forall|i: int, j: int| 0 <= i < t.len() && 0 <= j < t.len() && i != j implies
        abs_lit(#[trigger] t[i] as int) != abs_lit(#[trigger] t[j] as int) by {
        if i < j {
            assert(src[i] < src[j]);
        } else {
            assert(src[j] < src[i]);
        }
        assert(t[i] == t0[src[i]]);
        assert(t[j] == t0[src[j]]);
    }
    lemma_backtrack_end_unset(a0, a2, nl, start, end, src);
    assert forall|v: int| 0 <= v < a.vars@.len() && !on_trail(a, v) implies
        a.vals@[2 * v] == 0 && a.vals@[2 * v + 1] == 0 by {
        if on_trail(a0, v) {
            let j = choose|j: int| 0 <= j < t0.len() && abs_lit(#[trigger] t0[j] as int) == v;
            if kept_at(a0, nl, j) {
                let i = choose|i: int| 0 <= i < end && #[trigger] src[i] == j;
                assert(t[i] == t0[j]);
                assert(on_trail(a, v));
            } else {
                assert(a2.vals@[2 * abs_lit(t0[j] as int)] == 0 && a2.vals@[2 * abs_lit(t0[j] as int) + 1] == 0);
            }
        }
    }
    assert forall|d: int| 0 <= d < a.level_start@.len() implies #[trigger] a.level_start@[d] <= t.len() by {
        assert(a0.level_start@[d] <= a0.level_start@[nl]);
    }
    assert forall|d: int, j: int| #![trigger a.level_start@[d], t[j]]
        0 <= d < a.level_start@.len() && 0 <= j < a.level_start@[d] implies
        a.vars@[abs_lit(t[j] as int)].level <= d by {
        assert(a0.level_start@[d] <= a0.level_start@[nl]);
        assert(src[j] == j);
        assert(t[j] == t0[j]);
    }
    assert(asg_wf(a));
    // the backtrack facts, in terms of the views
    let tv0 = trail_view(a0);
    let tv = trail_view(a);
    assert(kept_positions(tv0, tv, src, trail_levels(a0), nl, start)) by {
        assert forall|i: int| 0 <= i < tv.len() implies 0 <= #[trigger] src[i] < tv0.len() && tv[i] == tv0[src[i]] by {}
        assert forall|j: int| 0 <= j < tv0.len() implies
            ((trail_levels(a0)[j] <= nl) <==> exists|i: int| 0 <= i < src.len() && #[trigger] src[i] == j) by {
            assert(tv0[j] == t0[j] as int);
            assert(kept_at(a0, nl, j) <==> exists|i: int| 0 <= i < end && #[trigger] src[i] == j);
        }
    }
    assert(level_start_view(a) =~= level_start_view(a0).subrange(0, nl));
}


/// Variable `var`'s positive literal is at slot `var << 1` of the values, which is 0 exactly when
/// `var` is not on the trail and positive exactly when `var` is true.
proof fn lemma_var_slot(a: &Assignment, var: usize)
    requires
        asg_wf(a),
        var < num_vars_view(a),
    ensures
        (var << 1usize) == var * 2,
        1 <= var ==> 0 <= var * 2 < a.vals@.len(),
        1 <= var ==> (a.vals@[var * 2] == 0 <==> !on_trail(a, var as int)),
        1 <= var ==> (a.vals@[var * 2] > 0 <==> trail_view(a).contains(var as int)),
{
    lemma_asg_facts(a);
    assert((var << 1usize) == var * 2) by (bit_vector)
        requires var < 0x8000_0000usize;
    if 1 <= var {
        lemma_value(a, var as int);
        assert(super::lit_index_spec(var as int) == var * 2);
        lemma_on_trail_contains(a, var as int);
    }
}
} // verus!
