// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! State that belongs to incremental solving rather than to the CDCL core:
//! the pending assumptions and failed core, and what an external propagator
//! observes and has already been told.
//!
//! Clauses an external propagator adds are not part of the input formula, so a
//! refutation reached with a propagator connected is a claim about the formula
//! together with the propagator's clauses. Keeping that state here keeps it out
//! of any statement about the plain formula.

#[allow(unused_imports)]
use vstd::prelude::*;

verus! {

pub(crate) struct IncrementalState {
    /// One-shot assumptions for the next incremental solve, decided (in order)
    /// before free branching. Cleared at the start of each incremental solve.
    pub assumptions: Vec<i32>,
    /// Index of the next assumption to place as a decision. Each placed
    /// assumption opens one decision level, so `backjump` clamps this to the
    /// new level and the undone assumptions get placed again.
    pub next_assumption: usize,
    /// After an assumption-driven UNSAT, the subset of assumptions forming the
    /// core.
    pub failed_core: Vec<i32>,
    /// Whether the external propagator observes a variable.
    pub observed: Vec<bool>,
    /// Trail position up to which the propagator has been notified.
    pub notified: usize,
    /// Decision level the propagator was last told about.
    pub notified_level: u32,
    /// Fixed literals that the propagator still needs to be notified about.
    pub assigned_at_root_but_not_yet_notified: Vec<i32>,
}

} // verus!

verus! {

impl IncrementalState {
    pub(crate) fn new(num_vars: usize) -> (s: IncrementalState)
        requires
            num_vars < 0x8000_0000,
        ensures
            s.observed@.len() == num_vars + 1,
            s.assumptions@.len() == 0,
            s.failed_core@.len() == 0,
            s.next_assumption == 0,
            forall|v: int| 0 <= v < s.observed@.len() ==> !s.observed@[v],
    {
        IncrementalState {
            assumptions: Vec::new(),
            next_assumption: 0,
            failed_core: Vec::new(),
            observed: vec![false; num_vars + 1],
            notified: 0,
            notified_level: 0,
            assigned_at_root_but_not_yet_notified: Vec::new(),
        }
    }

    /// Make room for variables up to and including `num_vars`.
    pub(crate) fn grow_to(&mut self, num_vars: usize)
        requires
            num_vars < 0x8000_0000,
            num_vars + 1 >= old(self).observed@.len(),
        ensures
            final(self).observed@.len() == num_vars + 1,
            forall|v: int| 0 <= v < old(self).observed@.len() ==> final(self).observed@[v] == old(self).observed@[v],
            forall|v: int| old(self).observed@.len() <= v < num_vars + 1 ==> !final(self).observed@[v],
            *final(self) == (IncrementalState { observed: final(self).observed, ..*old(self) }),
    {
        self.observed.resize(num_vars + 1, false);
    }

    /// Forget everything a previous propagator was told.
    pub(crate) fn reset_notifications(&mut self)
        ensures
            final(self).notified == 0,
            final(self).notified_level == 0,
            final(self).assigned_at_root_but_not_yet_notified@.len() == 0,
            *final(self) == (IncrementalState {
                notified: 0,
                notified_level: 0,
                assigned_at_root_but_not_yet_notified: final(self).assigned_at_root_but_not_yet_notified,
                ..*old(self)
            }),
    {
        self.notified = 0;
        self.notified_level = 0;
        self.assigned_at_root_but_not_yet_notified.clear();
    }

    /// Whether the propagator has yet to hear about a backtrack, a trail
    /// assignment, or a literal fixed at the root.
    pub(crate) fn notifications_pending(&self, cur_level: u32, trail_len: usize) -> (r: bool)
        ensures
            r == (cur_level < self.notified_level || self.notified < trail_len
                || self.assigned_at_root_but_not_yet_notified@.len() > 0),
    {
        cur_level < self.notified_level
            || self.notified < trail_len
            || !self.assigned_at_root_but_not_yet_notified.is_empty()
    }
}

} // verus!
