// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! decide

use super::Internal;
#[allow(unused_imports)]
use super::external_propagate::*;
#[allow(unused_imports)]
use super::incremental::IncrementalState;
#[allow(unused_imports)]
use crate::incremental::ExternalPropagator;
#[allow(unused_imports)]
use crate::incremental::*;
#[allow(unused_imports)]
use crate::proof::notifications::*;
#[allow(unused_imports)]
use ipasir_spec::notifications::*;

verus! {
impl Internal {
    pub(crate) fn bump_var(&mut self, v: usize)
        requires
            old(self).bump_var_pre(v as int),
        ensures
            final(self).bump_var_post(old(self)),
    {
        self.activity[v] = f64_add(self.activity[v], self.bump);
        self.rescale_activity_if_needed(v);
        proof { lemma_decision_heap_slots(&self.order, self.num_vars + 1); }
        self.order.bumped(v, &self.activity);
    }

    #[verifier::loop_isolation(false)]
    fn rescale_activity_if_needed(&mut self, v: usize)
        requires
            v < old(self).activity@.len(),
        ensures
            final(self).rescale_activity_if_needed_post(old(self)),
    {
        if self.activity[v] > 1e100 {
            for i in 0..self.activity.len()
                invariant
                    self.rescale_inv(old(self)),
            {
                self.activity[i] = f64_mul(self.activity[i], 1e-100);
            }
            self.bump = f64_mul(self.bump, 1e-100);
        }
    }

    pub(crate) fn decay(&mut self)
        ensures
            *final(self) == (Internal { bump: final(self).bump, ..*old(self) }),
    {
        self.bump = f64_div(self.bump, 0.95);
    }

    pub(crate) fn new_trail_level<P: ExternalPropagator>(
        &mut self,
        propagator: &mut Option<Connected<P>>,
    )
        requires
            old(self).cdcl_invariant_without_heap(),
            cur_level_view(&old(self).assignment) < u32::MAX,
            old(self).prop_ok(*old(propagator)),
        ensures
            final(self).observed_kept(old(self)),
            final(self).new_trail_level_post(old(self)),
            final(self).prop_ok(*final(propagator)),
            (*final(propagator) is Some) == (*old(propagator) is Some),
            propagator_progress(*final(propagator)) == propagator_progress(*old(propagator)),
    {
        let ghost (after_notify, sent) = (*self, Seq::<Notification>::empty());
        if let Some(p) = propagator {
            self.notify_assignments(p);
            proof {
                after_notify = *self;
                sent = p.notifications_received();
            }
            p.notify_new_decision_level();
            self.incremental.notified_level = self.assignment.cur_level() + 1;
        }
        let ghost pre_open = self.assignment;
        self.assignment.open_level();
        proof {
            after_notify.lemma_level_opened(&pre_open, self, sent, *propagator is Some);
            super::external_propagate::lemma_observed_kept_frame(&after_notify, self);
        }
    }

    /// Next decision variable: pop the heap until a used, unassigned one is found
    /// (assigned and unused entries are skipped lazily).
    #[verifier::loop_isolation(false)]
    pub(crate) fn pick_branch(&mut self) -> (r: Option<usize>)
        requires
            old(self).pick_branch_pre(),
        ensures
            final(self).pick_branch_post(old(self), r),
    {
        proof { lemma_decision_heap_slots(&self.order, self.num_vars + 1); }
        while let Some(v) = self.order.pop_max(&self.activity)
            invariant
                self.pick_branch_inv(old(self)),
            decreases heap_len(&self.order),
        {
            if self.used[v] && self.assignment.var_unset(v) {
                return Some(v);
            }
        }
        None
    }
}
} // verus!

/// `a + b` as `f64`.
fn f64_add(a: f64, b: f64) -> f64 {
    a + b
}

/// `a * b` as `f64`.
fn f64_mul(a: f64, b: f64) -> f64 {
    a * b
}

/// `a / b` as `f64`.
fn f64_div(a: f64, b: f64) -> f64 {
    a / b
}

use vstd::prelude::*;

verus! {
#[allow(unused_imports)]
use super::assignment::*;
#[allow(unused_imports)]
use super::heap::*;
#[allow(unused_imports)]
use super::*;

impl Internal {
    /// What `bump_var` needs: `v` has an activity, there is one per variable, and the variable
    /// decision heap is well formed.
    pub(crate) open spec fn bump_var_pre(&self, v: int) -> bool {
        &&& v < self.activity@.len()
        &&& self.activity@.len() == self.num_vars + 1
        &&& decision_heap_wf(&self.order, self.num_vars + 1)
    }

    /// What `bump_var` guarantees, from `old`: only the activities, the bump and the decision heap
    /// changed, the activities keep their number, and the decision heap stays well formed.
    pub(crate) open spec fn bump_var_post(&self, old: &Internal) -> bool {
        &&& *self == (Internal { activity: self.activity, bump: self.bump, order: self.order, ..*old })
        &&& self.activity@.len() == old.activity@.len()
        &&& decision_heap_wf(&self.order, old.num_vars + 1)
        &&& same_vars_in_heap(&self.order, &old.order)
    }

    /// What `rescale_activity_if_needed` guarantees, from `old`: only the activities and the bump
    /// changed, and the activities keep their number.
    pub(crate) open spec fn rescale_activity_if_needed_post(&self, old: &Internal) -> bool {
        &&& *self == (Internal { activity: self.activity, bump: self.bump, ..*old })
        &&& self.activity@.len() == old.activity@.len()
    }

    /// Rescaling the activities, from `old`: only the activities changed, and they keep their
    /// number.
    #[verifier::inline]
    pub(crate) open spec fn rescale_inv(&self, old: &Internal) -> bool {
        &&& self.activity@.len() == old.activity@.len()
        &&& *self == (Internal { activity: self.activity, ..*old })
    }

    /// What `new_trail_level` guarantees, from `old`: only the assignment and the notification
    /// state changed, the assignment stays well formed with the same trail, and a new level
    /// starts at the end of the trail.
    pub(crate) open spec fn new_trail_level_post(&self, old: &Internal) -> bool {
        &&& *self == (Internal { assignment: self.assignment, incremental: self.incremental, ..*old })
        &&& self.incremental.observed == old.incremental.observed
        &&& self.incremental.next_assumption == old.incremental.next_assumption
        &&& asg_wf(&self.assignment)
        &&& trail_view(&self.assignment) == trail_view(&old.assignment)
        &&& trail_levels(&self.assignment) == trail_levels(&old.assignment)
        &&& trail_reasons(&self.assignment) == trail_reasons(&old.assignment)
        &&& num_vars_view(&self.assignment) == num_vars_view(&old.assignment)
        &&& level_start_view(&self.assignment)
            == level_start_view(&old.assignment).push(trail_view(&old.assignment).len() as int)
    }

    /// What `pick_branch` needs: a well-formed assignment, one activity per variable and a
    /// well-formed decision heap.
    pub(crate) open spec fn pick_branch_pre(&self) -> bool {
        &&& asg_wf(&self.assignment)
        &&& num_vars_view(&self.assignment) == self.num_vars + 1
        &&& self.activity@.len() == self.num_vars + 1
        &&& self.used@.len() == self.num_vars + 1
        &&& decision_heap_wf(&self.order, self.num_vars + 1)
    }

    /// What `pick_branch` guarantees, from `old`: only the decision heap changed and it stays well
    /// formed, and a returned variable is a used solver variable that is not assigned.
    pub(crate) open spec fn pick_branch_post(&self, old: &Internal, r: Option<usize>) -> bool {
        &&& *self == (Internal { order: self.order, ..*old })
        &&& decision_heap_wf(&self.order, old.num_vars + 1)
        &&& r matches Some(v) ==> 1 <= v <= old.num_vars && !on_trail(&old.assignment, v as int) && old.is_used(v as int)
        &&& r matches Some(v) ==> forall|u: int| u != v && #[trigger] in_decision_heap(&old.order, u)
            && old.is_used(u) && !on_trail(&old.assignment, u) ==> in_decision_heap(&self.order, u)
        &&& r is None ==> forall|u: int| #[trigger] in_decision_heap(&old.order, u) && old.is_used(u) ==> on_trail(&old.assignment, u)
    }

    /// Popping the decision heap for an unassigned variable, from `old`: only the decision heap
    /// changed, and it stays well formed with one slot per variable.
    #[verifier::inline]
    pub(crate) open spec fn pick_branch_inv(&self, old: &Internal) -> bool {
        &&& *self == (Internal { order: self.order, ..*old })
        &&& decision_heap_wf(&self.order, old.num_vars + 1)
        &&& slots(&self.order) == old.num_vars + 1
        &&& forall|u: int| #[trigger] in_decision_heap(&old.order, u) && old.is_used(u) && !on_trail(&old.assignment, u)
            ==> in_decision_heap(&self.order, u)
    }
}

#[allow(unsafe_code)]
pub(crate) assume_specification[ f64_add ](a: f64, b: f64) -> f64;

#[allow(unsafe_code)]
pub(crate) assume_specification[ f64_mul ](a: f64, b: f64) -> f64;

#[allow(unsafe_code)]
pub(crate) assume_specification[ f64_div ](a: f64, b: f64) -> f64;
} // verus!

// The lemmas for this file are in `src/proof/internal/decide.rs`.
#[allow(unused_imports)]
pub(crate) use crate::proof::internal::decide::*;
