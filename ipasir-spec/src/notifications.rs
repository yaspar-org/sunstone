// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! IPASIR-UP notifications from the SAT solver to a user propagator

#[allow(unused_imports)]
use crate::satisfiability::*;
use vstd::prelude::*;

verus! {

pub ghost enum Notification {
    Assigned { lits: Seq<i32> },
    NewLevel,
    Backtrack { level: int },
}

/// True iff `lits` assigns distinct variables that are not assigned in `notifications`
pub open spec fn lits_unassigned(notifications: Seq<Notification>, lits: Seq<i32>) -> bool {
    &&& forall|i: int| 0 <= i < lits.len() ==> is_lit(#[trigger] lits[i])
    &&& forall|i: int| 0 <= i < lits.len() ==> !var_notified(notifications, var_of(#[trigger] lits[i] as int))
    &&& forall|i: int, j: int| 0 <= i < j < lits.len() ==> var_of(#[trigger] lits[i] as int) != var_of(#[trigger] lits[j] as int)
}

/// True iff `model` matches the assignment in `notifications`
pub open spec fn model_is_view(notifications: Seq<Notification>, model: Seq<i32>) -> bool {
    &&& forall|l: i32| #[trigger] model.contains(l) <==> lit_notified(notifications, l)
    &&& forall|i: int, j: int| 0 <= i < j < model.len() ==>
        var_of(#[trigger] model[i] as int) < var_of(#[trigger] model[j] as int)
}

/// The per-level assignments in `notifications`
pub open spec fn view_levels(notifications: Seq<Notification>) -> Seq<Seq<i32>>
    decreases notifications.len(),
{
    if notifications.len() == 0 {
        seq![Seq::<i32>::empty()]
    } else {
        let v = view_levels(notifications.drop_last());
        match notifications.last() {
            Notification::Assigned { lits } => v.update(v.len() - 1, v.last() + lits),
            Notification::NewLevel => v.push(Seq::<i32>::empty()),
            Notification::Backtrack { level } => if 0 <= level < v.len() { v.take(level + 1) } else { v },
        }
    }
}

/// True iff literal `lit` is assigned in `notifications`
pub open spec fn lit_notified(notifications: Seq<Notification>, lit: i32) -> bool {
    exists|k: int| 0 <= k < view_levels(notifications).len() && #[trigger] view_levels(notifications)[k].contains(lit)
}

/// True iff variable `v` is assigned in `notifications`
pub open spec fn var_notified(notifications: Seq<Notification>, v: int) -> bool {
    exists|l: i32| #[trigger] lit_notified(notifications, l) && var_of(l as int) == v
}

} // verus!
