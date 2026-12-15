// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Lemmas about the notifications.

use vstd::prelude::*;

verus! {

#[allow(unused_imports)]
use ipasir_spec::notifications::*;

/// The view always has level 0.
pub proof fn lemma_view_len(notifications: Seq<Notification>)
    ensures
        view_levels(notifications).len() >= 1,
    decreases notifications.len(),
{
    if notifications.len() > 0 {
        lemma_view_len(notifications.drop_last());
    }
}

/// The view after one more notification.
pub proof fn lemma_view_push(notifications: Seq<Notification>, x: Notification)
    ensures
        view_levels(notifications).len() >= 1,
        view_levels(notifications.push(x)) == match x {
            Notification::Assigned { lits } =>
                view_levels(notifications).update(view_levels(notifications).len() - 1, view_levels(notifications).last() + lits),
            Notification::NewLevel => view_levels(notifications).push(Seq::<i32>::empty()),
            Notification::Backtrack { level } =>
                if 0 <= level < view_levels(notifications).len() { view_levels(notifications).take(level + 1) } else { view_levels(notifications) },
        },
{
    assert(notifications.push(x).drop_last() =~= notifications);
    lemma_view_len(notifications);
}

} // verus!
