// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Lemmas for `src/internal/decide.rs`.

use vstd::prelude::*;

verus! {

#[allow(unused_imports)]
use crate::internal::*;
#[allow(unused_imports)]
use crate::internal::decide::*;
#[allow(unused_imports)]
use crate::internal::Internal;
#[allow(unused_imports)]
use crate::internal::incremental::IncrementalState;
#[allow(unused_imports)]
use crate::incremental::ExternalPropagator;
#[allow(unused_imports)]
use ipasir_spec::notifications::*;
#[allow(unused_imports)]
use crate::proof::notifications::*;
#[allow(unused_imports)]
use crate::internal::assignment::*;
#[allow(unused_imports)]
use crate::internal::heap::*;

impl Internal {
    /// Opening a level (`s1`'s assignment, from `a0`) keeps the trail, its levels and reasons. If
    /// the propagator was told (`told`), `self` is the state it was told about, with the trail
    /// `a0`, and the new level is part of what it was told.
    pub(crate) proof fn lemma_level_opened(&self, a0: &Assignment, s1: &Internal, notifications: Seq<ipasir_spec::notifications::Notification>, told: bool)
        requires
            asg_wf(a0),
            s1.assignment.open_level_post(a0),
            told ==> {
                &&& self.assignment == *a0
                &&& self.notif_inv(notifications)
                &&& !self.notifications_pending_spec()
                &&& self.incremental.notified_level == cur_level_view(&self.assignment)
                &&& s1.incremental == (IncrementalState { notified_level: s1.incremental.notified_level, ..self.incremental })
                &&& s1.incremental.notified_level == self.incremental.notified_level + 1
            },
        ensures
            trail_levels(&s1.assignment) == trail_levels(a0),
            trail_reasons(&s1.assignment) == trail_reasons(a0),
            told ==> s1.notif_inv(notifications.push(ipasir_spec::notifications::Notification::NewLevel)),
    {
        lemma_asg_facts(a0);
        assert(trail_levels(&s1.assignment) =~= trail_levels(a0));
        assert(trail_reasons(&s1.assignment) =~= trail_reasons(a0));
        if told {
            lemma_asg_facts(&self.assignment);
            self.lemma_notif_new_level(s1, notifications);
        }
    }
}

} // verus!
