// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Lemmas about the protocol.

use vstd::prelude::*;

verus! {

#[allow(unused_imports)]
use crate::specs::protocol::*;

/// True iff a running callback in `p`, if any, runs in its search state with a propagator connected.
/// It holds in every state reachable from `initial` by `transition`s
pub open spec fn protocol_wf(p: ProtocolState) -> bool {
    p.callback_in_progress matches Some(cb) ==> callback_state(p, cb) && p.external_propagator_connected
}

/// The initial state is well formed.
pub proof fn lemma_initial_wf(p: ProtocolState)
    requires
        initial(p),
    ensures
        protocol_wf(p),
{
}

/// Every step keeps `protocol_wf`.
pub proof fn lemma_step_wf(p: ProtocolState, e: Event, q: ProtocolState)
    requires
        protocol_wf(p),
        transition(p, e, q),
    ensures
        protocol_wf(q),
{
}

/// Every state reached from a well-formed one is well formed.
pub proof fn lemma_steps_wf(p: ProtocolState, es: Seq<Event>, q: ProtocolState)
    requires
        protocol_wf(p),
        steps(p, es, q),
    ensures
        protocol_wf(q),
    decreases es.len(),
{
    if es.len() > 0 {
        let m = choose|m: ProtocolState| steps(p, es.drop_last(), m) && #[trigger] transition(m, es.last(), q);
        lemma_steps_wf(p, es.drop_last(), m);
        lemma_step_wf(m, es.last(), q);
    }
}

/// No events lead from `p` to itself.
pub proof fn lemma_steps_none(p: ProtocolState)
    ensures
        steps(p, Seq::empty(), p),
{
}

/// One more step after `es` extends the run.
pub proof fn lemma_steps_push(p: ProtocolState, es: Seq<Event>, m: ProtocolState, e: Event, q: ProtocolState)
    requires
        steps(p, es, m),
        transition(m, e, q),
    ensures
        steps(p, es.push(e), q),
{
    let es2 = es.push(e);
    assert(es2.drop_last() =~= es);
    assert(steps(p, es2.drop_last(), m) && transition(m, es2.last(), q));
}

/// Each callback is made only in its IPASIR-UP state, with a propagator connected.
pub proof fn lemma_call_state(p: ProtocolState, cb: Callback, q: ProtocolState)
    requires
        transition(p, Event::Call { cb }, q),
    ensures
        p.external_propagator_connected,
        cb is Propagate ==> in_state(p, SearchState::Bcp),
        cb is AddReason ==> in_state(p, SearchState::Bcp) || in_state(p, SearchState::ConflictAnalysis),
        cb is AddExternal ==> in_state(p, SearchState::Learning),
        cb is Decide ==> in_state(p, SearchState::Decide),
        cb is CheckModel ==> in_state(p, SearchState::SolutionAnalysis),
{
}

/// User calls happen only between solves, except observing and `is_decision`, which a
/// propagator may also make during a callback; and the solver's own steps only while solving.
pub proof fn lemma_who_calls(p: ProtocolState, e: Event, q: ProtocolState)
    requires
        transition(p, e, q),
    ensures
        (e is AddClause || e is Assume || e is ResetAssumptions || e is Connect || e is Disconnect
            || e is ResetObserved || e is Solve) ==> idle(p),
        e is ConnectTracer ==> initial(p),
        (e is AddObserved || e is RemoveObserved || e is IsDecision) ==> idle(p) || p.callback_in_progress is Some,
        (e is Enter || e is Decide || e is Imply || e is Backjump || e is Forget || e is Answer)
            ==> p.solver_state is Solving && p.callback_in_progress is None,
{
}

} // verus!
