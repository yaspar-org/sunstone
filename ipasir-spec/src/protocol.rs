// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Specs related to the IPASIR-UP protocol

use crate::ipasir::IpasirState;
use vstd::prelude::*;

verus! {

pub enum SolverState {
    Idle(IpasirState),
    Solving(SearchState),
}

pub enum SearchState {
    Bcp,
    ConflictAnalysis,
    Learning,
    Decide,
    SolutionAnalysis,
}

pub ghost struct ProtocolState {
    pub solver_state: SolverState,
    pub callback_in_progress: Option<Callback>,
    pub external_propagator_connected: bool,
}

pub ghost enum Callback {
    Propagate,
    AddReason,
    AddExternal,
    Decide,
    CheckModel,
}

pub ghost enum Event {
    AddClause,
    Assume,
    ResetAssumptions,
    Connect,
    Disconnect,
    ConnectTracer,
    ResetObserved,
    Solve,
    AddObserved,
    RemoveObserved,
    IsDecision,
    ForceBacktrack,
    Enter { to: SearchState },
    Decide,
    Imply,
    Backjump,
    Forget,
    Answer { r: IpasirState },
    Notify,
    Call { cb: Callback },
    Return { cb: Callback },
}

/// Defines the transition relation for protocol states. Edges are labeled by events.
/// True iff event `e` can cause a transition from protocol state `p` to state `q`.
pub open spec fn transition(p: ProtocolState, e: Event, q: ProtocolState) -> bool {
    match e {
        Event::AddClause | Event::Assume | Event::ResetAssumptions => idle(p) && q == reset(p),
        Event::Connect => idle(p) && !p.external_propagator_connected && q == ProtocolState { external_propagator_connected: true, ..reset(p) },
        Event::Disconnect => idle(p) && p.external_propagator_connected && q == ProtocolState { external_propagator_connected: false, ..p },
        Event::ConnectTracer => initial(p) && q == p,
        Event::ResetObserved => idle(p) && p.external_propagator_connected && q == p,
        Event::Solve => idle(p) && q == ProtocolState { solver_state: SolverState::Solving(SearchState::Bcp), ..p },
        Event::AddObserved => p.external_propagator_connected && (idle(p) || p.callback_in_progress is Some)
            && (q == p || (idle(p) && q == reset(p))),
        Event::RemoveObserved => p.external_propagator_connected && (idle(p) || p.callback_in_progress is Some) && q == p,
        Event::IsDecision => (idle(p) || (p.external_propagator_connected && p.callback_in_progress is Some)) && q == p,
        Event::ForceBacktrack => (p.callback_in_progress == Some(Callback::Decide) || p.callback_in_progress == Some(Callback::CheckModel))
            && q == p,
        Event::Enter { to } => p.callback_in_progress is None && (p.solver_state matches SolverState::Solving(s) && search_state_transition(s, to))
            && q == ProtocolState { solver_state: SolverState::Solving(to), ..p },
        Event::Decide => p.callback_in_progress is None && in_state(p, SearchState::Decide) && q == p,
        Event::Imply => p.callback_in_progress is None && p.solver_state is Solving && !in_state(p, SearchState::SolutionAnalysis) && q == p,
        Event::Backjump | Event::Forget => p.callback_in_progress is None && p.solver_state is Solving && q == p,
        Event::Answer { r } => p.callback_in_progress is None && (p.solver_state matches SolverState::Solving(s) && search_to_idle_transition(s, r))
            && q == ProtocolState { solver_state: SolverState::Idle(r), ..p },
        Event::Notify => p.external_propagator_connected && p.callback_in_progress is None && q == p,
        Event::Call { cb } => call_ok(p, cb) && q == ProtocolState { callback_in_progress: Some(cb), ..p },
        Event::Return { cb } => p.callback_in_progress == Some(cb) && q == ProtocolState { callback_in_progress: None, ..p },
    }
}

/// True iff search is not currently ongoing and no callback is running
pub open spec fn idle(p: ProtocolState) -> bool {
    &&& p.solver_state is Idle
    &&& p.callback_in_progress is None
}

/// True iff search state `from` can transition to search state `to`
pub open spec fn search_state_transition(from: SearchState, to: SearchState) -> bool {
    ||| from == to
    ||| from is Bcp && (to is ConflictAnalysis || to is Learning || to is Decide)
    ||| from is ConflictAnalysis && to is Learning
    ||| from is Learning && (to is Bcp || to is Decide)
    ||| from is Decide && (to is Bcp || to is SolutionAnalysis)
    ||| from is SolutionAnalysis && to is Bcp
}

/// True iff the search state `r` can transition directly to the idle state `s`
pub open spec fn search_to_idle_transition(r: SearchState, s: IpasirState) -> bool {
    match s {
        IpasirState::Sat => r is SolutionAnalysis,
        IpasirState::Unsat => r is Bcp || r is ConflictAnalysis || r is Decide,
        IpasirState::Unknown => true,
    }
}

/// True iff `p` is a valid initial state for a new solver
pub open spec fn initial(p: ProtocolState) -> bool {
    &&& p.solver_state == SolverState::Idle(IpasirState::Unknown)
    &&& !p.external_propagator_connected
    &&& p.callback_in_progress is None
}

/// True iff the solver is solving in `p` in search state `s`
pub open spec fn in_state(p: ProtocolState, s: SearchState) -> bool {
    p.solver_state == SolverState::Solving(s)
}

pub open spec fn reset(p: ProtocolState) -> ProtocolState {
    ProtocolState { solver_state: SolverState::Idle(IpasirState::Unknown), ..p }
}

/// True iff `p` is in the search state where callback `cb` can happen
pub open spec fn callback_state(p: ProtocolState, cb: Callback) -> bool {
    match cb {
        Callback::Propagate => in_state(p, SearchState::Bcp),
        Callback::AddReason => in_state(p, SearchState::Bcp) || in_state(p, SearchState::ConflictAnalysis),
        Callback::AddExternal => in_state(p, SearchState::Learning),
        Callback::Decide => in_state(p, SearchState::Decide),
        Callback::CheckModel => in_state(p, SearchState::SolutionAnalysis),
    }
}

/// True iff the solver can run the callback `cb` in protocol state `p`
pub open spec fn call_ok(p: ProtocolState, cb: Callback) -> bool {
    &&& p.external_propagator_connected
    &&& p.callback_in_progress is None
    &&& callback_state(p, cb)
}

/// True iff protocol state `p` can follow sequence of events `es` to get to state `q`
pub open spec fn steps(p: ProtocolState, es: Seq<Event>, q: ProtocolState) -> bool
    decreases es.len(),
{
    if es.len() == 0 {
        p == q
    } else {
        exists|m: ProtocolState| steps(p, es.drop_last(), m) && #[trigger] transition(m, es.last(), q)
    }
}

} // verus!
