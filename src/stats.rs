// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Solver counters and runtimes

use std::fmt;
use std::time::{Duration, Instant};
use vstd::prelude::verus;

/// A phase of solving whose runtime is accumulated separately.
///
/// To track another phase: add a variant, list it in [`Segment::ALL`], give it
/// a label in [`Segment::label`], and accumulate into it at the call site with
/// `stats.add_time(Segment::Something, started.elapsed())`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Segment {
    /// Unit propagation
    Propagate,
    /// Learned-clause database reduction, including garbage collection
    Reduce,
    /// Garbage collection of the clause arena
    Collect,
}

impl Segment {
    pub const ALL: [Segment; 3] = [Segment::Propagate, Segment::Reduce, Segment::Collect];

    const COUNT: usize = Segment::ALL.len();

    /// The labels are how "segments" show up in the output
    pub fn label(self) -> &'static str {
        match self {
            Segment::Propagate => "propagation",
            Segment::Reduce => "reduction",
            Segment::Collect => "collection",
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Stats {
    /// Conflicts reached during search, whether a clause falsified by
    /// propagation or an external clause that arrived falsified.
    pub conflicts: u64,
    /// Branching decisions, whether chosen by the solver or by an external
    /// propagator. Assumptions are not counted.
    pub decisions: u64,
    /// Literals taken off the trail and propagated through their watch lists.
    pub propagations: u64,
    /// Clauses learned by conflict analysis.
    pub learned_clauses: u64,
    /// Reason clauses supplied by an external propagator.
    pub external_reasons: u64,
    /// Conflicts that backtracked one level instead of backjumping, because the jump was long.
    pub chrono_backtracks: u64,
    segments: [Duration; Segment::COUNT],
    created: Instant,
}

impl Stats {
    pub(crate) fn new() -> Stats {
        Stats {
            conflicts: 0,
            decisions: 0,
            propagations: 0,
            learned_clauses: 0,
            external_reasons: 0,
            chrono_backtracks: 0,
            segments: [Duration::ZERO; Segment::COUNT],
            created: Instant::now(),
        }
    }

    pub(crate) fn add_time(&mut self, segment: Segment, elapsed: Duration) {
        self.segments[segment as usize] += elapsed;
    }

    /// Count one propagation pass: `propagated` literals, a conflict if it found one, and the time
    /// since `started`.
    pub(crate) fn add_propagate(&mut self, propagated: u64, conflict: bool, started: Instant) {
        self.propagations += propagated;
        if conflict {
            self.conflicts += 1;
        }
        self.add_time(Segment::Propagate, started.elapsed());
    }

    /// Count the time since `started` as reduction.
    pub(crate) fn add_reduce(&mut self, started: Instant) {
        self.add_time(Segment::Reduce, started.elapsed());
    }

    /// Count the time since `started` as garbage collection.
    pub(crate) fn add_collect(&mut self, started: Instant) {
        self.add_time(Segment::Collect, started.elapsed());
    }

    /// Wall-clock time since the solver was created.
    pub fn total_runtime(&self) -> Duration {
        self.created.elapsed()
    }

    /// Time spent in `segment`.
    pub fn runtime(&self, segment: Segment) -> Duration {
        self.segments[segment as usize]
    }

    /// `count` as a rate over [`Stats::total_runtime`], or 0 before any time has passed.
    pub fn per_second(&self, count: u64) -> f64 {
        per_second(count, self.total_runtime())
    }

    /// The stats as `c` comment lines
    pub fn report(&self) -> String {
        self.to_string()
    }
}

impl fmt::Display for Stats {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let total = self.total_runtime();
        let rate = |count| Some(per_second(count, total));
        write_count(f, "conflicts", self.conflicts, rate(self.conflicts))?;
        write_count(f, "decisions", self.decisions, rate(self.decisions))?;
        write_count(
            f,
            "propagations",
            self.propagations,
            rate(self.propagations),
        )?;
        write_count(f, "learned clauses", self.learned_clauses, None)?;
        write_count(f, "external reasons", self.external_reasons, None)?;
        write_count(f, "chrono backtracks", self.chrono_backtracks, None)?;
        write_runtime(f, "total", total, None)?;
        writeln!(f, "c runtime segments:")?;
        for segment in Segment::ALL {
            let elapsed = self.runtime(segment);
            let share = if total.is_zero() {
                0.0
            } else {
                elapsed.as_secs_f64() / total.as_secs_f64() * 100.0
            };
            write_runtime(f, segment.label(), elapsed, Some(share))?;
        }
        Ok(())
    }
}

fn per_second(count: u64, total: Duration) -> f64 {
    if total.is_zero() {
        0.0
    } else {
        count as f64 / total.as_secs_f64()
    }
}

fn write_count(
    f: &mut fmt::Formatter<'_>,
    label: &str,
    value: u64,
    per_second: Option<f64>,
) -> fmt::Result {
    write!(f, "c {:<22}{value:>12}", format!("{label}:"))?;
    match per_second {
        Some(rate) => writeln!(f, "  {rate:>12.1} per second"),
        None => writeln!(f),
    }
}

fn write_runtime(
    f: &mut fmt::Formatter<'_>,
    label: &str,
    elapsed: Duration,
    share: Option<f64>,
) -> fmt::Result {
    write!(
        f,
        "c {:<22}{:>11.3} s",
        format!("{label} runtime:"),
        elapsed.as_secs_f64()
    )?;
    match share {
        Some(share) => writeln!(f, "  ({share:>5.1}%)"),
        None => writeln!(f),
    }
}

verus! {

/// Opaque to Verus.
#[verifier::external_type_specification]
#[verifier::external_body]
#[allow(dead_code, unreachable_pub)]
pub struct ExStats(Stats);

/// Opaque to Verus.
#[verifier::external_type_specification]
#[verifier::external_body]
#[allow(dead_code, unreachable_pub)]
pub struct ExInstant(Instant);

// These claim nothing: the counters and timers are only reported.
#[allow(unsafe_code)]
pub assume_specification[ Instant::now ]() -> Instant;

#[allow(unsafe_code)]
pub(crate) assume_specification[ Stats::new ]() -> Stats;

#[allow(unsafe_code)]
pub(crate) assume_specification[ Stats::add_propagate ](s: &mut Stats, propagated: u64, conflict: bool, started: Instant);

#[allow(unsafe_code)]
pub(crate) assume_specification[ Stats::add_reduce ](s: &mut Stats, started: Instant);

#[allow(unsafe_code)]
pub(crate) assume_specification[ Stats::add_collect ](s: &mut Stats, started: Instant);

} // verus!
