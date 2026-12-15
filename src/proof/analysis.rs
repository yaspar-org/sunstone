// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Specs and lemmas for the bookkeeping of conflict analysis (`src/cdcl/analyze.rs`).

use vstd::prelude::*;

verus! {

#[allow(unused_imports)]
use crate::specs::satisfiability::*;
#[allow(unused_imports)]
use super::consistency::*;
#[allow(unused_imports)]
use super::refutation::*;
#[allow(unused_imports)]
use super::closure::*;
#[allow(unused_imports)]
use super::rup::*;
#[allow(unused_imports)]
use crate::specs::proof_semantics::*;
#[allow(unused_imports)]
use super::equisat::*;
#[allow(unused_imports)]
use crate::proof_log::ProofStep;

/// Some position of `s` holds variable `v`.
pub open spec fn marked(trail: Seq<int>, s: Set<int>, v: int) -> bool {
    exists|j: int| #[trigger] s.contains(j) && 0 <= j < trail.len() && abs_lit(trail[j]) == v
}

/// A literal of the clause being folded is the pivot, or is false by a marked position below the
/// bound.
pub open spec fn folded(trail: Seq<int>, s: Set<int>, bound: int, has_pivot: bool, pivot_lit: int, m: int) -> bool {
    (has_pivot && m == pivot_lit)
        || exists|j: int| #[trigger] s.contains(j) && 0 <= j < bound && m == -trail[j]
}

/// What conflict analysis establishes about its output: the learned clause `c` and the citations
/// `ants` come from a closure of the trail for conflict clause `k`.
pub open spec fn learn_justified(
    trail: Seq<int>,
    reasons: Seq<int>,
    db: Seq<ClauseEntry>,
    k: int,
    c: Seq<int>,
    ants: Seq<i64>,
) -> bool {
    exists|s: Set<int>, x: Set<int>, rpos: Seq<int>|
        #![trigger closed(trail, reasons, db, k, s, x), closure_ants(db, reasons, k, rpos)]
        {
            &&& closed(trail, reasons, db, k, s, x)
            &&& strictly_inc(rpos)
            &&& forall|r: int| #[trigger] rpos.contains(r) <==> (x.contains(r) && !s.contains(r))
            &&& learns_exactly(trail, s, c)
            &&& ants == closure_ants(db, reasons, k, rpos)
        }
}

/// When `c` and `ants` are justified (`learn_justified`), every ID in `ants` is the ID of a live
/// clause: the reason of a trail position (live, as the trail is sound), or the conflict clause `k`.
pub proof fn lemma_justified_ants_live(
    trail: Seq<int>,
    reasons: Seq<int>,
    db: Seq<ClauseEntry>,
    k: int,
    c: Seq<int>,
    ants: Seq<i64>,
)
    requires
        trail_sound(trail, reasons, db),
        learn_justified(trail, reasons, db, k, c, ants),
        0 <= k < db.len(),
        !db[k].deleted,
    ensures
        forall|m: int| 0 <= m < ants.len() ==> exists|ci: int| 0 <= ci < db.len() && !(#[trigger] db[ci]).deleted
            && #[trigger] ants[m] == db[ci].id as i64,
{
    let (s, x, rpos) = choose|s: Set<int>, x: Set<int>, rpos: Seq<int>| {
        &&& #[trigger] closed(trail, reasons, db, k, s, x)
        &&& #[trigger] strictly_inc(rpos)
        &&& forall|r: int| #[trigger] rpos.contains(r) <==> (x.contains(r) && !s.contains(r))
        &&& learns_exactly(trail, s, c)
        &&& ants == closure_ants(db, reasons, k, rpos)
    };
    assert forall|m: int| 0 <= m < ants.len() implies exists|ci: int| 0 <= ci < db.len() && !(#[trigger] db[ci]).deleted
        && #[trigger] ants[m] == db[ci].id as i64 by {
        if m < rpos.len() {
            let r = rpos[m];
            assert(rpos.contains(r));
            assert(x.contains(r) && !s.contains(r));
            assert(just_ok(trail, reasons, db, x, r));
            assert(reasons[r] != -1);
            assert(reason_ok(trail, reasons, db, r));
            assert(ants[m] == db[reasons[r]].id as i64);
        } else {
            assert(ants[m] == db[k].id as i64);
        }
    }
}

/// On a trail of distinct variables, a variable names at most one position.
pub proof fn lemma_pos_unique(trail: Seq<int>, a: int, b: int)
    requires
        forall|i: int, j: int| 0 <= i < trail.len() && 0 <= j < trail.len() && i != j ==>
            #[trigger] trail[i] != (#[trigger] trail[j]) && trail[i] != -trail[j],
        0 <= a < trail.len(),
        0 <= b < trail.len(),
        abs_lit(trail[a]) == abs_lit(trail[b]),
    ensures
        a == b,
{
}

/// Reversing the citations of positions found in decreasing order gives `closure_ants` for the
/// increasing order.
pub proof fn lemma_reverse_ants(
    db: Seq<ClauseEntry>,
    reasons: Seq<int>,
    k: int,
    rp: Seq<int>,
    ids: Seq<i64>,
)
    requires
        forall|a: int, b: int| 0 <= a < b < rp.len() ==> rp[a] > rp[b],
        ids.len() == rp.len(),
        forall|m: int| 0 <= m < rp.len() ==> #[trigger] ids[m] == db[reasons[rp[m]]].id as i64,
    ensures
        strictly_inc(rp.reverse()),
        ids.reverse().push(db[k].id as i64) == closure_ants(db, reasons, k, rp.reverse()),
{
    let n = rp.len();
    assert(rp.reverse().len() == n);
    assert forall|a: int, b: int| 0 <= a < b < n implies rp.reverse()[a] < rp.reverse()[b] by {
        assert(rp.reverse()[a] == rp[n - 1 - a]);
        assert(rp.reverse()[b] == rp[n - 1 - b]);
    }
    assert(ids.reverse().push(db[k].id as i64) =~= closure_ants(db, reasons, k, rp.reverse())) by {
        assert forall|m: int| 0 <= m < n implies
            #[trigger] ids.reverse()[m] == db[reasons[rp.reverse()[m]]].id as i64 by {
            assert(ids.reverse()[m] == ids[n - 1 - m]);
            assert(rp.reverse()[m] == rp[n - 1 - m]);
        }
    }
}

/// `view_clause` of a pushed literal.
pub proof fn lemma_view_clause_push(c: Seq<i32>, l: i32)
    ensures
        view_clause(c.push(l)) =~= view_clause(c).push(l as int),
{
}

/// Justification only needs the positions it points at, so more positions never hurt.
pub proof fn lemma_just_mono(
    trail: Seq<int>,
    reasons: Seq<int>,
    db: Seq<ClauseEntry>,
    x: Set<int>,
    y: Set<int>,
    i: int,
)
    requires
        just_ok(trail, reasons, db, x, i),
        x.subset_of(y),
    ensures
        just_ok(trail, reasons, db, y, i),
{
    assert forall|m: int| #[trigger] db[reasons[i]].lits.contains(m) && m != trail[i] implies
        covered(trail, y, i, m) by {
        assert(covered(trail, x, i, m));
        let j = choose|j: int| 0 <= j < i && #[trigger] x.contains(j) && m == -trail[j];
        assert(y.contains(j));
    }
}

/// Coverage only needs the positions it points at, so more positions never hurt.
pub proof fn lemma_covered_mono(trail: Seq<int>, x: Set<int>, y: Set<int>, below: int, m: int)
    requires
        covered(trail, x, below, m),
        x.subset_of(y),
    ensures
        covered(trail, y, below, m),
{
    let j = choose|j: int| 0 <= j < below && #[trigger] x.contains(j) && m == -trail[j];
    assert(y.contains(j));
}

/// What the resolution loop establishes at its exit: the position sets `s` and `x` form a closure
/// whose learned clause is `c`, resolved on the positions `rp` (in decreasing order) with
/// citations `ids`.
pub open spec fn analysis_done(
    trail: Seq<int>,
    reasons: Seq<int>,
    db: Seq<ClauseEntry>,
    k: int,
    c: Seq<int>,
    rp: Seq<int>,
    ids: Seq<i64>,
) -> bool {
    exists|s: Set<int>, x: Set<int>|
        #![trigger closed(trail, reasons, db, k, s, x)]
        {
            &&& closed(trail, reasons, db, k, s, x)
            &&& forall|a: int, b: int| 0 <= a < b < rp.len() ==> rp[a] > rp[b]
            &&& forall|r: int| #[trigger] rp.contains(r) <==> (x.contains(r) && !s.contains(r))
            &&& learns_exactly(trail, s, c)
            &&& ids.len() == rp.len()
            &&& forall|m: int| 0 <= m < rp.len() ==> #[trigger] ids[m] == db[reasons[rp[m]]].id as i64
        }
}

/// The loop's exit state gives the final justification, after reversing the citations.
pub proof fn lemma_done_justified(
    trail: Seq<int>,
    reasons: Seq<int>,
    db: Seq<ClauseEntry>,
    k: int,
    c: Seq<int>,
    rp: Seq<int>,
    ids: Seq<i64>,
)
    requires
        analysis_done(trail, reasons, db, k, c, rp, ids),
    ensures
        learn_justified(trail, reasons, db, k, c, ids.reverse().push(db[k].id as i64)),
{
    let (s, x) = choose|s: Set<int>, x: Set<int>| {
        &&& closed(trail, reasons, db, k, s, x)
        &&& forall|a: int, b: int| 0 <= a < b < rp.len() ==> rp[a] > rp[b]
        &&& forall|r: int| #[trigger] rp.contains(r) <==> (x.contains(r) && !s.contains(r))
        &&& learns_exactly(trail, s, c)
        &&& ids.len() == rp.len()
        &&& forall|m: int| 0 <= m < rp.len() ==> #[trigger] ids[m] == db[reasons[rp[m]]].id as i64
    };
    lemma_reverse_ants(db, reasons, k, rp, ids);
    let rpos = rp.reverse();
    assert forall|r: int| #[trigger] rpos.contains(r) <==> (x.contains(r) && !s.contains(r)) by {
        if rpos.contains(r) {
            let m = choose|m: int| 0 <= m < rpos.len() && rpos[m] == r;
            assert(rpos[m] == rp[rp.len() - 1 - m]);
            assert(rp.contains(r));
        }
        if x.contains(r) && !s.contains(r) {
            assert(rp.contains(r));
            let m = choose|m: int| 0 <= m < rp.len() && rp[m] == r;
            assert(rpos[rp.len() - 1 - m] == rp[m]);
        }
    }
    assert(closure_ants(db, reasons, k, rpos) == ids.reverse().push(db[k].id as i64));
}

/// Stamping variable `v` with `g` keeps "stamp is `g` exactly when the variable is marked" once
/// the position `jp` of `v` joins the marked set.
pub proof fn lemma_mark_stamps(
    trail: Seq<int>,
    sm: Set<int>,
    jp: int,
    stamps0: Seq<u32>,
    stamps1: Seq<u32>,
    v: int,
    g: u32,
)
    requires
        0 <= jp < trail.len(),
        abs_lit(trail[jp]) == v,
        0 <= v < stamps0.len(),
        stamps1 == stamps0.update(v, g),
        forall|u: int| 0 <= u < stamps0.len() ==> ((#[trigger] stamps0[u] == g) <==> marked(trail, sm, u)),
    ensures
        forall|u: int| 0 <= u < stamps1.len() ==> ((#[trigger] stamps1[u] == g) <==> marked(trail, sm.insert(jp), u)),
{
    assert forall|u: int| 0 <= u < stamps1.len() implies
        ((#[trigger] stamps1[u] == g) <==> marked(trail, sm.insert(jp), u)) by {
        if u == v {
            assert(sm.insert(jp).contains(jp));
        } else {
            assert(stamps1[u] == stamps0[u]);
            if marked(trail, sm.insert(jp), u) {
                let j = choose|j: int| #[trigger] sm.insert(jp).contains(j) && 0 <= j < trail.len() && abs_lit(trail[j]) == u;
                assert(j != jp);
                assert(sm.contains(j));
            }
            if marked(trail, sm, u) {
                let j = choose|j: int| #[trigger] sm.contains(j) && 0 <= j < trail.len() && abs_lit(trail[j]) == u;
                assert(sm.insert(jp).contains(j));
            }
        }
    }
}

/// Stamping variable `pv` with `g - 1` keeps the same equivalence once its (only) position `ti`
/// leaves the marked set.
pub proof fn lemma_unmark_stamps(
    trail: Seq<int>,
    sm: Set<int>,
    ti: int,
    stamps0: Seq<u32>,
    stamps1: Seq<u32>,
    pv: int,
    g: u32,
)
    requires
        forall|i: int, j: int| 0 <= i < trail.len() && 0 <= j < trail.len() && i != j ==>
            #[trigger] trail[i] != (#[trigger] trail[j]) && trail[i] != -trail[j],
        g >= 1,
        0 <= ti < trail.len(),
        sm.contains(ti),
        abs_lit(trail[ti]) == pv,
        0 <= pv < stamps0.len(),
        stamps1 == stamps0.update(pv, (g - 1) as u32),
        forall|u: int| 0 <= u < stamps0.len() ==> ((#[trigger] stamps0[u] == g) <==> marked(trail, sm, u)),
    ensures
        forall|u: int| 0 <= u < stamps1.len() ==> ((#[trigger] stamps1[u] == g) <==> marked(trail, sm.remove(ti), u)),
{
    assert forall|u: int| 0 <= u < stamps1.len() implies
        ((#[trigger] stamps1[u] == g) <==> marked(trail, sm.remove(ti), u)) by {
        if u == pv {
            assert(stamps1[u] != g);
            if marked(trail, sm.remove(ti), u) {
                let j = choose|j: int| #[trigger] sm.remove(ti).contains(j) && 0 <= j < trail.len() && abs_lit(trail[j]) == u;
                lemma_pos_unique(trail, j, ti);
            }
        } else {
            assert(stamps1[u] == stamps0[u]);
            if marked(trail, sm.remove(ti), u) {
                let j = choose|j: int| #[trigger] sm.remove(ti).contains(j) && 0 <= j < trail.len() && abs_lit(trail[j]) == u;
                assert(sm.contains(j));
            }
            if marked(trail, sm, u) {
                let j = choose|j: int| #[trigger] sm.contains(j) && 0 <= j < trail.len() && abs_lit(trail[j]) == u;
                if j == ti {
                    assert(abs_lit(trail[ti]) == u);
                }
                assert(sm.remove(ti).contains(j));
            }
        }
    }
}

/// Folded literals stay folded as the marked set grows.
pub proof fn lemma_folded_mono(
    trail: Seq<int>,
    s: Set<int>,
    s2: Set<int>,
    bound: int,
    has_pivot: bool,
    pivot_lit: int,
    m: int,
)
    requires
        folded(trail, s, bound, has_pivot, pivot_lit, m),
        s.subset_of(s2),
    ensures
        folded(trail, s2, bound, has_pivot, pivot_lit, m),
{
    if !(has_pivot && m == pivot_lit) {
        let j = choose|j: int| #[trigger] s.contains(j) && 0 <= j < bound && m == -trail[j];
        assert(s2.contains(j));
    }
}

/// A justified learned clause is a proper LRUP step against the proof's clauses.
pub proof fn lemma_learn_justified_rup(
    steps: Seq<ProofStep>,
    db: Seq<ClauseEntry>,
    trail: Seq<int>,
    reasons: Seq<int>,
    k: int,
    c: Seq<int>,
    ants: Seq<i64>,
)
    requires
        consistent(db, steps),
        proof_clauses(steps).len() <= i64::MAX,
        trail_sound(trail, reasons, db),
        learn_justified(trail, reasons, db, k, c, ants),
    ensures
        proper_lrup_step(proof_clauses(steps), c, ants),
{
    let (s, x, rpos) = choose|s: Set<int>, x: Set<int>, rpos: Seq<int>| {
        &&& #[trigger] closed(trail, reasons, db, k, s, x)
        &&& #[trigger] strictly_inc(rpos)
        &&& forall|r: int| #[trigger] rpos.contains(r) <==> (x.contains(r) && !s.contains(r))
        &&& learns_exactly(trail, s, c)
        &&& ants == closure_ants(db, reasons, k, rpos)
    };
    lemma_closure_rup(steps, db, trail, reasons, k, s, x, rpos, c, ants);
}

/// The assumptions about conflict analysis can be met, and its output is a real clause: decision
/// `1`, propagation `2` by `{-1, 2}`, conflict `{-1, -2}`. Resolving on `2` learns `{-1}`, citing
/// the reason of `2` and then the conflict.
pub proof fn a_concrete_learned_clause_exists()
    ensures
        exists|trail: Seq<int>, reasons: Seq<int>, db: Seq<ClauseEntry>|
            #![trigger trail_sound(trail, reasons, db)]
            trail_sound(trail, reasons, db)
                && learn_justified(trail, reasons, db, 1, seq![-1int], seq![1i64, 2i64]),
{
    let trail = seq![1int, 2int];
    let reasons = seq![-1int, 0int];
    let db = seq![
        ClauseEntry { lits: seq![-1int, 2int], id: 1, deleted: false, learned: false },
        ClauseEntry { lits: seq![-1int, -2int], id: 2, deleted: false, learned: false },
    ];
    assert(db[0].lits[0] == -1 && db[0].lits[1] == 2);
    assert(db[1].lits[0] == -1 && db[1].lits[1] == -2);
    assert(db[0].lits.contains(2int));
    assert(db[0].lits.contains(-1int));
    assert(db[1].lits.contains(-1int));
    assert(db[1].lits.contains(-2int));
    assert(reason_ok(trail, reasons, db, 1)) by {
        assert forall|l: int| db[0].lits.contains(l) && l != trail[1] implies
            exists|j: int| 0 <= j < 1 && #[trigger] trail[j] == -l by {
            let k = choose|k: int| 0 <= k < db[0].lits.len() && db[0].lits[k] == l;
            assert(k == 0);
            assert(trail[0] == -l);
        }
    }
    assert(trail_sound(trail, reasons, db));
    let s = set![0int];
    let x = set![0int, 1int];
    let rpos = seq![1int];
    let c = seq![-1int];
    assert(s.subset_of(x));
    assert(closed(trail, reasons, db, 1, s, x)) by {
        assert forall|m: int| #[trigger] db[1].lits.contains(m) implies covered(trail, x, 2, m) by {
            let k = choose|k: int| 0 <= k < db[1].lits.len() && db[1].lits[k] == m;
            if k == 0 {
                assert(x.contains(0int) && m == -trail[0]);
            } else {
                assert(k == 1);
                assert(x.contains(1int) && m == -trail[1]);
            }
        }
        assert forall|i: int| #[trigger] x.contains(i) && !s.contains(i) implies just_ok(trail, reasons, db, x, i) by {
            assert(i == 1);
            assert forall|m: int| #[trigger] db[reasons[i]].lits.contains(m) && m != trail[i] implies
                covered(trail, x, i, m) by {
                let k = choose|k: int| 0 <= k < db[0].lits.len() && db[0].lits[k] == m;
                assert(k == 0);
                assert(x.contains(0int) && m == -trail[0]);
            }
        }
    }
    assert(strictly_inc(rpos));
    assert forall|r: int| #[trigger] rpos.contains(r) <==> (x.contains(r) && !s.contains(r)) by {
        if rpos.contains(r) {
            let m = choose|m: int| 0 <= m < rpos.len() && rpos[m] == r;
            assert(r == 1);
        }
        if x.contains(r) && !s.contains(r) {
            assert(r == 1);
            assert(rpos[0] == 1);
        }
    }
    assert(learns_exactly(trail, s, c)) by {
        assert(c[0] == -1int);
        assert(c.contains(-1int));
        assert forall|m: int| #[trigger] c.contains(m) implies exists|j: int| #[trigger] s.contains(j) && m == -trail[j] by {
            assert(m == -1);
            assert(s.contains(0int) && m == -trail[0]);
        }
    }
    assert(closure_ants(db, reasons, 1, rpos) =~= seq![1i64, 2i64]);
}

/// A set of positions below `n` has at most `n` elements.
pub proof fn lemma_positions_len(s: Set<int>, n: int)
    requires
        n >= 0,
        forall|j: int| #[trigger] s.contains(j) ==> 0 <= j < n,
    ensures
        s.len() <= n,
{
    let r = Set::<int>::range(0, n);
    vstd::set_lib::range_set_properties::<int>(0, n);
    assert(s.subset_of(r));
    vstd::set_lib::lemma_len_subset(s, r);
}

/// The first UIP is reached: the marked positions and `xs` are the closure, and the learned
/// clause (the earlier literals plus the UIP's negation) is exactly its clause.
pub proof fn lemma_uip_done(
    trail: Seq<int>,
    smf: Set<int>,
    psf: Set<int>,
    xs: Set<int>,
    ti: int,
    learned_in: Seq<i32>,
    learned: Seq<i32>,
)
    requires
        psf.subset_of(smf),
        smf.subset_of(xs),
        forall|j: int| #[trigger] xs.contains(j) ==> 0 <= j < trail.len(),
        psf.contains(ti),
        psf.remove(ti).len() == 0,
        forall|m: int| #[trigger] view_clause(learned_in).contains(m) <==>
            exists|j: int| #![trigger smf.contains(j)] #![trigger psf.contains(j)] smf.contains(j) && !psf.contains(j) && m == -trail[j],
        learned == learned_in.push((-trail[ti]) as i32),
        -trail[ti] == (-trail[ti]) as i32,
    ensures
        learns_exactly(trail, smf, view_clause(learned)),
        forall|m: int| #[trigger] view_clause(learned).contains(m) ==>
            exists|j: int| 0 <= j < trail.len() && m == -trail[j],
{
    let ps = psf.remove(ti);
    lemma_view_clause_push(learned_in, (-trail[ti]) as i32);
    let nl = view_clause(learned_in).len() as int;
    assert(view_clause(learned)[nl] == -trail[ti]);
    assert forall|j: int| psf.contains(j) implies j == ti by {
        if j != ti {
            assert(ps.contains(j));
            vstd::set::lemma_set_contains_len(ps, j);
        }
    }
    assert forall|j: int| #[trigger] smf.contains(j) implies view_clause(learned).contains(-trail[j]) by {
        if psf.contains(j) {
            assert(j == ti);
        } else {
            assert(view_clause(learned_in).contains(-trail[j]));
            let t = choose|t: int| 0 <= t < view_clause(learned_in).len()
                && view_clause(learned_in)[t] == -trail[j];
            assert(view_clause(learned)[t] == view_clause(learned_in)[t]);
        }
    }
    assert forall|m: int| #[trigger] view_clause(learned).contains(m) implies
        exists|j: int| #[trigger] smf.contains(j) && m == -trail[j] by {
        let t = choose|t: int| 0 <= t < view_clause(learned).len() && view_clause(learned)[t] == m;
        if t == nl {
            assert(m == -trail[ti]);
            assert(smf.contains(ti));
        } else {
            assert(view_clause(learned_in)[t] == m);
            assert(view_clause(learned_in).contains(m));
            let j = choose|j: int| #![trigger smf.contains(j)] #![trigger psf.contains(j)] smf.contains(j) && !psf.contains(j) && m == -trail[j];
        }
    }
    assert forall|m: int| #[trigger] view_clause(learned).contains(m) implies
        exists|j: int| 0 <= j < trail.len() && m == -trail[j] by {
        let j = choose|j: int| #[trigger] smf.contains(j) && m == -trail[j];
        assert(xs.contains(j));
    }
}

/// Resolving on position `ti` moves it from the marked to the resolved positions, keeping the
/// resolved list decreasing and the justification of every earlier resolved position.
pub proof fn lemma_resolve_rp(
    trail: Seq<int>,
    reasons: Seq<int>,
    db: Seq<ClauseEntry>,
    rpf: Seq<int>,
    smf: Set<int>,
    psf: Set<int>,
    xs: Set<int>,
    ti: int,
    ti_start: int,
)
    requires
        forall|a: int, b: int| 0 <= a < b < rpf.len() ==> rpf[a] > rpf[b],
        forall|r: int| #[trigger] rpf.contains(r) <==> (xs.contains(r) && !smf.contains(r)),
        forall|r: int| #[trigger] rpf.contains(r) ==> r >= ti_start,
        forall|j: int| #[trigger] psf.contains(j) ==> j < ti_start,
        forall|j: int| ti < j < ti_start ==> !psf.contains(j),
        ti < ti_start,
        smf.contains(ti),
        smf.subset_of(xs),
        forall|i: int| #[trigger] xs.contains(i) && !smf.contains(i) ==> just_ok(trail, reasons, db, xs, i),
    ensures
        ({
            let rp = rpf.push(ti);
            let sm = smf.remove(ti);
            let ps = psf.remove(ti);
            &&& rp.last() == ti
            &&& forall|a: int, b: int| 0 <= a < b < rp.len() ==> rp[a] > rp[b]
            &&& forall|r: int| #[trigger] rp.contains(r) <==> (xs.contains(r) && !sm.contains(r))
            &&& forall|j: int| #[trigger] ps.contains(j) ==> j < ti
            &&& forall|r: int| #[trigger] rp.contains(r) ==> r >= ti
            &&& forall|i: int| #[trigger] xs.contains(i) && !sm.contains(i) && i != rp.last() ==>
                just_ok(trail, reasons, db, xs, i)
        }),
{
    let rp = rpf.push(ti);
    let sm = smf.remove(ti);
    let ps = psf.remove(ti);
    assert forall|a: int, b: int| 0 <= a < b < rp.len() implies rp[a] > rp[b] by {
        if b == rpf.len() as int {
            assert(rpf.contains(rpf[a]));
        }
    }
    assert forall|r: int| #[trigger] rp.contains(r) <==> (xs.contains(r) && !sm.contains(r)) by {
        if r == ti {
            assert(rp[rpf.len() as int] == ti);
            assert(rp.contains(ti));
            assert(xs.contains(ti));
            assert(!sm.contains(ti));
        } else {
            if rp.contains(r) {
                let idx = choose|idx: int| 0 <= idx < rp.len() && rp[idx] == r;
                assert(idx < rpf.len());
                assert(rpf[idx] == r);
                assert(rpf.contains(r));
            }
            if xs.contains(r) && !sm.contains(r) {
                assert(rpf.contains(r));
                let idx = choose|idx: int| 0 <= idx < rpf.len() && rpf[idx] == r;
                assert(rp[idx] == r);
            }
        }
    }
    assert forall|j: int| #[trigger] ps.contains(j) implies j < ti by {
        assert(psf.contains(j));
    }
    assert forall|r: int| #[trigger] rp.contains(r) implies r >= ti by {
        if r != ti {
            let idx = choose|idx: int| 0 <= idx < rp.len() && rp[idx] == r;
            assert(rpf[idx] == r);
            assert(rpf.contains(r));
        }
    }
}

/// After folding the current clause, every resolved position is justified (including the pivot
/// whose reason was just folded), the conflict clause is covered, and at the start a pending
/// position exists (the conflict clause's literal at the current level).
pub proof fn lemma_fold_done(
    trail: Seq<int>,
    reasons: Seq<int>,
    db: Seq<ClauseEntry>,
    levels: Seq<int>,
    cur: int,
    k: int,
    ci: int,
    rp: Seq<int>,
    smf: Set<int>,
    psf: Set<int>,
    xs: Set<int>,
    bound: int,
    has_piv: bool,
    pivot_lit: int,
)
    requires
        forall|i: int, j: int| 0 <= i < trail.len() && 0 <= j < trail.len() && i != j ==>
            #[trigger] trail[i] != (#[trigger] trail[j]) && trail[i] != -trail[j],
        0 <= ci < db.len(),
        0 <= k < db.len(),
        bound <= trail.len(),
        smf.subset_of(xs),
        psf.subset_of(smf),
        forall|j: int| #[trigger] smf.contains(j) ==> (psf.contains(j) <==> levels[j] == cur),
        forall|t: int| 0 <= t < db[ci].lits.len() ==>
            #[trigger] folded(trail, smf, bound, has_piv, pivot_lit, db[ci].lits[t]),
        forall|i: int| #[trigger] xs.contains(i) && !smf.contains(i)
            && (rp.len() == 0 || i != rp.last()) ==> just_ok(trail, reasons, db, xs, i),
        has_piv == (rp.len() > 0),
        has_piv ==> {
            &&& reasons[rp.last()] == ci
            &&& pivot_lit == trail[rp.last()]
            &&& reason_ok(trail, reasons, db, rp.last())
            &&& forall|m: int| #[trigger] db[k].lits.contains(m) ==> covered(trail, xs, trail.len() as int, m)
        },
        !has_piv ==> {
            &&& ci == k
            &&& exists|j: int| 0 <= j < trail.len() && #[trigger] db[k].lits.contains(-trail[j])
                && levels[j] == cur
        },
    ensures
        forall|i: int| #[trigger] xs.contains(i) && !smf.contains(i) ==> just_ok(trail, reasons, db, xs, i),
        forall|m: int| #[trigger] db[k].lits.contains(m) ==> covered(trail, xs, trail.len() as int, m),
        !has_piv ==> psf.len() > 0,
{
    assert forall|m: int| #[trigger] db[ci].lits.contains(m) implies
        folded(trail, smf, bound, has_piv, pivot_lit, m) by {
        let t = choose|t: int| 0 <= t < db[ci].lits.len() && db[ci].lits[t] == m;
        assert(folded(trail, smf, bound, has_piv, pivot_lit, db[ci].lits[t]));
    }
    assert forall|i: int| #[trigger] xs.contains(i) && !smf.contains(i) implies
        just_ok(trail, reasons, db, xs, i) by {
        if has_piv && i == rp.last() {
            let pe = rp.last();
            assert forall|m: int| #[trigger] db[reasons[pe]].lits.contains(m) && m != trail[pe]
                implies covered(trail, xs, pe, m) by {
                assert(folded(trail, smf, bound, has_piv, pivot_lit, m));
                let j = choose|j: int| #[trigger] smf.contains(j) && 0 <= j < bound && m == -trail[j];
                assert(xs.contains(j));
            }
        }
    }
    if !has_piv {
        assert forall|m: int| #[trigger] db[k].lits.contains(m) implies
            covered(trail, xs, trail.len() as int, m) by {
            assert(folded(trail, smf, bound, has_piv, pivot_lit, m));
            let j = choose|j: int| #[trigger] smf.contains(j) && 0 <= j < bound && m == -trail[j];
            assert(xs.contains(j));
        }
        let j0 = choose|j: int| 0 <= j < trail.len() && db[k].lits.contains(-trail[j]) && #[trigger] levels[j] == cur;
        assert(folded(trail, smf, bound, has_piv, pivot_lit, -trail[j0]));
        let j = choose|j: int| #[trigger] smf.contains(j) && 0 <= j < bound && -trail[j0] == -trail[j];
        lemma_pos_unique(trail, j, j0);
        assert(psf.contains(j0));
        vstd::set::lemma_set_contains_len(psf, j0);
    }
}

}
