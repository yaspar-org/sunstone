// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! A RAT step (resolution asymmetric tautology) against the live clauses: every model of the live
//! clauses before the step extends to a model of the live clauses after it that differs only on
//! the variable of the pivot.

use vstd::prelude::*;

verus! {

#[allow(unused_imports)]
use crate::specs::satisfiability::*;
#[allow(unused_imports)]
use super::equisat::*;
#[allow(unused_imports)]
use crate::specs::proof_semantics::*;
#[allow(unused_imports)]
use super::refutation::*;
#[allow(unused_imports)]
use super::rup::*;

/// A literal's truth depends only on the value of its variable.
pub proof fn lemma_lit_agree(a: Assignment, b: Assignment, y: int)
    requires
        a(abs_lit(y)) == b(abs_lit(y)),
    ensures
        lit_satisfied(a, y) <==> lit_satisfied(b, y),
{
}

/// A clause whose variables have the same value in `a` and `b` is satisfied by both or neither.
pub proof fn lemma_clause_agree(a: Assignment, b: Assignment, c: Clause)
    requires
        forall|k: int| 0 <= k < c.len() ==> a(abs_lit(#[trigger] c[k])) == b(abs_lit(c[k])),
        clause_satisfied(a, c),
    ensures
        clause_satisfied(b, c),
{
    let k = choose|k: int| 0 <= k < c.len() && lit_satisfied(a, #[trigger] c[k]);
    lemma_lit_agree(a, b, c[k]);
}

/// `b2` is `b` except on the variable of `l`, where it satisfies `l`. A literal that `b` satisfies
/// and that is not `-l` is satisfied by `b2`.
proof fn lemma_flip_lit(b: Assignment, b2: Assignment, l: int, y: int)
    requires
        forall|x: int| x != abs_lit(l) ==> #[trigger] b2(x) == b(x),
        lit_satisfied(b2, l),
        lit_satisfied(b, y),
        y != -l,
    ensures
        lit_satisfied(b2, y),
{
    if abs_lit(y) != abs_lit(l) {
        assert(b2(abs_lit(y)) == b(abs_lit(y)));
        lemma_lit_agree(b, b2, y);
    }
}

/// Every model of the live clauses of `g` extends to a model of the live clauses of `g` and a RAT
/// clause `c` on `l` that differs from it only on the variable of `l`.
pub proof fn lemma_rat_extends(g: Formula, dead: ISet<int>, c: Clause, l: int, b: Assignment)
    requires
        rat_step(g, dead, c, l),
        active_sat(b, g, dead),
    ensures
        exists|b2: Assignment| active_sat(b2, g.push(c), dead) && forall|x: int| x != abs_lit(l) ==> #[trigger] b2(x) == b(x),
{
    let gc = g.push(c);
    if clause_satisfied(b, c) {
        assert forall|k: int| 0 <= k < gc.len() && !dead.contains(k + 1) implies clause_satisfied(b, #[trigger] gc[k]) by {
            if k < g.len() {
                assert(gc[k] == g[k]);
            } else {
                assert(gc[k] == c);
            }
        }
        assert(active_sat(b, gc, dead));
    } else {
        let v = abs_lit(l);
        let b2: Assignment = |x: int| if x == v { l > 0 } else { b(x) };
        assert(lit_satisfied(b2, l));
        assert forall|k: int| 0 <= k < gc.len() && !dead.contains(k + 1) implies clause_satisfied(b2, #[trigger] gc[k]) by {
            if k < g.len() {
                assert(gc[k] == g[k]);
                let d = g[k];
                assert(clause_satisfied(b, d));
                if !d.contains(-l) {
                    let j = choose|j: int| 0 <= j < d.len() && lit_satisfied(b, #[trigger] d[j]);
                    assert(d.contains(d[j]));
                    lemma_flip_lit(b, b2, l, d[j]);
                } else {
                    assert(resolvent_derivable(g, dead, c, d, l));
                    let (r, ants) = choose|r: Clause, ants: Seq<i64>|
                        within_resolvent(c, d, l, r) && proper_lrup_step(g, r, ants) && ants_live(g, dead, ants);
                    lemma_rup_live_sound(g, dead, r, ants, b);
                    let m = choose|m: int| 0 <= m < r.len() && lit_satisfied(b, #[trigger] r[m]);
                    let x = r[m];
                    if c.contains(x) && x != l {
                        let q = choose|q: int| 0 <= q < c.len() && c[q] == x;
                        assert(lit_satisfied(b, c[q]));
                        assert(clause_satisfied(b, c));
                        assert(false);
                    }
                    assert(d.contains(x) && x != -l);
                    let q = choose|q: int| 0 <= q < d.len() && d[q] == x;
                    lemma_flip_lit(b, b2, l, x);
                    assert(lit_satisfied(b2, d[q]));
                }
            } else {
                assert(gc[k] == c);
                let q = choose|q: int| 0 <= q < c.len() && c[q] == l;
                assert(lit_satisfied(b2, c[q]));
            }
        }
        assert(active_sat(b2, gc, dead));
    }
}

} // verus!
