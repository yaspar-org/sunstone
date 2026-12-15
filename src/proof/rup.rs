// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! An LRUP step holds in every model of its ants.

use vstd::prelude::*;

verus! {

#[allow(unused_imports)]
use crate::specs::satisfiability::*;
#[allow(unused_imports)]
use super::equisat::*;
#[allow(unused_imports)]
use crate::specs::proof_semantics::*;
#[allow(unused_imports)]
use super::consistency::*;

/// No model of the clauses named in `ants[k..]` makes every nonzero literal of `a` true if propagation from `a`
/// conflicts.
proof fn lemma_rup_from_sound(f: Formula, a: Seq<int>, ants: Seq<i64>, k: int, m: Assignment)
    requires
        rup_from(f, a, ants, k),
        ants_satisfied(f, ants, k, m),
        forall|l: int| #[trigger] a.contains(l) && l != 0 ==> lit_satisfied(m, l),
    ensures
        false,
    decreases ants.len() - k,
{
    let id = ants[k] as int;
    let d = f[id - 1];
    assert(clause_satisfied(m, d));
    let j = choose|j: int| 0 <= j < d.len() && lit_satisfied(m, #[trigger] d[j]);
    if all_falsified(a, d) {
    } else {
        let u = choose|u: int| unit_on(a, d, u);
        if d[j] != u {
        } else {
            assert forall|l: int| #[trigger] a.push(u).contains(l) && l != 0 implies lit_satisfied(m, l) by {
                if l != u {
                    assert(a.contains(l));
                }
            }
            lemma_rup_from_sound(f, a.push(u), ants, k + 1, m);
        }
    }
}

/// A proper LRUP step holds in every model of its ants.
pub proof fn lemma_lrup_step_by_ants(f: Formula, c: Clause, ants: Seq<i64>, m: Assignment)
    requires
        proper_lrup_step(f, c, ants),
        ants_satisfied(f, ants, 0, m),
    ensures
        clause_satisfied(m, c),
{
    if !clause_satisfied(m, c) {
        let a = negation(c);
        assert forall|l: int| #[trigger] a.contains(l) && l != 0 implies lit_satisfied(m, l) by {
            let i = choose|i: int| 0 <= i < a.len() && a[i] == l;
        }
        lemma_rup_from_sound(f, a, ants, 0, m);
    }
}

/// There is at most one unit literal.
proof fn lemma_unit_unique(a: Seq<int>, d: Clause, u: int, w: int)
    requires
        unit_on(a, d, u),
        unit_on(a, d, w),
    ensures
        u == w,
{
    if u != w {
        let j = choose|j: int| 0 <= j < d.len() && d[j] == w;
        assert(falsified(a, d[j]));
    }
}

/// Unit propagation only looks at which literals are assumed, not their order or repetition.
proof fn lemma_rup_from_same_lits(f: Formula, a1: Seq<int>, a2: Seq<int>, ants: Seq<i64>, k: int)
    requires
        same_lits(a1, a2),
        rup_from(f, a1, ants, k),
    ensures
        rup_from(f, a2, ants, k),
    decreases ants.len() - k,
{
    let id = ants[k] as int;
    let d = f[id - 1];
    if all_falsified(a1, d) {
        assert forall|j: int| 0 <= j < d.len() implies falsified(a2, #[trigger] d[j]) by {
            assert(falsified(a1, d[j]));
        }
    } else {
        let u = choose|u: int| unit_on(a1, d, u);
        assert(unit_on(a2, d, u)) by {
            assert forall|j: int| 0 <= j < d.len() && d[j] != u implies falsified(a2, #[trigger] d[j]) by {
                assert(falsified(a1, d[j]));
            }
        }
        assert(!all_falsified(a2, d)) by {
            if all_falsified(a2, d) {
                assert forall|j: int| 0 <= j < d.len() implies falsified(a1, #[trigger] d[j]) by {
                    assert(falsified(a2, d[j]));
                }
            }
        }
        let u2 = choose|u2: int| unit_on(a2, d, u2);
        lemma_unit_unique(a2, d, u, u2);
        assert(same_lits(a1.push(u), a2.push(u))) by {
            assert forall|l: int| a1.push(u).contains(l) <==> a2.push(u).contains(l) by {
                if a1.push(u).contains(l) {
                    let t = choose|t: int| 0 <= t < a1.push(u).len() && a1.push(u)[t] == l;
                    if t < a1.len() {
                        assert(a1.contains(l));
                        assert(a2.contains(l));
                        let t2 = choose|t2: int| 0 <= t2 < a2.len() && a2[t2] == l;
                        assert(a2.push(u)[t2] == l);
                    } else {
                        assert(a2.push(u)[a2.len() as int] == u);
                    }
                }
                if a2.push(u).contains(l) {
                    let t = choose|t: int| 0 <= t < a2.push(u).len() && a2.push(u)[t] == l;
                    if t < a2.len() {
                        assert(a2.contains(l));
                        assert(a1.contains(l));
                        let t1 = choose|t1: int| 0 <= t1 < a1.len() && a1[t1] == l;
                        assert(a1.push(u)[t1] == l);
                    } else {
                        assert(a1.push(u)[a1.len() as int] == u);
                    }
                }
            }
        }
        lemma_rup_from_same_lits(f, a1.push(u), a2.push(u), ants, k + 1);
    }
}

/// A proper LRUP step stays proper when the clause's literals are reordered.
pub proof fn lemma_proper_step_same_lits(f: Formula, c1: Clause, c2: Clause, ants: Seq<i64>)
    requires
        same_lits(c1, c2),
        proper_lrup_step(f, c1, ants),
    ensures
        proper_lrup_step(f, c2, ants),
{
    assert(same_lits(negation(c1), negation(c2))) by {
        assert forall|l: int| negation(c1).contains(l) <==> negation(c2).contains(l) by {
            if negation(c1).contains(l) {
                let t = choose|t: int| 0 <= t < negation(c1).len() && negation(c1)[t] == l;
                assert(negation(c1)[t] == -c1[t]);
                assert(c1.contains(c1[t]));
                assert(c2.contains(c1[t]));
                let t2 = choose|t2: int| 0 <= t2 < c2.len() && c2[t2] == c1[t];
                assert(negation(c2)[t2] == -c2[t2]);
            }
            if negation(c2).contains(l) {
                let t = choose|t: int| 0 <= t < negation(c2).len() && negation(c2)[t] == l;
                assert(negation(c2)[t] == -c2[t]);
                assert(c2.contains(c2[t]));
                assert(c1.contains(c2[t]));
                let t1 = choose|t1: int| 0 <= t1 < c1.len() && c1[t1] == c2[t];
                assert(negation(c1)[t1] == -c1[t1]);
            }
        }
    }
    lemma_rup_from_same_lits(f, negation(c1), negation(c2), ants, 0);
}

} // verus!
