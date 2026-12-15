// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Clauses that do not follow from the earlier clauses but keep them equisatisfiable. Such a step
//! carries a witness, a list of literals, and is justified against the live clauses. The variables
//! of the witness are the only ones whose value a model of the live clauses may have to change to
//! satisfy the new clause too.

use vstd::prelude::*;

verus! {

#[allow(unused_imports)]
use crate::specs::satisfiability::*;
#[allow(unused_imports)]
use super::equisat::*;
#[allow(unused_imports)]
use crate::specs::proof_semantics::*;
#[allow(unused_imports)]
use super::rat::*;
#[allow(unused_imports)]
use super::refutation::*;

/// Every model `b` of the live clauses of `g` extends to a model of the live clauses of `g` and `c`
/// that differs from `b` only on the variables of the witness.
pub proof fn lemma_extension_extends(g: Formula, dead: ISet<int>, c: Clause, w: Seq<int>, b: Assignment)
    requires
        extension_ok(g, dead, c, w),
        active_sat(b, g, dead),
    ensures
        exists|b2: Assignment| active_sat(b2, g.push(c), dead) && forall|x: int| !witness_touches(w, x) ==> #[trigger] b2(x) == b(x),
{
    lemma_rat_extends(g, dead, c, w[0], b);
    let b2 = choose|b2: Assignment| active_sat(b2, g.push(c), dead)
        && forall|x: int| x != abs_lit(w[0]) ==> #[trigger] b2(x) == b(x);
    assert forall|x: int| !witness_touches(w, x) implies b2(x) == b(x) by {
        if x == abs_lit(w[0]) {
            assert(abs_lit(w[0]) == x);
            assert(witness_touches(w, x));
        }
    }
}

} // verus!
