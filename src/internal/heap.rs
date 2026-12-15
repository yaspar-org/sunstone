// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! max-heap of variables

use vstd::prelude::*;

verus! {

/// `pos[v]` is v's heap slot, or `usize::MAX` if absent.
///
pub(crate) struct VarOrder {
    heap: Vec<usize>,
    pos: Vec<usize>,
}

impl VarOrder {
    pub(crate) fn new(num_vars: usize) -> (o: VarOrder)
        requires
            num_vars < 0x8000_0000,
        ensures
            decision_heap_wf(&o, num_vars + 1),
            forall|v: int| 1 <= v <= num_vars ==> #[trigger] in_decision_heap(&o, v),
    {
        let mut o = VarOrder {
            heap: Vec::with_capacity(num_vars),
            pos: vec![usize::MAX; num_vars + 1],
        };
        // Insert all variables initially (activity 0, order arbitrary).
        for v in 1..num_vars + 1
            invariant
                o.new_loop_inv(num_vars as int, v as int),
        {
            o.pos[v] = o.heap.len();
            o.heap.push(v);
        }
        o
    }

    pub(crate) fn embiggen(&mut self, num_vars: usize)
        requires
            decision_heap_wf(old(self), slots(old(self)) as int),
            slots(old(self)) <= num_vars + 1 <= 0x8000_0000,
        ensures
            decision_heap_wf(final(self), num_vars + 1),
            forall|v: int| 0 <= v < slots(old(self)) ==> #[trigger] in_decision_heap(final(self), v) == in_decision_heap(old(self), v),
    {
        let ghost pre_resize = self.pos@;
        self.pos.resize(num_vars + 1, usize::MAX);
        proof {
            assert forall|v: int| 0 <= v < pre_resize.len() implies #[trigger] self.pos@[v] == pre_resize[v] by {
                assert(self.pos@.subrange(0, pre_resize.len() as int) == pre_resize);
                assert(self.pos@[v] == self.pos@.subrange(0, pre_resize.len() as int)[v]);
            }
        }
    }

    #[inline]
    fn in_heap(&self, v: usize) -> (r: bool)
        requires
            v < self.pos@.len(),
        ensures
            r == (self.pos@[v as int] != usize::MAX),
    {
        self.pos[v] != usize::MAX
    }

    fn sift_up(&mut self, mut i: usize, act: &[f64])
        requires
            old(self).sift_pre(i as int, act@),
        ensures
            final(self).sift_post(old(self)),
    {
        let ghost n = self.pos@.len() as int;
        while i > 0
            invariant
                self.sift_up_inv(old(self), n, i as int, act@),
            decreases i,
        {
            let parent = (i - 1) / 2;
            if act[self.heap[i]] <= act[self.heap[parent]] {
                break;
            }
            let ghost pre_swap = *self;
            self.heap.swap(i, parent);
            self.pos[self.heap[i]] = i;
            self.pos[self.heap[parent]] = parent;
            proof {
                lemma_swap_slots(&pre_swap, self, i as int, parent as int, n);
                lemma_same_vars_in_heap_trans(old(self), &pre_swap, self);
            }
            i = parent;
        }
    }

    fn sift_down(&mut self, mut i: usize, act: &[f64])
        requires
            old(self).sift_pre(i as int, act@),
        ensures
            final(self).sift_post(old(self)),
    {
        let ghost slots = self.pos@.len() as int;
        let n = self.heap.len();
        loop
            invariant
                self.sift_down_inv(old(self), slots, n as int, i as int, act@),
            decreases n - i,
        {
            let l = 2 * i + 1;
            let r = 2 * i + 2;
            let mut best = i;
            if l < n && act[self.heap[l]] > act[self.heap[best]] {
                best = l;
            }
            if r < n && act[self.heap[r]] > act[self.heap[best]] {
                best = r;
            }
            if best == i {
                break;
            }
            let ghost pre_swap = *self;
            self.heap.swap(i, best);
            self.pos[self.heap[i]] = i;
            self.pos[self.heap[best]] = best;
            proof {
                lemma_swap_slots(&pre_swap, self, i as int, best as int, slots);
                lemma_same_vars_in_heap_trans(old(self), &pre_swap, self);
            }
            i = best;
        }
    }

    /// Insert `v` if absent.
    pub(crate) fn insert(&mut self, v: usize, act: &[f64])
        requires
            old(self).insert_pre(v as int, act@),
        ensures
            final(self).slots_kept_from(old(self)),
            in_decision_heap(final(self), v as int),
            forall|u: int| #[trigger] in_decision_heap(old(self), u) ==> in_decision_heap(final(self), u),
    {
        if self.in_heap(v) {
            return;
        }
        let ghost n = self.pos@.len() as int;
        proof { lemma_heap_room(self, n, v as int); }
        let i = self.heap.len();
        let ghost pre_insert = *self;
        self.pos[v] = i;
        self.heap.push(v);
        proof { lemma_push_slot(&pre_insert, self, v as int, n); }
        self.sift_up(i, act);
    }

    /// Activity of `v` rose: restore the heap order.
    pub(crate) fn bumped(&mut self, v: usize, act: &[f64])
        requires
            old(self).bumped_pre(v as int, act@),
        ensures
            final(self).slots_kept_from(old(self)),
            same_vars_in_heap(final(self), old(self)),
    {
        if self.in_heap(v) {
            let i = self.pos[v];
            self.sift_up(i, act);
        }
    }

    /// Remove and return the max-activity variable.
    pub(crate) fn pop_max(&mut self, act: &[f64]) -> (r: Option<usize>)
        requires
            decision_heap_wf(old(self), slots(old(self)) as int),
            act@.len() >= slots(old(self)),
        ensures
            final(self).pop_max_post(old(self), r),
    {
        if self.heap.is_empty() {
            proof { lemma_empty_heap_has_no_vars(self, self.pos@.len() as int); }
            return None;
        }
        let ghost (n, pre_pop) = (self.pos@.len() as int, *self);
        let top = self.heap[0];
        self.pos[top] = usize::MAX;
        let last = self.heap.pop().unwrap();
        let ghost after_take = *self;
        if !self.heap.is_empty() {
            self.heap[0] = last;
            self.pos[last] = 0;
            proof { lemma_pop_refill(&pre_pop, self, n); }
            self.sift_down(0, act);
        } else {
            proof { lemma_pop_empty(&pre_pop, self, n); }
        }
        Some(top)
    }
}

/// The heap's index bookkeeping, for `n` variable slots (variables `1..n`):
/// - there are at most 2^31 slots and fewer heap entries than slots;
/// - every heap entry is a variable whose `pos` names its own slot;
/// - every variable with a `pos` other than `usize::MAX` sits in the heap at that slot.
///
/// The heap order by activity is not part of it: only which variable comes out next depends on
/// it.
pub(crate) closed spec fn decision_heap_wf(o: &VarOrder, n: int) -> bool {
    &&& o.pos@.len() == n
    &&& n <= 0x8000_0000
    &&& o.heap@.len() < n
    &&& forall|i: int| 0 <= i < o.heap@.len() ==>
        1 <= #[trigger] o.heap@[i] < n && o.pos@[o.heap@[i] as int] == i
    &&& forall|v: int| 0 <= v < n && #[trigger] o.pos@[v] != usize::MAX ==>
        o.pos@[v] < o.heap@.len() && o.heap@[o.pos@[v] as int] == v
}

/// Variable `v` is in the decision heap.
pub(crate) closed spec fn in_decision_heap(o: &VarOrder, v: int) -> bool {
    0 <= v < o.pos@.len() && o.pos@[v] != usize::MAX
}

/// The same variables are in the decision heap `o1` as in `o0`.
pub(crate) open spec fn same_vars_in_heap(o1: &VarOrder, o0: &VarOrder) -> bool {
    forall|u: int| #[trigger] in_decision_heap(o1, u) == in_decision_heap(o0, u)
}

/// Having the same variables in the decision heap is transitive.
proof fn lemma_same_vars_in_heap_trans(o0: &VarOrder, o1: &VarOrder, o2: &VarOrder)
    requires
        same_vars_in_heap(o1, o0),
        same_vars_in_heap(o2, o1),
        o2.pos@.len() == o1.pos@.len(),
    ensures
        same_vars_in_heap(o2, o0),
{
    assert forall|u: int| #[trigger] in_decision_heap(o2, u) == in_decision_heap(o0, u) by {
        assert(in_decision_heap(o1, u) == in_decision_heap(o0, u));
    }
}

/// An empty decision heap has no variables.
proof fn lemma_empty_heap_has_no_vars(o: &VarOrder, n: int)
    requires
        decision_heap_wf(o, n),
        o.heap@.len() == 0,
    ensures
        forall|u: int| !#[trigger] in_decision_heap(o, u),
{
}

/// The number of variable slots.
pub(crate) closed spec fn slots(o: &VarOrder) -> int {
    o.pos@.len() as int
}

/// The number of variables in the heap.
pub(crate) closed spec fn heap_len(o: &VarOrder) -> nat {
    o.heap@.len()
}

/// `n` is the number of variable slots.
pub(crate) proof fn lemma_decision_heap_slots(o: &VarOrder, n: int)
    requires
        decision_heap_wf(o, n),
    ensures
        slots(o) == n,
{
}

/// Exchanging two heap slots and updating both `pos` entries keeps the bookkeeping.
proof fn lemma_swap_slots(o0: &VarOrder, o1: &VarOrder, i: int, j: int, n: int)
    requires
        decision_heap_wf(o0, n),
        0 <= i < o0.heap@.len(),
        0 <= j < o0.heap@.len(),
        o1.heap@ == o0.heap@.update(i, o0.heap@[j]).update(j, o0.heap@[i]),
        o1.pos@ == o0.pos@.update(o1.heap@[i] as int, i as usize).update(o1.heap@[j] as int, j as usize),
    ensures
        decision_heap_wf(o1, n),
        same_vars_in_heap(o1, o0),
{
    assert(o0.pos@[o0.heap@[i] as int] == i && o0.pos@[o0.heap@[j] as int] == j);
    let a = o0.heap@[i];
    let b = o0.heap@[j];
    assert forall|k: int| 0 <= k < o1.heap@.len() implies
        1 <= #[trigger] o1.heap@[k] < n && o1.pos@[o1.heap@[k] as int] == k by {
        if k != i && k != j {
            assert(o0.pos@[o0.heap@[k] as int] == k);
        }
    }
    assert forall|v: int| 0 <= v < n && #[trigger] o1.pos@[v] != usize::MAX implies
        o1.pos@[v] < o1.heap@.len() && o1.heap@[o1.pos@[v] as int] == v by {
        if v != a && v != b {
            assert(o0.pos@[v] != usize::MAX);
            assert(o0.pos@[v] != i && o0.pos@[v] != j);
        }
    }
}

/// A variable outside the heap leaves room for one more entry: the heap holds distinct
/// variables of `1..n` other than it.
proof fn lemma_heap_room(o: &VarOrder, n: int, v: int)
    requires
        decision_heap_wf(o, n),
        1 <= v < n,
        o.pos@[v] == usize::MAX,
    ensures
        o.heap@.len() + 2 <= n,
{
    let h = o.heap@.map_values(|x: usize| x as int);
    assert(h.no_duplicates()) by {
        assert forall|a: int, b: int| 0 <= a < h.len() && 0 <= b < h.len() && a != b implies
            h[a] != h[b] by {
            assert(o.pos@[o.heap@[a] as int] == a);
            assert(o.pos@[o.heap@[b] as int] == b);
        }
    }
    h.unique_seq_to_set();
    let s = h.to_set().insert(0).insert(v);
    assert forall|j: int| #[trigger] s.contains(j) implies 0 <= j < n by {
        if h.to_set().contains(j) {
            let k = choose|k: int| 0 <= k < h.len() && h[k] == j;
        }
    }
    assert(!h.to_set().contains(0)) by {
        if h.to_set().contains(0) {
            let k = choose|k: int| 0 <= k < h.len() && h[k] == 0;
        }
    }
    assert(!h.to_set().contains(v)) by {
        if h.to_set().contains(v) {
            let k = choose|k: int| 0 <= k < h.len() && h[k] == v;
            assert(o.pos@[o.heap@[k] as int] == k);
        }
    }
    crate::proof::analysis::lemma_positions_len(s, n);
}

/// Appending `v` at slot `heap.len()` keeps the bookkeeping.
proof fn lemma_push_slot(o0: &VarOrder, o1: &VarOrder, v: int, n: int)
    requires
        decision_heap_wf(o0, n),
        1 <= v < n,
        o0.pos@[v] == usize::MAX,
        o0.heap@.len() + 2 <= n,
        o1.heap@ == o0.heap@.push(v as usize),
        o1.pos@ == o0.pos@.update(v, o0.heap@.len() as usize),
    ensures
        decision_heap_wf(o1, n),
        in_decision_heap(o1, v),
        forall|u: int| #[trigger] in_decision_heap(o0, u) ==> in_decision_heap(o1, u),
{
    assert forall|k: int| 0 <= k < o1.heap@.len() implies
        1 <= #[trigger] o1.heap@[k] < n && o1.pos@[o1.heap@[k] as int] == k by {
        if k < o0.heap@.len() {
            assert(o0.pos@[o0.heap@[k] as int] == k);
        }
    }
}

/// Moving the last entry into the vacated top slot keeps the bookkeeping.
proof fn lemma_pop_refill(o0: &VarOrder, o2: &VarOrder, n: int)
    requires
        decision_heap_wf(o0, n),
        o0.heap@.len() >= 2,
        o2.heap@ == o0.heap@.drop_last().update(0, o0.heap@.last()),
        o2.pos@ == o0.pos@.update(o0.heap@[0] as int, usize::MAX).update(o0.heap@.last() as int, 0usize),
    ensures
        decision_heap_wf(o2, n),
        in_decision_heap(o0, o0.heap@[0] as int),
        !in_decision_heap(o2, o0.heap@[0] as int),
        forall|u: int| u != o0.heap@[0] ==> (#[trigger] in_decision_heap(o2, u) == in_decision_heap(o0, u)),
{
    let top = o0.heap@[0];
    let last = o0.heap@.last();
    let m = o0.heap@.len() - 1;
    assert(o0.pos@[last as int] == m);
    assert(o0.pos@[top as int] == 0);
    assert(top != last);
    assert forall|k: int| 0 <= k < o2.heap@.len() implies
        1 <= #[trigger] o2.heap@[k] < n && o2.pos@[o2.heap@[k] as int] == k by {
        if k > 0 {
            assert(o0.pos@[o0.heap@[k] as int] == k);
            assert(o0.heap@[k] != top && o0.heap@[k] != last);
        }
    }
    assert forall|v: int| 0 <= v < n && #[trigger] o2.pos@[v] != usize::MAX implies
        o2.pos@[v] < o2.heap@.len() && o2.heap@[o2.pos@[v] as int] == v by {
        if v != top && v != last {
            assert(o0.pos@[v] != usize::MAX);
            assert(o0.heap@[o0.pos@[v] as int] == v);
            assert(o0.pos@[v] != 0 && o0.pos@[v] != m);
        }
    }
}

/// Popping the only entry empties the heap.
proof fn lemma_pop_empty(o0: &VarOrder, o1: &VarOrder, n: int)
    requires
        decision_heap_wf(o0, n),
        o0.heap@.len() == 1,
        o1.heap@.len() == 0,
        o1.pos@ == o0.pos@.update(o0.heap@[0] as int, usize::MAX),
    ensures
        decision_heap_wf(o1, n),
        in_decision_heap(o0, o0.heap@[0] as int),
        !in_decision_heap(o1, o0.heap@[0] as int),
        forall|u: int| u != o0.heap@[0] ==> (#[trigger] in_decision_heap(o1, u) == in_decision_heap(o0, u)),
{
    assert(o0.pos@[o0.heap@[0] as int] == 0);
    assert forall|v: int| 0 <= v < n && #[trigger] o1.pos@[v] != usize::MAX implies false by {
        if v != o0.heap@[0] {
            assert(o0.pos@[v] != usize::MAX);
            assert(o0.heap@[o0.pos@[v] as int] == v);
        }
    }
}


impl VarOrder {
    /// Filling a new decision heap for `num_vars` variables, at `v`: variables `1..v` sit in slots
    /// `0..v - 1` in order, and the others are absent.
    #[verifier::inline]
    spec fn new_loop_inv(&self, num_vars: int, v: int) -> bool {
        &&& self.pos@.len() == num_vars + 1
        &&& self.heap@.len() + 1 == v
        &&& forall|i: int| 0 <= i < self.heap@.len() ==> #[trigger] self.heap@[i] == i + 1
        &&& forall|u: int| 0 <= u <= num_vars ==>
            #[trigger] self.pos@[u] == if 1 <= u < v { (u - 1) as usize } else { usize::MAX }
    }

    /// What `sift_up` and `sift_down` need: a well-formed decision heap, a heap slot `i`, and an
    /// activity per variable.
    spec fn sift_pre(&self, i: int, act: Seq<f64>) -> bool {
        &&& decision_heap_wf(self, self.pos@.len() as int)
        &&& i < self.heap@.len()
        &&& act.len() >= self.pos@.len()
    }

    /// What `sift_up` and `sift_down` guarantee, from `old`: a well-formed decision heap with the
    /// same number of variables and heap entries.
    spec fn sift_post(&self, old: &VarOrder) -> bool {
        &&& same_vars_in_heap(self, old)
        &&& decision_heap_wf(self, old.pos@.len() as int)
        &&& self.pos@.len() == old.pos@.len()
        &&& self.heap@.len() == old.heap@.len()
    }

    /// Sifting up from slot `i`, from `old`: a well-formed decision heap for `n` variables with the
    /// same heap size.
    #[verifier::inline]
    spec fn sift_up_inv(&self, old: &VarOrder, n: int, i: int, act: Seq<f64>) -> bool {
        &&& same_vars_in_heap(self, old)
        &&& decision_heap_wf(self, n)
        &&& self.pos@.len() == n
        &&& self.heap@.len() == old.heap@.len()
        &&& i < self.heap@.len()
        &&& act.len() >= n
    }

    /// Sifting down from slot `i`, from `old`: a well-formed decision heap for `slots` variables
    /// with the same heap size `n`.
    #[verifier::inline]
    spec fn sift_down_inv(&self, old: &VarOrder, slots: int, n: int, i: int, act: Seq<f64>) -> bool {
        &&& same_vars_in_heap(self, old)
        &&& decision_heap_wf(self, slots)
        &&& self.pos@.len() == slots
        &&& self.heap@.len() == n
        &&& n == old.heap@.len()
        &&& i < n
        &&& act.len() >= slots
    }

    /// The decision heap stays well formed with the slots of `old`.
    pub(crate) open spec fn slots_kept_from(&self, old: &VarOrder) -> bool {
        &&& decision_heap_wf(self, slots(old) as int)
        &&& slots(self) == slots(old)
    }

    /// What `insert` needs: a well-formed decision heap, a variable `v` of it, and an activity per
    /// slot.
    pub(crate) open spec fn insert_pre(&self, v: int, act: Seq<f64>) -> bool {
        &&& decision_heap_wf(self, slots(self) as int)
        &&& 1 <= v < slots(self)
        &&& act.len() >= slots(self)
    }

    /// What `bumped` needs: a well-formed decision heap, a slot `v`, and an activity per slot.
    pub(crate) open spec fn bumped_pre(&self, v: int, act: Seq<f64>) -> bool {
        &&& decision_heap_wf(self, slots(self) as int)
        &&& v < slots(self)
        &&& act.len() >= slots(self)
    }

    /// What `pop_max` guarantees, from `old`: the slots are kept, and a returned variable is one
    /// of them and leaves the heap smaller.
    pub(crate) open spec fn pop_max_post(&self, old: &VarOrder, r: Option<usize>) -> bool {
        &&& self.slots_kept_from(old)
        &&& r matches Some(v) ==> 1 <= v < slots(old)
        &&& r is Some ==> heap_len(self) < heap_len(old)
        &&& r matches Some(v) ==> in_decision_heap(old, v as int)
            && forall|u: int| u != v ==> (#[trigger] in_decision_heap(self, u) == in_decision_heap(old, u))
        &&& r is None ==> forall|u: int| !#[trigger] in_decision_heap(old, u)
    }
}

} // verus!
