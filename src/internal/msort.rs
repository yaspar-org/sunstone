// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Stable sorts by key, highest key first: a merge sort of positions, and an in-place insertion
//! sort for short inputs.

#[allow(unused_imports)]
use vstd::multiset::Multiset;
use vstd::prelude::*;
#[allow(unused_imports)]
use vstd::seq_lib::*;

verus! {
/// The positions of `keys`, ordered by key, highest first. Positions with equal keys stay in
/// increasing order.
pub(crate) fn sort_by_key_desc(keys: &[u64]) -> (r: Vec<usize>)
    ensures
        sort_post(r@, keys@),
{
    let n = keys.len();
    let mut ids: Vec<usize> = Vec::with_capacity(n);
    for k in 0..n
        invariant
            ids@ == positions(k as int),
    {
        ids.push(k);
        proof { assert(positions(k + 1) =~= positions(k as int).push(k)); }
    }
    proof { assert(ids@.subrange(0, n as int) =~= ids@); }
    sort_range(keys, &ids, 0, n)
}

/// Sort the positions `ids[lo..hi]` by `keys`.
fn sort_range(keys: &[u64], ids: &Vec<usize>, lo: usize, hi: usize) -> (r: Vec<usize>)
    requires
        lo <= hi <= ids@.len(),
        in_range(ids@, keys@.len() as int),
    ensures
        r@.len() == hi - lo,
        r@.to_multiset() == ids@.subrange(lo as int, hi as int).to_multiset(),
        in_range(r@, keys@.len() as int),
        sorted_desc(r@, keys@),
    decreases hi - lo,
{
    if hi - lo <= 1 {
        let mut r: Vec<usize> = Vec::new();
        if hi > lo {
            r.push(ids[lo]);
        }
        proof { assert(r@ =~= ids@.subrange(lo as int, hi as int)); }
        return r;
    }
    let mid = lo + (hi - lo) / 2;
    let left = sort_range(keys, ids, lo, mid);
    let right = sort_range(keys, ids, mid, hi);
    let r = merge(keys, &left, &right);
    proof { lemma_split(ids@, lo as int, mid as int, hi as int); }
    r
}

/// Merge two sorted runs of positions into one, taking from `left` on equal keys.
fn merge(keys: &[u64], left: &[usize], right: &[usize]) -> (r: Vec<usize>)
    requires
        in_range(left@, keys@.len() as int),
        in_range(right@, keys@.len() as int),
        sorted_desc(left@, keys@),
        sorted_desc(right@, keys@),
        left@.len() + right@.len() <= usize::MAX,
    ensures
        r@.len() == left@.len() + right@.len(),
        r@.to_multiset() == left@.to_multiset().add(right@.to_multiset()),
        in_range(r@, keys@.len() as int),
        sorted_desc(r@, keys@),
{
    let mut r: Vec<usize> = Vec::with_capacity(left.len() + right.len());
    let mut i = 0usize;
    let mut j = 0usize;
    proof { lemma_merge_start(keys@, left@, right@); }
    while i < left.len() || j < right.len()
        invariant
            merge_inv(r@, keys@, left@, right@, i as int, j as int),
        decreases left@.len() + right@.len() - i - j,
    {
        let ghost r0 = r@;
        if j >= right.len() || (i < left.len() && keys[left[i]] >= keys[right[j]]) {
            r.push(left[i]);
            proof { lemma_merge_left(r0, r@, keys@, left@, right@, i as int, j as int); }
            i += 1;
        } else {
            r.push(right[j]);
            proof { lemma_merge_right(r0, r@, keys@, left@, right@, i as int, j as int); }
            j += 1;
        }
    }
    proof {
        assert(left@.subrange(0, i as int) =~= left@);
        assert(right@.subrange(0, j as int) =~= right@);
    }
    r
}

/// Sort `keys` in place, highest first, moving `vals` along with them. Entries with equal keys
/// keep their order. Quadratic: for short inputs.
pub(crate) fn insertion_sort_by_key_desc<T: Copy>(keys: &mut [u64], vals: &mut [T])
    requires
        old(keys)@.len() == old(vals)@.len(),
    ensures
        pairs_post(final(keys)@, final(vals)@, old(keys)@, old(vals)@),
        keys_desc(final(keys)@),
{
    let n = keys.len();
    if n == 0 {
        return;
    }
    let mut i = 1usize;
    proof { lemma_pairs_refl(keys@, vals@); }
    while i < n
        invariant
            insertion_inv(keys@, vals@, old(keys)@, old(vals)@, n as int, i as int),
        decreases n - i,
    {
        let mut j = i;
        while j > 0 && keys[j - 1] < keys[j]
            invariant
                insertion_step_inv(keys@, vals@, old(keys)@, old(vals)@, n as int, i as int, j as int),
            decreases j,
        {
            let ghost (pre_swap_keys, pre_swap_vals) = (keys@, vals@);
            keys.swap(j - 1, j);
            vals.swap(j - 1, j);
            proof { lemma_adjacent_swap(pre_swap_keys, pre_swap_vals, keys@, vals@, old(keys)@, old(vals)@, n as int, i as int, j as int); }
            j -= 1;
        }
        proof { lemma_insertion_done(keys@, n as int, i as int, j as int); }
        i += 1;
    }
}

} // verus!

verus! {

pub(crate) open spec fn positions(n: int) -> Seq<usize> {
    Seq::new(n as nat, |k: int| k as usize)
}

/// Every position in `s` is below `n`.
pub(crate) open spec fn in_range(s: Seq<usize>, n: int) -> bool {
    forall|p: int| 0 <= p < s.len() ==> (#[trigger] s[p] as int) < n
}

/// The keys of the positions in `s` never increase.
pub(crate) open spec fn sorted_desc(s: Seq<usize>, keys: Seq<u64>) -> bool {
    forall|p: int, q: int| 0 <= p < q < s.len() ==> keys[#[trigger] s[p] as int] >= keys[#[trigger] s[q] as int]
}

/// `r` is the positions of `keys`, each once, highest key first.
pub(crate) open spec fn sort_post(r: Seq<usize>, keys: Seq<u64>) -> bool {
    &&& r.len() == keys.len()
    &&& r.to_multiset() == positions(keys.len() as int).to_multiset()
    &&& in_range(r, keys.len() as int)
    &&& sorted_desc(r, keys)
}

/// While merging, `i` positions of `left` and `j` of `right` are in `r` and each next position has
/// a key no higher than the last one taken.
#[verifier::inline]
pub(crate) open spec fn merge_inv(r: Seq<usize>, keys: Seq<u64>, left: Seq<usize>, right: Seq<usize>, i: int, j: int) -> bool {
    &&& 0 <= i <= left.len()
    &&& 0 <= j <= right.len()
    &&& left.len() + right.len() <= usize::MAX
    &&& in_range(left, keys.len() as int)
    &&& in_range(right, keys.len() as int)
    &&& sorted_desc(left, keys)
    &&& sorted_desc(right, keys)
    &&& r.len() == i + j
    &&& r.to_multiset() == left.subrange(0, i).to_multiset().add(right.subrange(0, j).to_multiset())
    &&& in_range(r, keys.len() as int)
    &&& sorted_desc(r, keys)
    &&& r.len() > 0 && i < left.len() ==> keys[r.last() as int] >= keys[left[i] as int]
    &&& r.len() > 0 && j < right.len() ==> keys[r.last() as int] >= keys[right[j] as int]
}

/// Keys never increase along `k`.
pub(crate) open spec fn keys_desc(k: Seq<u64>) -> bool {
    forall|p: int, q: int| 0 <= p < q < k.len() ==> #[trigger] k[p] >= #[trigger] k[q]
}

/// Some position of `k0` and `v0` holds the pair `key`, `val`.
pub(crate) open spec fn has_pair<T>(k0: Seq<u64>, v0: Seq<T>, key: u64, val: T) -> bool {
    exists|j: int| 0 <= j < k0.len() && #[trigger] k0[j] == key && v0[j] == val
}

/// `k`, `v` hold the same pairs as `k0`, `v0`, as many of them.
pub(crate) open spec fn pairs_post<T>(k: Seq<u64>, v: Seq<T>, k0: Seq<u64>, v0: Seq<T>) -> bool {
    &&& k.len() == k0.len()
    &&& v.len() == v0.len()
    &&& k0.len() == v0.len()
    &&& forall|p: int| 0 <= p < k.len() ==> has_pair(k0, v0, #[trigger] k[p], v[p])
    &&& forall|j: int| 0 <= j < k0.len() ==> has_pair(k, v, #[trigger] k0[j], v0[j])
}

/// The insertion sort of `n` entries before inserting entry `i`: the pairs are those of the
/// input, and the first `i` keys never increase.
#[verifier::inline]
pub(crate) open spec fn insertion_inv<T>(k: Seq<u64>, v: Seq<T>, k0: Seq<u64>, v0: Seq<T>, n: int, i: int) -> bool {
    &&& 1 <= i <= n
    &&& k.len() == n
    &&& pairs_post(k, v, k0, v0)
    &&& forall|p: int, q: int| 0 <= p < q < i ==> #[trigger] k[p] >= #[trigger] k[q]
}

/// Inserting entry `i`, now at `j`: apart from slot `j`, the first `i + 1` keys never increase,
/// and the key at `j` is above those after it up to `i`.
#[verifier::inline]
pub(crate) open spec fn insertion_step_inv<T>(k: Seq<u64>, v: Seq<T>, k0: Seq<u64>, v0: Seq<T>, n: int, i: int, j: int) -> bool {
    &&& 1 <= i < n
    &&& 0 <= j <= i
    &&& k.len() == n
    &&& pairs_post(k, v, k0, v0)
    &&& forall|p: int, q: int| 0 <= p < q <= i && p != j && q != j ==> #[trigger] k[p] >= #[trigger] k[q]
    &&& forall|q: int| j < q <= i ==> k[j] > #[trigger] k[q]
}

/// The input holds its own pairs.
proof fn lemma_pairs_refl<T>(k: Seq<u64>, v: Seq<T>)
    requires
        k.len() == v.len(),
    ensures
        pairs_post(k, v, k, v),
{
    assert forall|p: int| 0 <= p < k.len() implies has_pair(k, v, #[trigger] k[p], v[p]) by {
        assert(k[p] == k[p] && v[p] == v[p]);
    }
}

/// Swapping entry `j` with the one before it, which has a lower key, keeps the pairs and moves
/// the inserted entry one slot down.
proof fn lemma_adjacent_swap<T>(
    k0: Seq<u64>,
    v0: Seq<T>,
    k: Seq<u64>,
    v: Seq<T>,
    ki: Seq<u64>,
    vi: Seq<T>,
    n: int,
    i: int,
    j: int,
)
    requires
        insertion_step_inv(k0, v0, ki, vi, n, i, j),
        j > 0,
        k0[j - 1] < k0[j],
        k == k0.update(j - 1, k0[j]).update(j, k0[j - 1]),
        v == v0.update(j - 1, v0[j]).update(j, v0[j - 1]),
    ensures
        insertion_step_inv(k, v, ki, vi, n, i, j - 1),
{
    let sw = |p: int| if p == j - 1 { j } else if p == j { j - 1 } else { p };
    assert forall|p: int| 0 <= p < k.len() implies has_pair(ki, vi, #[trigger] k[p], v[p]) by {
        let x = sw(p);
        assert(k[p] == k0[x] && v[p] == v0[x]);
        assert(has_pair(ki, vi, k0[x], v0[x]));
    }
    assert forall|m: int| 0 <= m < ki.len() implies has_pair(k, v, #[trigger] ki[m], vi[m]) by {
        assert(has_pair(k0, v0, ki[m], vi[m]));
        let x = choose|x: int| 0 <= x < k0.len() && #[trigger] k0[x] == ki[m] && v0[x] == vi[m];
        let y = sw(x);
        assert(k[y] == k0[x] && v[y] == v0[x]);
    }
    assert forall|p: int, q: int| 0 <= p < q <= i && p != j - 1 && q != j - 1 implies #[trigger] k[p] >= #[trigger] k[q] by {
        assert(k[p] == k0[sw(p)] && k[q] == k0[sw(q)]);
    }
    assert forall|q: int| j - 1 < q <= i implies k[j - 1] > #[trigger] k[q] by {
        assert(k[j - 1] == k0[j]);
        if q == j {
            assert(k[q] == k0[j - 1]);
        } else {
            assert(k[q] == k0[q]);
        }
    }
}

/// When the inserted entry stops at `j` (the start, or after a key at least its own), the first
/// `i + 1` keys never increase.
proof fn lemma_insertion_done(k: Seq<u64>, n: int, i: int, j: int)
    requires
        1 <= i < n,
        0 <= j <= i,
        k.len() == n,
        forall|p: int, q: int| 0 <= p < q <= i && p != j && q != j ==> #[trigger] k[p] >= #[trigger] k[q],
        forall|q: int| j < q <= i ==> k[j] > #[trigger] k[q],
        j == 0 || k[j - 1] >= k[j],
    ensures
        forall|p: int, q: int| 0 <= p < q < i + 1 ==> #[trigger] k[p] >= #[trigger] k[q],
{
    assert forall|p: int, q: int| 0 <= p < q < i + 1 implies #[trigger] k[p] >= #[trigger] k[q] by {
        if q == j && p < j - 1 {
            assert(k[p] >= k[j - 1]);
        }
    }
}

/// Nothing is merged yet.
proof fn lemma_merge_start(keys: Seq<u64>, left: Seq<usize>, right: Seq<usize>)
    requires
        in_range(left, keys.len() as int),
        in_range(right, keys.len() as int),
        sorted_desc(left, keys),
        sorted_desc(right, keys),
        left.len() + right.len() <= usize::MAX,
    ensures
        merge_inv(Seq::<usize>::empty(), keys, left, right, 0, 0),
{
    broadcast use group_to_multiset_ensures;
    assert(left.subrange(0, 0) =~= Seq::<usize>::empty());
    assert(right.subrange(0, 0) =~= Seq::<usize>::empty());
    assert(Seq::<usize>::empty().to_multiset() =~= Multiset::empty());
    assert(Multiset::<usize>::empty().add(Multiset::empty()) =~= Multiset::empty());
}

/// Taking `left[i]`, whose key is at least that of the next one of `right`, keeps the invariant.
proof fn lemma_merge_left(r0: Seq<usize>, r: Seq<usize>, keys: Seq<u64>, left: Seq<usize>, right: Seq<usize>, i: int, j: int)
    requires
        merge_inv(r0, keys, left, right, i, j),
        i < left.len(),
        j < right.len() ==> keys[left[i] as int] >= keys[right[j] as int],
        r == r0.push(left[i]),
    ensures
        merge_inv(r, keys, left, right, i + 1, j),
{
    broadcast use group_to_multiset_ensures;
    assert(left.subrange(0, i + 1) =~= left.subrange(0, i).push(left[i]));
    assert(r.to_multiset() =~= r0.to_multiset().insert(left[i]));
    assert(left.subrange(0, i + 1).to_multiset() =~= left.subrange(0, i).to_multiset().insert(left[i]));
    assert(r.to_multiset() =~= left.subrange(0, i + 1).to_multiset().add(right.subrange(0, j).to_multiset()));
    lemma_push_sorted(r0, r, keys);
    if i + 1 < left.len() {
        assert(keys[left[i] as int] >= keys[left[i + 1] as int]);
    }
}

/// Taking `right[j]`, whose key is above that of the next one of `left`, keeps the invariant.
proof fn lemma_merge_right(r0: Seq<usize>, r: Seq<usize>, keys: Seq<u64>, left: Seq<usize>, right: Seq<usize>, i: int, j: int)
    requires
        merge_inv(r0, keys, left, right, i, j),
        j < right.len(),
        i < left.len() ==> keys[left[i] as int] < keys[right[j] as int],
        r == r0.push(right[j]),
    ensures
        merge_inv(r, keys, left, right, i, j + 1),
{
    broadcast use group_to_multiset_ensures;
    assert(right.subrange(0, j + 1) =~= right.subrange(0, j).push(right[j]));
    assert(r.to_multiset() =~= r0.to_multiset().insert(right[j]));
    assert(right.subrange(0, j + 1).to_multiset() =~= right.subrange(0, j).to_multiset().insert(right[j]));
    assert(r.to_multiset() =~= left.subrange(0, i).to_multiset().add(right.subrange(0, j + 1).to_multiset()));
    lemma_push_sorted(r0, r, keys);
    if j + 1 < right.len() {
        assert(keys[right[j] as int] >= keys[right[j + 1] as int]);
    }
}

/// Appending a position whose key is at most that of the last one keeps `r` sorted.
proof fn lemma_push_sorted(r0: Seq<usize>, r: Seq<usize>, keys: Seq<u64>)
    requires
        sorted_desc(r0, keys),
        r.len() == r0.len() + 1,
        forall|p: int| 0 <= p < r0.len() ==> #[trigger] r[p] == r0[p],
        r0.len() > 0 ==> keys[r0.last() as int] >= keys[r.last() as int],
    ensures
        sorted_desc(r, keys),
{
    assert forall|p: int, q: int| 0 <= p < q < r.len() implies keys[#[trigger] r[p] as int] >= keys[#[trigger] r[q] as int] by {
        assert(r[p] == r0[p]);
        if q == r.len() - 1 {
            if p < r0.len() - 1 {
                assert(keys[r0[p] as int] >= keys[r0[r0.len() - 1] as int]);
            }
        } else {
            assert(r[q] == r0[q]);
        }
    }
}

/// The positions from `lo` to `hi` are those from `lo` to `mid` and then those from `mid` to `hi`.
proof fn lemma_split(v: Seq<usize>, lo: int, mid: int, hi: int)
    requires
        0 <= lo <= mid <= hi <= v.len(),
    ensures
        v.subrange(lo, hi).to_multiset()
            == v.subrange(lo, mid).to_multiset().add(v.subrange(mid, hi).to_multiset()),
{
    assert(v.subrange(lo, hi) =~= v.subrange(lo, mid) + v.subrange(mid, hi));
    lemma_multiset_commutative(v.subrange(lo, mid), v.subrange(mid, hi));
}

} // verus!
