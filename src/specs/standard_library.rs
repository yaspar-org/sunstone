// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Here we are defining some contracts for `std` functions Verus has no specification for. If Verus
//! gets updated to add specs for any of these, probably should use those and remove them from here.

#![allow(unused_braces)]

use vstd::prelude::*;

verus! {

// The target is 64-bit (`usize` is 8 bytes). This gets expanded to an assertion that is evaluated
// at compile time, so build will fail if we are on a machine where this isn't true.
global size_of usize == 8;

// TRUSTED: `die` never returns: it panics with `msg`.
#[verifier::external_body]
pub(crate) fn die(msg: &'static str)
    ensures
        false,
{
    panic!("{}", msg)
}

/// Panics with `msg`. `requires false`: the proof shows that no call is reached, so only a caller
/// that is not verified, breaking a `requires` or an `ensures` the proof assumes, can reach one.
#[verifier::external_body]
pub(crate) fn contract_broken(msg: &'static str)
    requires
        false,
{
    panic!("{}", msg)
}

#[allow(unused_imports)]
use crate::proof::refutation::*;
#[allow(unused_imports)]
use crate::specs::satisfiability::*;

// TRUSTED: `i32::unsigned_abs` is the absolute value.
#[allow(unsafe_code)]
pub assume_specification[ i32::unsigned_abs ](x: i32) -> (r: u32)
    ensures
        r as int == abs_lit(x as int),
;

// TRUSTED: `Option::as_deref_mut` on `None` returns `None` and leaves it `None`; on `Some` it
// returns `Some` and leaves it `Some`. Nothing is claimed about the value behind the returned
// reference, which the caller may change.
#[allow(unsafe_code)]
pub assume_specification<T: core::ops::DerefMut>[ Option::<T>::as_deref_mut ](
    o: &mut Option<T>,
) -> (r: Option<&mut <T as core::ops::Deref>::Target>)
    ensures
        (*old(o)).is_none() ==> (*final(o)).is_none() && r.is_none(),
        (*old(o)).is_some() ==> (*final(o)).is_some() && r.is_some(),
;

// TRUSTED: `std::mem::take` returns the old value and leaves the default in its place.
#[allow(unsafe_code)]
pub assume_specification<T: Default>[ core::mem::take::<T> ](dest: &mut T) -> (r: T)
    ensures
        r == *old(dest),
        call_ensures(T::default, (), *final(dest)),
;

// TRUSTED: `VecDeque::is_empty` is whether the queue has no elements.
#[allow(unsafe_code)]
pub assume_specification<T, A: core::alloc::Allocator>[ std::collections::VecDeque::<T, A>::is_empty ](
    v: &std::collections::VecDeque<T, A>,
) -> (r: bool)
    ensures
        r == (v@.len() == 0),
;

} // verus!
