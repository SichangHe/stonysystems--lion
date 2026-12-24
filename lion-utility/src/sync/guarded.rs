//! The trusted leaves under `Semaphore` and `Mutex`: a lock whose contents keep an invariant, and
//! data that only who has a semaphore's only permit can reach.
#![cfg_attr(verus_keep_ghost, verus::trusted)]

use crate::sync::permit_kernel::{Grant, PermitsId};
use crate::sync::owner::HasSemaphore;
use crate::sync::semaphore::Permit;
use std::cell::UnsafeCell;
use std::sync::{Mutex, PoisonError};
use vstd::prelude::*;

verus! {

pub trait Invariant: Sized {
  /// Does not change, unlike what is in the lock.
  type Id;

  spec fn inv(self, id: Self::Id) -> bool;

  /// Whether one who has the lock may leave `after` where it found `self`.
  spec fn may_become(self, after: Self) -> bool;
}

/// `std::sync::Mutex`, for which vstd has no specs.
#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
pub struct Lock<T: Invariant>(Mutex<T>);

impl<T: Invariant> Lock<T> {
  pub uninterp spec fn id(&self) -> T::Id;

  /// At some time, somebody who had this lock changed the contents from `before` to `after`. Only `with` shows it.
  pub uninterp spec fn has_changed(&self, before: T, after: T) -> bool;

  #[verifier::external_body]
  pub const fn new(value: T, id: Ghost<T::Id>) -> (r: Self)
    requires value.inv(id@),
    ensures r.id() == id@,
  {
    Lock(Mutex::new(value))
  }

  /// `f` must not run the user's code, which Verus does not check: it may take this lock again, or
  /// panic in the middle of a change. A waker's `clone`, `drop` and `wake` are the user's code.
  /// Nor may `f` take this lock itself: Verus does not notice.
  #[verifier::external_body]
  #[inline(always)]
  pub fn with<R>(&self, f: impl FnOnce(&mut T) -> R) -> (r: R)
    requires
      forall |value: &mut T| value.inv(self.id()) ==> #[trigger] f.requires((value,)),
      forall |value: &mut T, r: R| value.inv(self.id()) && #[trigger] f.ensures((value,), r)
        ==> final(value).inv(self.id()) && value.may_become(*final(value)),
    ensures
      exists |value: &mut T| value.inv(self.id()) && #[trigger] f.ensures((value,), r)
        && self.has_changed(*value, *final(value)),
  {
    f(&mut self.0.lock().unwrap_or_else(PoisonError::into_inner))
  }
}

/// Whether `grant` is the only permit there is, see `Grant::lemma_only_one`.
pub open spec fn is_key(grant: Grant, id: PermitsId) -> bool {
  grant.id() == id && id.limit == Some(1nat) && grant.n() == 1
}

/// What the only permit of the semaphore `id` guards. Not a `PCell`: its permission would name `T`,
/// and then Rust would not turn an `Arc<Mutex<[u8; 3]>>` into an `Arc<Mutex<[u8]>>`.
/// Says nothing of the data's value.
#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
pub struct Data<T: ?Sized>(UnsafeCell<T>);

impl<T> Data<T> {
  #[verifier::external_body]
  pub const fn new(data: T, id: Ghost<PermitsId>) -> (r: Self)
    ensures r.id() == id@,
  {
    Data(UnsafeCell::new(data))
  }

  #[verifier::external]
  pub fn into_inner(self) -> T {
    self.0.into_inner()
  }
}

impl<T: ?Sized> Data<T> {
  pub uninterp spec fn id(&self) -> PermitsId;

  #[verifier::external_body]
  #[inline(always)]
  pub fn whole(&self) -> (r: Part<T>)
    ensures r.id() == self.id(),
  {
    Part(self.0.get())
  }

  #[verifier::external]
  pub fn get_mut(&mut self) -> &mut T {
    self.0.get_mut()
  }
}

/// A pointer to a part of a `Data`.
///
/// Whoever keeps it must also keep the `Data` alive and in its place. Verus cannot say that: a
/// guard borrows or counts its mutex, but no spec tells that the data lies in there.
#[verifier::external_body]
#[verifier::reject_recursive_types(U)]
pub struct Part<U: ?Sized>(*mut U);

impl<U: ?Sized> Part<U> {
  /// The semaphore whose permit guards it.
  pub uninterp spec fn id(&self) -> PermitsId;

  #[verifier::external_body]
  #[inline(always)]
  pub fn get<'a>(&'a self, grant: &'a Grant) -> &'a U
    requires is_key(*grant, self.id()),
  {
    // SAFETY: while `grant` is borrowed, nobody can have the `&mut Grant` for `get_mut`.
    unsafe { &*self.0 }
  }

  #[verifier::external_body]
  #[inline(always)]
  pub fn get_mut<'a>(&'a self, grant: &'a mut Grant) -> &'a mut U
    requires is_key(*old(grant), self.id()),
    ensures *final(grant) == *old(grant),
    opens_invariants none
    no_unwind
  {
    // SAFETY: there is no other grant, and this one is borrowed as long as the result.
    unsafe { &mut *self.0 }
  }

  /// The part that `f` finds, if any. vstd has no permission for a part that a closure finds.
  #[verifier::external_body]
  #[inline(always)]
  pub(super) fn narrow<S: HasSemaphore, V: ?Sized>(self, permit: &mut Permit<S>, f: impl FnOnce(&mut U) -> Option<&mut V>)
    -> (r: Result<Part<V>, Self>)
    requires
      is_key(old(permit).grant, self.id()),
      forall |whole: &mut U| #[trigger] f.requires((whole,)),
    ensures
      *final(permit) == *old(permit),
      match r {
        Ok(part) => part.id() == self.id(),
        Err(part) => part == self,
      },
  {
    // SAFETY: as in `get_mut`. `f` can keep nothing, since it must work for any lifetime.
    match f(unsafe { &mut *self.0 }) {
      Some(part) => Ok(Part(part)),
      None => Err(self),
    }
  }
}

}

// SAFETY: a thread reaches the data only with the permit, so one at a time.
unsafe impl<T: ?Sized + Send> Send for Data<T> {}
unsafe impl<T: ?Sized + Send> Sync for Data<T> {}

// SAFETY: with the permit, it is as good as a `&mut U`; without, it is of no use.
unsafe impl<U: ?Sized + Send> Send for Part<U> {}
unsafe impl<U: ?Sized + Send + Sync> Sync for Part<U> {}
