//! `std::sync::Mutex` with an invariant for what is in it. vstd has no such lock: its `RwLock`
//! spins, and never drops what is in it.

#![cfg_attr(verus_keep_ghost, verus::trusted)]

use std::sync::{Mutex, MutexGuard};
use vstd::prelude::*;

verus! {

pub trait Invariant: Sized {
  /// Does not change, unlike what is in the lock.
  type Constant;

  spec fn inv(self, constant: Self::Constant) -> bool;
}

/// `None` only from `Locked::take` to `Taken::put`.
#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
pub struct Lock<T: Invariant>(Mutex<Option<T>>);

#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
pub struct Locked<'a, T: Invariant>(MutexGuard<'a, Option<T>>);

#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
pub struct Taken<'a, T: Invariant>(MutexGuard<'a, Option<T>>);

impl<T: Invariant> Lock<T> {
  pub uninterp spec fn constant(&self) -> T::Constant;

  #[verifier::external_body]
  pub fn new(value: T, constant: Ghost<T::Constant>) -> (r: Self)
    requires value.inv(constant@),
    ensures r.constant() == constant@,
  {
    Lock(Mutex::new(Some(value)))
  }

  #[verifier::external_body]
  pub fn lock(&self) -> (r: Locked<'_, T>)
    ensures
      r.constant() == self.constant(),
      r@.inv(self.constant()),
  {
    Locked(self.0.lock().unwrap_or_else(|e| e.into_inner()))
  }
}

impl<T: Invariant> View for Locked<'_, T> {
  type V = T;

  uninterp spec fn view(&self) -> T;
}

/// If a `Taken` is dropped, these panic from then on.
impl<'a, T: Invariant> Locked<'a, T> {
  pub uninterp spec fn constant(&self) -> T::Constant;

  #[verifier::external_body]
  pub fn get(&self) -> (r: &T)
    ensures *r == self@,
  {
    self.0.as_ref().expect("taken and never put back")
  }

  #[verifier::external_body]
  pub fn take(mut self) -> (r: (T, Taken<'a, T>))
    ensures
      r.0 == self@,
      r.1.constant() == self.constant(),
  {
    (self.0.take().expect("taken and never put back"), Taken(self.0))
  }
}

impl<T: Invariant> Taken<'_, T> {
  pub uninterp spec fn constant(&self) -> T::Constant;

  /// Also unlocks.
  #[verifier::external_body]
  pub fn put(mut self, value: T)
    requires value.inv(self.constant()),
  {
    *self.0 = Some(value);
  }
}

}
