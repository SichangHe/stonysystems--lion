//! `std::sync::Mutex` with an invariant for what is in it. vstd has no such lock: its `RwLock`
//! spins, and never drops what is in it.
//!
//! The contents change in place only, while `Locked::open`'s invariant is open. Closing it takes
//! the proof that they are whole again, so no code can take them out and forget to put them back.

#![cfg_attr(verus_keep_ghost, verus::trusted)]

use std::marker::PhantomData;
use std::mem::ManuallyDrop;
use std::sync::{Mutex, MutexGuard};
use vstd::cell::pcell::{PCell, PointsTo};
use vstd::cell::CellId;
use vstd::invariant::{InvariantPredicate, LocalInvariant};
use vstd::prelude::*;

/// Unlike a `PCell`, drops what is in it. `Send` only if `T` is.
struct Contents<T>(ManuallyDrop<PCell<T>>, PhantomData<T>);

impl<T> Drop for Contents<T> {
  fn drop(&mut self) {
    // Safety: nothing uses the cell after this.
    let cell = unsafe { ManuallyDrop::take(&mut self.0) };
    drop(cell.into_inner(Tracked::assume_new()));
  }
}

verus! {

pub trait Invariant: Sized {
  /// Does not change, unlike what is in the lock.
  type Constant;

  spec fn inv(self, constant: Self::Constant) -> bool;
}

pub struct LockInv;

impl<T: Invariant> InvariantPredicate<(CellId, T::Constant), PointsTo<T>> for LockInv {
  open spec fn inv(k: (CellId, T::Constant), contents: PointsTo<T>) -> bool {
    contents.id() == k.0 && contents.value().inv(k.1)
  }
}

#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
pub struct Lock<T: Invariant>(Mutex<Contents<T>>);

/// Unlocks when dropped.
#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
pub struct Locked<'a, T: Invariant>(MutexGuard<'a, Contents<T>>);

impl<T: Invariant> Lock<T> {
  pub uninterp spec fn constant(&self) -> T::Constant;

  #[verifier::external_body]
  pub fn new(value: T, constant: Ghost<T::Constant>) -> (r: Self)
    requires value.inv(constant@),
    ensures r.constant() == constant@,
  {
    Lock(Mutex::new(Contents(ManuallyDrop::new(PCell::new(value).0), PhantomData)))
  }

  /// A panic with the lock held leaves the contents whole: none can happen while they change.
  #[verifier::external_body]
  pub fn lock(&self) -> (r: Locked<'_, T>)
    ensures r.constant() == self.constant(),
  {
    Locked(self.0.lock().unwrap_or_else(|e| e.into_inner()))
  }
}

impl<T: Invariant> Locked<'_, T> {
  pub uninterp spec fn constant(&self) -> T::Constant;

  #[verifier::external_body]
  pub fn get(&self) -> (r: &T)
    ensures r.inv(self.constant()),
  {
    self.0.0.borrow(Tracked::assume_new())
  }

  /// The cell with the contents, and the permission to use it, behind an invariant. Borrows the
  /// guard for as long, so that nothing else reaches the contents.
  #[verifier::external_body]
  pub fn open(&mut self)
    -> (r: (&PCell<T>, Tracked<&LocalInvariant<(CellId, T::Constant), PointsTo<T>, LockInv>>))
    ensures
      final(self).constant() == old(self).constant(),
      r.1@.constant() == (r.0.id(), old(self).constant()),
      r.1@.namespace() == 4,
  {
    (&*self.0.0, Tracked::assume_new())
  }
}

}
