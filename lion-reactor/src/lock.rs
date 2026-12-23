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

/// The contents and the permission for them, so that whoever has this has both.
#[verifier::reject_recursive_types(T)]
struct Cell<T: Invariant> {
  cell: PCell<T>,
  perm: Tracked<LocalInvariant<(CellId, T::Constant), PointsTo<T>, LockInv>>,
  /// `Send` only if `T` is, unlike a `PCell`.
  _value: PhantomData<T>,
}

impl<T: Invariant> Cell<T> {
  #[verifier::type_invariant]
  spec fn wf(self) -> bool {
    self.perm@.constant().0 == self.cell.id() && self.perm@.namespace() == 4
  }

  spec fn constant(self) -> T::Constant {
    self.perm@.constant().1
  }

  fn new(value: T, Ghost(constant): Ghost<T::Constant>) -> (r: Self)
    requires value.inv(constant),
    ensures r.constant() == constant,
  {
    let (cell, Tracked(perm)) = PCell::new(value);
    let tracked perm = LocalInvariant::new((cell.id(), constant), perm, 4);
    Cell { cell, perm: Tracked(perm), _value: PhantomData }
  }

  fn into_inner(self) -> (r: T)
    ensures r.inv(self.constant()),
  {
    proof { use_type_invariant(&self); }
    let Cell { cell, perm: Tracked(perm), _value: _ } = self;
    cell.into_inner(Tracked(perm.into_inner()))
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
    Lock(Mutex::new(Contents(ManuallyDrop::new(Cell::new(value, constant)))))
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

  /// What the mutex holds. The claim is that it is what `Lock::new` put there.
  #[verifier::external_body]
  fn contents(&self) -> (r: &Cell<T>)
    ensures r.constant() == self.constant(),
  {
    &self.0.0
  }

  /// Trusted, since a vstd invariant lends nothing beyond the block that opens it, and in such a
  /// block nothing may panic, as cloning a waker may. While this reference lives, `open` cannot
  /// be called: it needs the guard for itself.
  #[verifier::external_body]
  pub fn get(&self) -> (r: &T)
    ensures r.inv(self.constant()),
  {
    self.contents().cell.borrow(Tracked::assume_new())
  }

  /// The cell with the contents, and the permission to use it, behind an invariant. Borrows the
  /// guard for as long, so that nothing else reaches the contents.
  pub fn open(&mut self)
    -> (r: (&PCell<T>, Tracked<&LocalInvariant<(CellId, T::Constant), PointsTo<T>, LockInv>>))
    ensures
      final(self).constant() == old(self).constant(),
      r.1@.constant() == (r.0.id(), old(self).constant()),
      r.1@.namespace() == 4,
  {
    let contents = self.contents();
    proof { use_type_invariant(contents); }
    (&contents.cell, Tracked(contents.perm.borrow()))
  }
}

}

/// Drops what is in the cell, which a `PCell` does not.
struct Contents<T: Invariant>(ManuallyDrop<Cell<T>>);

// Trusted, since Verus has no specs for `ManuallyDrop::take` and does not let a `drop` panic.
impl<T: Invariant> Drop for Contents<T> {
  fn drop(&mut self) {
    // SAFETY: nothing uses the cell after this.
    drop(unsafe { ManuallyDrop::take(&mut self.0) }.into_inner());
  }
}
