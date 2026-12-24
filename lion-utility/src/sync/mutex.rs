//! `Mutex`: a semaphore with one permit, and the data.
//!
//! Verified: who reaches the data has the only permit of the mutex's own semaphore.

use crate::sync::block_on;
#[cfg(verus_keep_ghost)]
use crate::sync::guarded::is_key;
use crate::sync::guarded::{Data, Part};
#[cfg(verus_keep_ghost)]
use crate::sync::permit_kernel::PermitsId;
use crate::sync::owner::HasSemaphore;
use crate::sync::semaphore::{Acquire, Permit, Semaphore};
use std::fmt::{Debug, Display, Formatter};
use std::ops::{Deref, DerefMut};
use std::sync::Arc;
use vstd::prelude::*;

verus! {

#[verifier::reject_recursive_types(T)]
pub struct Mutex<T: ?Sized> {
  semaphore: Semaphore,
  data: Data<T>,
}

impl<T> Mutex<T> {
  pub const fn new(data: T) -> Self {
    let semaphore = Semaphore::single();
    let ghost id = semaphore.id();
    Mutex { semaphore, data: Data::new(data, Ghost(id)) }
  }
}

impl<T: ?Sized> Mutex<T> {
  #[verifier::type_invariant]
  spec fn wf(&self) -> bool {
    self.semaphore.id().limit == Some(1nat) && self.data.id() == self.semaphore.id()
  }

  #[inline(always)]
  fn whole(&self) -> (r: Part<T>)
    ensures r.id() == self.semaphore.id() && r.id().limit == Some(1nat),
  {
    proof { use_type_invariant(self); }
    self.data.whole()
  }
}

impl<T: ?Sized> HasSemaphore for &Mutex<T> {
  closed spec fn permits_id(&self) -> PermitsId {
    self.semaphore.id()
  }

  #[inline(always)]
  fn semaphore(&self) -> &Semaphore {
    &self.semaphore
  }

  fn share(&self) -> Self {
    *self
  }
}

impl<T: ?Sized> HasSemaphore for Arc<Mutex<T>> {
  closed spec fn permits_id(&self) -> PermitsId {
    (**self).semaphore.id()
  }

  #[inline(always)]
  fn semaphore(&self) -> &Semaphore {
    &self.semaphore
  }

  fn share(&self) -> Self {
    self.clone()
  }
}

/// `data` is the mutex's, or a part of it. `S` keeps the mutex.
///
/// Threads may share it only if they may share a `U`, though they may always share the `Mutex`:
///
/// ```
/// let mutex = lion_utility::sync::Mutex::new(0);
/// let guard = mutex.try_lock().unwrap();
/// std::thread::scope(|s| { s.spawn(|| *guard); });
/// ```
/// ```compile_fail,E0277
/// let mutex = lion_utility::sync::Mutex::new(std::cell::Cell::new(0));
/// let guard = mutex.try_lock().unwrap();
/// std::thread::scope(|s| { s.spawn(|| guard.get()); });
/// ```
/// ```compile_fail,E0277
/// let mutex = std::sync::Arc::new(lion_utility::sync::Mutex::new(std::cell::Cell::new(0)));
/// let guard = mutex.try_lock_owned().unwrap();
/// std::thread::scope(|s| { s.spawn(|| guard.get()); });
/// ```
#[must_use = "if unused the Mutex will immediately unlock"]
#[verifier::reject_recursive_types(U)]
pub struct Guard<S: HasSemaphore, U: ?Sized> {
  data: Part<U>,
  permit: Permit<S>,
}

impl<S: HasSemaphore, U: ?Sized> Guard<S, U> {
  #[verifier::type_invariant]
  spec fn wf(self) -> bool {
    is_key(self.permit.grant, self.data.id())
  }

  #[inline(always)]
  fn reach(&mut self) -> &mut U
    opens_invariants none
    no_unwind
  {
    proof { use_type_invariant(&*self); use_type_invariant(&self.permit); }
    self.data.get_mut(&mut self.permit.grant)
  }

  /// Keeps the lock, but gives only the part that `f` finds.
  fn try_part<V: ?Sized>(self, f: impl FnOnce(&mut U) -> Option<&mut V>) -> Result<Guard<S, V>, Self>
    requires forall |whole: &mut U| #[trigger] f.requires((whole,)),
  {
    proof { use_type_invariant(&self); }
    let Guard { data, mut permit } = self;
    match data.narrow(&mut permit, f) {
      Ok(data) => Ok(Guard { data, permit }),
      Err(data) => Err(Guard { data, permit }),
    }
  }
}

impl<'a, T: ?Sized> Guard<&'a Mutex<T>, T> {
  /// `None` if it is not one permit, which cannot be.
  #[inline(always)]
  fn new(permit: Permit<&'a Mutex<T>>) -> Option<Self> {
    if permit.grant.n() != 1 {
      return None;
    }
    proof { use_type_invariant(&permit); }
    Some(Guard { data: permit.owner.whole(), permit })
  }

}

impl<'a, T: ?Sized, U: ?Sized> Guard<&'a Mutex<T>, U> {
  fn without_mutex(self) -> Guard<&'a Semaphore, U> {
    proof { use_type_invariant(&self); }
    let Guard { data, mut permit } = self;
    proof { use_type_invariant(&permit); }
    let grant = permit.take_all();
    Guard { data, permit: Permit { owner: &permit.owner.semaphore, grant } }
  }
}

impl<T: ?Sized> Guard<Arc<Mutex<T>>, T> {
  /// As the other `new`.
  #[inline(always)]
  fn new(permit: Permit<Arc<Mutex<T>>>) -> Option<Self> {
    if permit.grant.n() != 1 {
      return None;
    }
    proof { use_type_invariant(&permit); }
    Some(Guard { data: permit.owner.whole(), permit })
  }
}

impl<S: HasSemaphore, U: ?Sized> Deref for Guard<S, U> {
  type Target = U;

  #[inline(always)]
  fn deref(&self) -> &U {
    proof { use_type_invariant(self); }
    self.data.get(&self.permit.grant)
  }
}

impl<S: HasSemaphore, U: ?Sized> DerefMut for Guard<S, U> {
  #[inline(always)]
  fn deref_mut(&mut self) -> &mut U {
    self.reach()
  }
}

}

const ONE: &str = "asked for one permit";

#[derive(Debug)]
pub struct TryLockError(());

impl Display for TryLockError {
  fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
    write!(f, "operation would block")
  }
}

impl std::error::Error for TryLockError {}

impl<T> Mutex<T> {
  pub const fn const_new(data: T) -> Self {
    Self::new(data)
  }

  pub fn into_inner(self) -> T {
    self.data.into_inner()
  }
}

impl<T: ?Sized> Mutex<T> {
  pub async fn lock(&self) -> MutexGuard<'_, T> {
    let permit = Acquire::new(self, 1).await.expect("nobody closes it");
    MutexGuard::new(permit).expect(ONE)
  }

  pub async fn lock_owned(self: Arc<Self>) -> OwnedMutexGuard<T> {
    let permit = Acquire::new(self, 1).await.expect("nobody closes it");
    OwnedMutexGuard::new(permit).expect(ONE)
  }

  pub fn try_lock(&self) -> Result<MutexGuard<'_, T>, TryLockError> {
    let permit = Permit::try_new(self, 1).map_err(|_| TryLockError(()))?;
    Ok(MutexGuard::new(permit).expect(ONE))
  }

  pub fn try_lock_owned(self: Arc<Self>) -> Result<OwnedMutexGuard<T>, TryLockError> {
    let permit = Permit::try_new(self, 1).map_err(|_| TryLockError(()))?;
    Ok(OwnedMutexGuard::new(permit).expect(ONE))
  }

  pub fn blocking_lock(&self) -> MutexGuard<'_, T> {
    block_on(self.lock())
  }

  pub fn blocking_lock_owned(self: Arc<Self>) -> OwnedMutexGuard<T> {
    block_on(self.lock_owned())
  }

  pub fn get_mut(&mut self) -> &mut T {
    self.data.get_mut()
  }
}

impl<T> From<T> for Mutex<T> {
  fn from(data: T) -> Self {
    Self::new(data)
  }
}

impl<T: Default> Default for Mutex<T> {
  fn default() -> Self {
    Self::new(T::default())
  }
}

impl<T: ?Sized + Debug> Debug for Mutex<T> {
  fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
    match self.try_lock() {
      Ok(guard) => f.debug_struct("Mutex").field("data", &&*guard).finish(),
      Err(_) => f.debug_struct("Mutex").field("data", &format_args!("<locked>")).finish(),
    }
  }
}

pub type MutexGuard<'a, T> = Guard<&'a Mutex<T>, T>;
pub type OwnedMutexGuard<T> = Guard<Arc<Mutex<T>>, T>;
pub type MappedMutexGuard<'a, U> = Guard<&'a Semaphore, U>;
pub type OwnedMappedMutexGuard<T, U = T> = Guard<Arc<Mutex<T>>, U>;

impl<'a, T: ?Sized> MutexGuard<'a, T> {
  pub fn map<U: ?Sized>(this: Self, f: impl FnOnce(&mut T) -> &mut U) -> MappedMutexGuard<'a, U> {
    match Self::try_map(this, |data| Some(f(data))) {
      Ok(mapped) => mapped,
      Err(_) => unreachable!(),
    }
  }

  pub fn try_map<U: ?Sized>(
    this: Self,
    f: impl FnOnce(&mut T) -> Option<&mut U>,
  ) -> Result<MappedMutexGuard<'a, U>, Self> {
    this.try_part(f).map(Guard::without_mutex)
  }

  pub fn mutex(this: &Self) -> &'a Mutex<T> {
    this.permit.semaphore()
  }
}

impl<T: ?Sized> OwnedMutexGuard<T> {
  pub fn mutex(this: &Self) -> &Arc<Mutex<T>> {
    this.permit.semaphore()
  }
}

macro_rules! keeps_its_owner {
  ([$($generics:tt)*] $S:ty) => {
    impl<$($generics)*, U: ?Sized> Guard<$S, U> {
      pub fn map<V: ?Sized>(this: Self, f: impl FnOnce(&mut U) -> &mut V) -> Guard<$S, V> {
        match this.try_part(|data| Some(f(data))) {
          Ok(mapped) => mapped,
          Err(_) => unreachable!(),
        }
      }

      pub fn try_map<V: ?Sized>(
        this: Self,
        f: impl FnOnce(&mut U) -> Option<&mut V>,
      ) -> Result<Guard<$S, V>, Self> {
        this.try_part(f)
      }
    }
  };
}

keeps_its_owner!([T: ?Sized] Arc<Mutex<T>>);
keeps_its_owner!(['a] &'a Semaphore);

impl<S: HasSemaphore, U: ?Sized + Debug> Debug for Guard<S, U> {
  fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
    (**self).fmt(f)
  }
}

impl<S: HasSemaphore, U: ?Sized + Display> Display for Guard<S, U> {
  fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
    (**self).fmt(f)
  }
}
