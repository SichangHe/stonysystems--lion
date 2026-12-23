//! `Mutex`: a semaphore with one permit, and the data.
#![cfg_attr(verus_keep_ghost, verus::trusted)]

use crate::sync::block_on;
use crate::sync::semaphore::{Acquire, HasSemaphore, Permit, Semaphore};
use std::cell::UnsafeCell;
use std::fmt::{Debug, Display, Formatter};
use std::ops::{Deref, DerefMut};
use std::sync::Arc;

pub struct Mutex<T: ?Sized> {
  semaphore: Semaphore,
  data: UnsafeCell<T>,
}

// SAFETY: only who holds the permit reaches the data.
unsafe impl<T: ?Sized + Send> Send for Mutex<T> {}
unsafe impl<T: ?Sized + Send> Sync for Mutex<T> {}

#[derive(Debug)]
pub struct TryLockError(());

impl Display for TryLockError {
  fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
    write!(f, "operation would block")
  }
}

impl std::error::Error for TryLockError {}

impl<T> Mutex<T> {
  pub const fn new(data: T) -> Self {
    Mutex { semaphore: Semaphore::new(1), data: UnsafeCell::new(data) }
  }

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
    Guard { data: self.data.get(), permit }
  }

  pub async fn lock_owned(self: Arc<Self>) -> OwnedMutexGuard<T> {
    let permit = Acquire::new(self, 1).await.expect("nobody closes it");
    Guard { data: permit.semaphore().data.get(), permit }
  }

  pub fn try_lock(&self) -> Result<MutexGuard<'_, T>, TryLockError> {
    let permit = Permit::try_new(self, 1).map_err(|_| TryLockError(()))?;
    Ok(Guard { data: self.data.get(), permit })
  }

  pub fn try_lock_owned(self: Arc<Self>) -> Result<OwnedMutexGuard<T>, TryLockError> {
    let permit = Permit::try_new(self, 1).map_err(|_| TryLockError(()))?;
    Ok(Guard { data: permit.semaphore().data.get(), permit })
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

impl<T: ?Sized> HasSemaphore for &Mutex<T> {
  fn semaphore(&self) -> &Semaphore {
    &self.semaphore
  }
}

impl<T: ?Sized> HasSemaphore for Arc<Mutex<T>> {
  fn semaphore(&self) -> &Semaphore {
    &self.semaphore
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
pub struct Guard<S: HasSemaphore, U: ?Sized> {
  data: *mut U,
  permit: Permit<S>,
}

pub type MutexGuard<'a, T> = Guard<&'a Mutex<T>, T>;
pub type OwnedMutexGuard<T> = Guard<Arc<Mutex<T>>, T>;
pub type MappedMutexGuard<'a, U> = Guard<&'a Semaphore, U>;
pub type OwnedMappedMutexGuard<T, U = T> = Guard<Arc<Mutex<T>>, U>;

// SAFETY: a guard is as good as a `&mut U`.
unsafe impl<S: HasSemaphore + Send, U: ?Sized + Send> Send for Guard<S, U> {}
unsafe impl<S: HasSemaphore + Sync, U: ?Sized + Send + Sync> Sync for Guard<S, U> {}

impl<S: HasSemaphore, U: ?Sized> Guard<S, U> {
  /// Keeps the lock, but gives only the part that `f` finds.
  fn try_part<V: ?Sized>(self, f: impl FnOnce(&mut U) -> Option<&mut V>) -> Result<Guard<S, V>, Self> {
    // SAFETY: this guard has the lock, and the new one takes it over.
    match f(unsafe { &mut *self.data }) {
      Some(part) => Ok(Guard { data: part, permit: self.permit }),
      None => Err(self),
    }
  }
}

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
    let Guard { data, permit } = this.try_part(f)?;
    Ok(Guard { data, permit: permit.map_owner(|mutex| &mutex.semaphore) })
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

impl<S: HasSemaphore, U: ?Sized> Deref for Guard<S, U> {
  type Target = U;

  fn deref(&self) -> &U {
    // SAFETY: this guard has the lock.
    unsafe { &*self.data }
  }
}

impl<S: HasSemaphore, U: ?Sized> DerefMut for Guard<S, U> {
  fn deref_mut(&mut self) -> &mut U {
    // SAFETY: as above.
    unsafe { &mut *self.data }
  }
}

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
