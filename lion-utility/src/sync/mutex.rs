#![cfg_attr(verus_keep_ghost, verus::trusted)]

use super::block_on;
use std::fmt::{Debug, Display, Formatter};
use std::ops::{Deref, DerefMut};
use std::sync::Arc;
use tokio::sync;

pub use sync::{MappedMutexGuard, OwnedMappedMutexGuard, TryLockError};

#[repr(transparent)]
#[derive(Default)]
pub struct Mutex<T: ?Sized>(sync::Mutex<T>);

#[must_use = "if unused the Mutex will immediately unlock"]
pub struct MutexGuard<'a, T: ?Sized> {
  guard: sync::MutexGuard<'a, T>,
  mutex: &'a Mutex<T>,
}

#[must_use = "if unused the Mutex will immediately unlock"]
pub struct OwnedMutexGuard<T: ?Sized> {
  guard: sync::OwnedMutexGuard<T>,
  mutex: Arc<Mutex<T>>,
}

impl<T> Mutex<T> {
  pub const fn new(data: T) -> Self {
    Mutex(sync::Mutex::const_new(data))
  }

  pub const fn const_new(data: T) -> Self {
    Self::new(data)
  }

  pub fn into_inner(self) -> T {
    self.0.into_inner()
  }
}

impl<T: ?Sized> Mutex<T> {
  pass! {
    fn get_mut(&mut self) -> &mut T;
  }

  arc_of_tokios!(sync::Mutex<T>);

  pub async fn lock(&self) -> MutexGuard<'_, T> {
    MutexGuard { guard: self.0.lock().await, mutex: self }
  }

  pub fn try_lock(&self) -> Result<MutexGuard<'_, T>, TryLockError> {
    Ok(MutexGuard { guard: self.0.try_lock()?, mutex: self })
  }

  #[track_caller]
  pub fn blocking_lock(&self) -> MutexGuard<'_, T> {
    block_on(self.lock())
  }

  pub async fn lock_owned(self: Arc<Self>) -> OwnedMutexGuard<T> {
    OwnedMutexGuard { guard: self.clone().tokios().lock_owned().await, mutex: self }
  }

  pub fn try_lock_owned(self: Arc<Self>) -> Result<OwnedMutexGuard<T>, TryLockError> {
    Ok(OwnedMutexGuard { guard: self.clone().tokios().try_lock_owned()?, mutex: self })
  }

  #[track_caller]
  pub fn blocking_lock_owned(self: Arc<Self>) -> OwnedMutexGuard<T> {
    block_on(self.lock_owned())
  }
}

impl<T> From<T> for Mutex<T> {
  fn from(data: T) -> Self {
    Self::new(data)
  }
}

impl<T: ?Sized + Debug> Debug for Mutex<T> {
  fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
    self.0.fmt(f)
  }
}

impl<'a, T: ?Sized> MutexGuard<'a, T> {
  pub fn map<U: ?Sized>(this: Self, f: impl FnOnce(&mut T) -> &mut U) -> MappedMutexGuard<'a, U> {
    sync::MutexGuard::map(this.guard, f)
  }

  pub fn try_map<U: ?Sized>(
    Self { guard, mutex }: Self,
    f: impl FnOnce(&mut T) -> Option<&mut U>,
  ) -> Result<MappedMutexGuard<'a, U>, Self> {
    sync::MutexGuard::try_map(guard, f).map_err(|guard| Self { guard, mutex })
  }

  pub fn mutex(this: &Self) -> &'a Mutex<T> {
    this.mutex
  }
}

impl<T: ?Sized> OwnedMutexGuard<T> {
  pub fn map<U: ?Sized>(this: Self, f: impl FnOnce(&mut T) -> &mut U) -> OwnedMappedMutexGuard<T, U> {
    sync::OwnedMutexGuard::map(this.guard, f)
  }

  pub fn try_map<U: ?Sized>(
    Self { guard, mutex }: Self,
    f: impl FnOnce(&mut T) -> Option<&mut U>,
  ) -> Result<OwnedMappedMutexGuard<T, U>, Self> {
    sync::OwnedMutexGuard::try_map(guard, f).map_err(|guard| Self { guard, mutex })
  }

  pub fn mutex(this: &Self) -> &Arc<Mutex<T>> {
    &this.mutex
  }
}

macro_rules! reaches_the_data {
  ($Guard:ty) => {
    impl<T: ?Sized> Deref for $Guard {
      type Target = T;

      fn deref(&self) -> &T {
        &self.guard
      }
    }

    impl<T: ?Sized> DerefMut for $Guard {
      fn deref_mut(&mut self) -> &mut T {
        &mut self.guard
      }
    }

    impl<T: ?Sized + Debug> Debug for $Guard {
      fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        self.guard.fmt(f)
      }
    }

    impl<T: ?Sized + Display> Display for $Guard {
      fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        self.guard.fmt(f)
      }
    }
  };
}

reaches_the_data!(MutexGuard<'_, T>);
reaches_the_data!(OwnedMutexGuard<T>);
