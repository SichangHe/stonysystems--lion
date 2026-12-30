#![cfg_attr(verus_keep_ghost, verus::trusted)]

use super::block_on;
use std::sync::Arc;
use tokio::sync::{self, RwLockReadGuard, RwLockWriteGuard, TryLockError};

#[repr(transparent)]
#[derive(Default)]
pub struct RwLock<T: ?Sized>(sync::RwLock<T>);

pub struct OwnedRwLockReadGuard<T: ?Sized, U: ?Sized = T> {
  guard: sync::OwnedRwLockReadGuard<T, U>,
  lock: Arc<RwLock<T>>,
}

pub struct OwnedRwLockWriteGuard<T: ?Sized> {
  guard: sync::OwnedRwLockWriteGuard<T>,
  lock: Arc<RwLock<T>>,
}

pub struct OwnedRwLockMappedWriteGuard<T: ?Sized, U: ?Sized = T> {
  guard: sync::OwnedRwLockMappedWriteGuard<T, U>,
  lock: Arc<RwLock<T>>,
}

impl<T> RwLock<T> {
  pub const fn new(data: T) -> Self {
    RwLock(sync::RwLock::const_new(data))
  }

  pub const fn const_new(data: T) -> Self {
    Self::new(data)
  }

  #[track_caller]
  pub const fn with_max_readers(data: T, n: u32) -> Self {
    RwLock(sync::RwLock::const_with_max_readers(data, n))
  }

  #[track_caller]
  pub const fn const_with_max_readers(data: T, n: u32) -> Self {
    Self::with_max_readers(data, n)
  }

  pub fn into_inner(self) -> T {
    self.0.into_inner()
  }
}

impl<T: ?Sized> RwLock<T> {
  pass! {
    async fn read(&self) -> RwLockReadGuard<'_, T>;
    fn try_read(&self) -> Result<RwLockReadGuard<'_, T>, TryLockError>;
    async fn write(&self) -> RwLockWriteGuard<'_, T>;
    fn try_write(&self) -> Result<RwLockWriteGuard<'_, T>, TryLockError>;
    fn get_mut(&mut self) -> &mut T;
  }

  arc_of_tokios!(sync::RwLock<T>);

  #[track_caller]
  pub fn blocking_read(&self) -> RwLockReadGuard<'_, T> {
    block_on(self.read())
  }

  #[track_caller]
  pub fn blocking_write(&self) -> RwLockWriteGuard<'_, T> {
    block_on(self.write())
  }

  pub async fn read_owned(self: Arc<Self>) -> OwnedRwLockReadGuard<T> {
    OwnedRwLockReadGuard { guard: self.clone().tokios().read_owned().await, lock: self }
  }

  pub fn try_read_owned(self: Arc<Self>) -> Result<OwnedRwLockReadGuard<T>, TryLockError> {
    Ok(OwnedRwLockReadGuard { guard: self.clone().tokios().try_read_owned()?, lock: self })
  }

  #[track_caller]
  pub fn blocking_read_owned(self: Arc<Self>) -> OwnedRwLockReadGuard<T> {
    block_on(self.read_owned())
  }

  pub async fn write_owned(self: Arc<Self>) -> OwnedRwLockWriteGuard<T> {
    OwnedRwLockWriteGuard { guard: self.clone().tokios().write_owned().await, lock: self }
  }

  pub fn try_write_owned(self: Arc<Self>) -> Result<OwnedRwLockWriteGuard<T>, TryLockError> {
    Ok(OwnedRwLockWriteGuard { guard: self.clone().tokios().try_write_owned()?, lock: self })
  }

  #[track_caller]
  pub fn blocking_write_owned(self: Arc<Self>) -> OwnedRwLockWriteGuard<T> {
    block_on(self.write_owned())
  }
}

impl<T> From<T> for RwLock<T> {
  fn from(data: T) -> Self {
    Self::new(data)
  }
}

impl<T: ?Sized + std::fmt::Debug> std::fmt::Debug for RwLock<T> {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    self.0.fmt(f)
  }
}

/// 2 functions that narrow a guard. The second may find nothing.
macro_rules! narrows {
  ($map:ident, $try_map:ident: $From:ident ($($ref:tt)+) $Data:ident => $To:ident) => {
    pub fn $map<F: FnOnce($($ref)+ $Data) -> $($ref)+ V, V: ?Sized>(this: Self, f: F) -> $To<T, V> {
      $To { guard: sync::$From::$map(this.guard, f), lock: this.lock }
    }

    pub fn $try_map<F: FnOnce($($ref)+ $Data) -> Option<$($ref)+ V>, V: ?Sized>(
      Self { guard, lock }: Self,
      f: F,
    ) -> Result<$To<T, V>, Self> {
      match sync::$From::$try_map(guard, f) {
        Ok(guard) => Ok($To { guard, lock }),
        Err(guard) => Err(Self { guard, lock }),
      }
    }
  };
}

impl<T: ?Sized, U: ?Sized> OwnedRwLockReadGuard<T, U> {
  narrows!(map, try_map: OwnedRwLockReadGuard (&) U => OwnedRwLockReadGuard);

  pub fn rwlock(this: &Self) -> &Arc<RwLock<T>> {
    &this.lock
  }
}

impl<T: ?Sized> OwnedRwLockWriteGuard<T> {
  narrows!(map, try_map: OwnedRwLockWriteGuard (&mut) T => OwnedRwLockMappedWriteGuard);
  narrows!(downgrade_map, try_downgrade_map: OwnedRwLockWriteGuard (&) T => OwnedRwLockReadGuard);

  pub fn into_mapped(this: Self) -> OwnedRwLockMappedWriteGuard<T> {
    Self::map(this, |data| data)
  }

  pub fn downgrade(self) -> OwnedRwLockReadGuard<T> {
    Self::downgrade_map(self, |data| data)
  }

  pub fn rwlock(this: &Self) -> &Arc<RwLock<T>> {
    &this.lock
  }
}

impl<T: ?Sized, U: ?Sized> OwnedRwLockMappedWriteGuard<T, U> {
  narrows!(map, try_map: OwnedRwLockMappedWriteGuard (&mut) U => OwnedRwLockMappedWriteGuard);

  pub fn rwlock(this: &Self) -> &Arc<RwLock<T>> {
    &this.lock
  }
}

reaches_the_data!([T: ?Sized, U: ?Sized] OwnedRwLockReadGuard<T, U>, U);
reaches_the_data!([T: ?Sized] OwnedRwLockWriteGuard<T>, T);
changes_the_data!([T: ?Sized] OwnedRwLockWriteGuard<T>);
reaches_the_data!([T: ?Sized, U: ?Sized] OwnedRwLockMappedWriteGuard<T, U>, U);
changes_the_data!([T: ?Sized, U: ?Sized] OwnedRwLockMappedWriteGuard<T, U>);
