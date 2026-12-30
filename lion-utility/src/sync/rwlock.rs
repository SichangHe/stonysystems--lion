#![cfg_attr(verus_keep_ghost, verus::trusted)]

use super::block_on;
use std::sync::Arc;
use tokio::sync::{self, OwnedRwLockReadGuard, OwnedRwLockWriteGuard, RwLockReadGuard, RwLockWriteGuard, TryLockError};

#[repr(transparent)]
#[derive(Default)]
pub struct RwLock<T: ?Sized>(sync::RwLock<T>);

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
    self.tokios().read_owned().await
  }

  pub fn try_read_owned(self: Arc<Self>) -> Result<OwnedRwLockReadGuard<T>, TryLockError> {
    self.tokios().try_read_owned()
  }

  #[track_caller]
  pub fn blocking_read_owned(self: Arc<Self>) -> OwnedRwLockReadGuard<T> {
    block_on(self.read_owned())
  }

  pub async fn write_owned(self: Arc<Self>) -> OwnedRwLockWriteGuard<T> {
    self.tokios().write_owned().await
  }

  pub fn try_write_owned(self: Arc<Self>) -> Result<OwnedRwLockWriteGuard<T>, TryLockError> {
    self.tokios().try_write_owned()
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
