#![cfg_attr(verus_keep_ghost, verus::trusted)]

use super::block_on;
use std::sync::Arc;
use tokio::sync;

pub use sync::{AcquireError, TryAcquireError};

#[repr(transparent)]
#[derive(Debug)]
pub struct Semaphore(sync::Semaphore);

#[must_use]
#[derive(Debug)]
pub struct SemaphorePermit<'a> {
  permit: sync::SemaphorePermit<'a>,
  semaphore: &'a Semaphore,
}

#[must_use]
#[derive(Debug)]
pub struct OwnedSemaphorePermit {
  permit: sync::OwnedSemaphorePermit,
  semaphore: Arc<Semaphore>,
}

impl Semaphore {
  pub const MAX_PERMITS: usize = sync::Semaphore::MAX_PERMITS;

  pub const fn new(n_permits: usize) -> Self {
    Semaphore(sync::Semaphore::const_new(n_permits))
  }

  pub const fn const_new(n_permits: usize) -> Self {
    Self::new(n_permits)
  }

  pass! {
    fn available_permits(&self) -> usize;
    fn add_permits(&self, n: usize);
    fn forget_permits(&self, n: usize) -> usize;
    fn close(&self);
    fn is_closed(&self) -> bool;
  }

  arc_of_tokios!(sync::Semaphore);

  pub async fn acquire(&self) -> Result<SemaphorePermit<'_>, AcquireError> {
    self.acquire_many(1).await
  }

  pub async fn acquire_many(&self, n: u32) -> Result<SemaphorePermit<'_>, AcquireError> {
    Ok(SemaphorePermit { permit: self.0.acquire_many(n).await?, semaphore: self })
  }

  pub fn try_acquire(&self) -> Result<SemaphorePermit<'_>, TryAcquireError> {
    self.try_acquire_many(1)
  }

  pub fn try_acquire_many(&self, n: u32) -> Result<SemaphorePermit<'_>, TryAcquireError> {
    Ok(SemaphorePermit { permit: self.0.try_acquire_many(n)?, semaphore: self })
  }

  #[track_caller]
  pub fn blocking_acquire(&self) -> Result<SemaphorePermit<'_>, AcquireError> {
    block_on(self.acquire())
  }

  #[track_caller]
  pub fn blocking_acquire_many(&self, n: u32) -> Result<SemaphorePermit<'_>, AcquireError> {
    block_on(self.acquire_many(n))
  }

  pub async fn acquire_owned(self: Arc<Self>) -> Result<OwnedSemaphorePermit, AcquireError> {
    self.acquire_many_owned(1).await
  }

  pub async fn acquire_many_owned(self: Arc<Self>, n: u32) -> Result<OwnedSemaphorePermit, AcquireError> {
    Ok(OwnedSemaphorePermit { permit: self.clone().tokios().acquire_many_owned(n).await?, semaphore: self })
  }

  pub fn try_acquire_owned(self: Arc<Self>) -> Result<OwnedSemaphorePermit, TryAcquireError> {
    self.try_acquire_many_owned(1)
  }

  pub fn try_acquire_many_owned(self: Arc<Self>, n: u32) -> Result<OwnedSemaphorePermit, TryAcquireError> {
    Ok(OwnedSemaphorePermit { permit: self.clone().tokios().try_acquire_many_owned(n)?, semaphore: self })
  }

  #[track_caller]
  pub fn blocking_acquire_owned(self: Arc<Self>) -> Result<OwnedSemaphorePermit, AcquireError> {
    block_on(self.acquire_owned())
  }

  #[track_caller]
  pub fn blocking_acquire_many_owned(self: Arc<Self>, n: u32) -> Result<OwnedSemaphorePermit, AcquireError> {
    block_on(self.acquire_many_owned(n))
  }
}

macro_rules! permit {
  ($Permit:ident $(<$a:lifetime>)?, $Semaphore:ty) => {
    impl$(<$a>)? $Permit$(<$a>)? {
      pub fn forget(self) {
        self.permit.forget();
      }

      #[track_caller]
      pub fn merge(&mut self, other: Self) {
        self.permit.merge(other.permit);
      }

      pub fn split(&mut self, n: usize) -> Option<Self> {
        Some(Self { permit: self.permit.split(n)?, semaphore: self.semaphore.clone() })
      }

      pub fn semaphore(&self) -> &$Semaphore {
        &self.semaphore
      }

      pub fn num_permits(&self) -> usize {
        self.permit.num_permits()
      }
    }
  };
}

permit!(SemaphorePermit<'a>, &'a Semaphore);
permit!(OwnedSemaphorePermit, Arc<Semaphore>);
