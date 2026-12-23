//! `Semaphore`. The verified `PermitKernel` counts, and the queue is first come, first served.
#![cfg_attr(verus_keep_ghost, verus::trusted)]

use crate::sync::block_on;
use crate::sync::permit_kernel::PermitKernel;
use crate::sync::queue::{Queue, Wakers};
use lion_executor::coop;
use std::future::Future;
use std::pin::Pin;
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};
use std::task::{ready, Context, Poll};

#[derive(Debug, PartialEq, Eq)]
pub struct AcquireError(());

impl std::fmt::Display for AcquireError {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    write!(f, "semaphore closed")
  }
}

impl std::error::Error for AcquireError {}

#[derive(Debug, PartialEq, Eq)]
pub enum TryAcquireError {
  Closed,
  NoPermits,
}

impl std::fmt::Display for TryAcquireError {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    match self {
      TryAcquireError::Closed => write!(f, "semaphore closed"),
      TryAcquireError::NoPermits => write!(f, "no permits available"),
    }
  }
}

impl std::error::Error for TryAcquireError {}

struct State {
  permits: PermitKernel,
  queue: Queue,
  is_closed: bool,
}

pub struct Semaphore {
  state: Mutex<State>,
}

impl std::fmt::Debug for Semaphore {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    f.debug_struct("Semaphore").field("permits", &self.available_permits()).finish()
  }
}

impl Semaphore {
  /// As Tokio's.
  pub const MAX_PERMITS: usize = usize::MAX >> 3;

  pub const fn new(n_permits: usize) -> Self {
    assert!(n_permits <= Self::MAX_PERMITS, "too many permits");
    let permits = PermitKernel::new(n_permits as u64);
    Semaphore { state: Mutex::new(State { permits, queue: Queue::new(), is_closed: false }) }
  }

  pub const fn const_new(n_permits: usize) -> Self {
    Self::new(n_permits)
  }

  fn lock(&self) -> MutexGuard<'_, State> {
    self.state.lock().unwrap_or_else(PoisonError::into_inner)
  }

  pub fn available_permits(&self) -> usize {
    self.lock().permits.free as usize
  }

  /// `put` makes permits free. They go to those who wait.
  fn free(&self, put: impl FnOnce(&mut PermitKernel)) {
    let mut state = self.lock();
    let State { permits, queue, .. } = &mut *state;
    put(permits);
    let wakers = queue.serve_all(|n| permits.take(n));
    drop(state);
    wakers.map(Wakers::wake);
  }

  pub fn add_permits(&self, n: usize) {
    self.free(|permits| {
      assert!(n <= Self::MAX_PERMITS - permits.free as usize, "too many permits");
      permits.add(n as u64);
    });
  }

  /// Takes away up to `n` free permits. Says how many.
  pub fn forget_permits(&self, n: usize) -> usize {
    self.lock().permits.forget_free(n as u64) as usize
  }

  pub fn close(&self) {
    let mut state = self.lock();
    state.is_closed = true;
    let wakers = state.queue.send_away();
    drop(state);
    wakers.wake();
  }

  pub fn is_closed(&self) -> bool {
    self.lock().is_closed
  }

  pub fn acquire(&self) -> Acquire<&Self> {
    Acquire::new(self, 1)
  }

  pub fn acquire_many(&self, n: u32) -> Acquire<&Self> {
    Acquire::new(self, n)
  }

  pub fn acquire_owned(self: Arc<Self>) -> Acquire<Arc<Self>> {
    Acquire::new(self, 1)
  }

  pub fn acquire_many_owned(self: Arc<Self>, n: u32) -> Acquire<Arc<Self>> {
    Acquire::new(self, n)
  }

  pub fn try_acquire(&self) -> Result<SemaphorePermit<'_>, TryAcquireError> {
    Permit::try_new(self, 1)
  }

  pub fn try_acquire_many(&self, n: u32) -> Result<SemaphorePermit<'_>, TryAcquireError> {
    Permit::try_new(self, n)
  }

  pub fn try_acquire_owned(self: Arc<Self>) -> Result<OwnedSemaphorePermit, TryAcquireError> {
    Permit::try_new(self, 1)
  }

  pub fn try_acquire_many_owned(self: Arc<Self>, n: u32) -> Result<OwnedSemaphorePermit, TryAcquireError> {
    Permit::try_new(self, n)
  }

  pub fn blocking_acquire(&self) -> Result<SemaphorePermit<'_>, AcquireError> {
    block_on(self.acquire())
  }

  pub fn blocking_acquire_many(&self, n: u32) -> Result<SemaphorePermit<'_>, AcquireError> {
    block_on(self.acquire_many(n))
  }

  pub fn blocking_acquire_owned(self: Arc<Self>) -> Result<OwnedSemaphorePermit, AcquireError> {
    block_on(self.acquire_owned())
  }

  pub fn blocking_acquire_many_owned(self: Arc<Self>, n: u32) -> Result<OwnedSemaphorePermit, AcquireError> {
    block_on(self.acquire_many_owned(n))
  }
}

impl State {
  /// Not before those who wait.
  fn try_take(&mut self, n: u32) -> Result<(), TryAcquireError> {
    if self.is_closed {
      Err(TryAcquireError::Closed)
    } else if (n == 0 || self.queue.is_empty()) && self.permits.take(n.into()) {
      Ok(())
    } else {
      Err(TryAcquireError::NoPermits)
    }
  }
}

/// What a permit can keep: a semaphore or a mutex, borrowed or shared.
#[doc(hidden)]
pub trait HasSemaphore {
  fn semaphore(&self) -> &Semaphore;
}

impl HasSemaphore for &Semaphore {
  fn semaphore(&self) -> &Semaphore {
    self
  }
}

impl HasSemaphore for Arc<Semaphore> {
  fn semaphore(&self) -> &Semaphore {
    self
  }
}

/// Dropping it leaves the queue.
#[must_use = "futures do nothing unless polled"]
pub struct Acquire<S: HasSemaphore> {
  /// `None` once it is done.
  owner: Option<S>,
  n: u32,
  /// Its ID, while it is in the queue.
  waits: Option<u64>,
}

impl<S: HasSemaphore> Acquire<S> {
  pub(crate) fn new(owner: S, n: u32) -> Self {
    Acquire { owner: Some(owner), n, waits: None }
  }
}

impl<S: HasSemaphore> Unpin for Acquire<S> {}

impl<S: HasSemaphore> Future for Acquire<S> {
  type Output = Result<Permit<S>, AcquireError>;

  fn poll(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Self::Output> {
    let this = self.get_mut();
    coop::limited(cx, coop::CHEAP, |cx| {
      let mut state = this.owner.as_ref().expect("polled after it was done").semaphore().lock();
      let has_permits = match this.waits {
        Some(id) => ready!(state.queue.poll(id, cx.waker())),
        None => match state.try_take(this.n) {
          Ok(()) => true,
          Err(TryAcquireError::Closed) => false,
          Err(TryAcquireError::NoPermits) => {
            this.waits = Some(state.queue.park(this.n.into(), cx.waker()));
            return Poll::Pending;
          }
        },
      };
      drop(state);
      this.waits = None;
      match this.owner.take() {
        Some(owner) if has_permits => Poll::Ready(Ok(Permit { owner, n: this.n })),
        _ => Poll::Ready(Err(AcquireError(()))),
      }
    })
  }
}

impl<S: HasSemaphore> Drop for Acquire<S> {
  fn drop(&mut self) {
    if let (Some(owner), Some(id)) = (&self.owner, self.waits) {
      let semaphore = owner.semaphore();
      let n_unseen = semaphore.lock().queue.leave(id);
      // Also if it got nothing: it may have been in the way of smaller ones.
      semaphore.free(|permits| permits.give_back(n_unseen));
    }
  }
}

/// Gives its permits back when dropped.
#[must_use]
pub struct Permit<S: HasSemaphore> {
  owner: S,
  n: u32,
}

pub type SemaphorePermit<'a> = Permit<&'a Semaphore>;
pub type OwnedSemaphorePermit = Permit<Arc<Semaphore>>;

impl<S: HasSemaphore> Permit<S> {
  pub(crate) fn try_new(owner: S, n: u32) -> Result<Self, TryAcquireError> {
    owner.semaphore().lock().try_take(n)?;
    Ok(Permit { owner, n })
  }

  /// For another owner of the same semaphore.
  pub(crate) fn map_owner<R: HasSemaphore>(self, f: impl FnOnce(S) -> R) -> Permit<R>
  where
    S: Copy,
  {
    let this = std::mem::ManuallyDrop::new(self);
    Permit { owner: f(this.owner), n: this.n }
  }

  pub fn num_permits(&self) -> usize {
    self.n as usize
  }

  /// The semaphore has fewer permits from now on.
  pub fn forget(mut self) {
    self.owner.semaphore().lock().permits.forget_held(self.n.into());
    self.n = 0;
  }

  pub fn merge(&mut self, mut other: Self) {
    assert!(
      std::ptr::eq(self.owner.semaphore(), other.owner.semaphore()),
      "merging permits from different semaphore instances"
    );
    self.n += std::mem::take(&mut other.n);
  }

  /// `None` if it has fewer than `n`.
  pub fn split(&mut self, n: usize) -> Option<Self>
  where
    S: Clone,
  {
    let n = u32::try_from(n).ok().filter(|n| *n <= self.n)?;
    self.n -= n;
    Some(Permit { owner: self.owner.clone(), n })
  }

  pub fn semaphore(&self) -> &S {
    &self.owner
  }
}

impl<S: HasSemaphore> std::fmt::Debug for Permit<S> {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    f.debug_struct("SemaphorePermit").field("permits", &self.n).finish_non_exhaustive()
  }
}

impl<S: HasSemaphore> Drop for Permit<S> {
  fn drop(&mut self) {
    if self.n > 0 {
      self.owner.semaphore().free(|permits| permits.give_back(self.n.into()));
    }
  }
}
