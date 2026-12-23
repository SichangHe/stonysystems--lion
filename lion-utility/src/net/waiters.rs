//! Lets many futures wait for one direction of a socket, for which the reactor holds one waker.
#![cfg_attr(verus_keep_ghost, verus::trusted)]

use lion_executor::contain;
use std::sync::{Arc, Mutex, PoisonError};
use std::task::{Wake, Waker};

/// The wakers, each with the key of its waiter.
#[derive(Default)]
pub(crate) struct Waiters(Mutex<Vec<(usize, Waker)>>);

impl Waiters {
  /// Adds this waiter and returns the waker to give to the reactor, which must then look at the
  /// readiness once more.
  pub(crate) fn wait(self: &Arc<Self>, key: usize, waker: Waker) -> lion_reactor::Waker {
    self.add(key, waker);
    lion_reactor::Waker::from_std(self.clone().into())
  }

  pub(crate) fn add(&self, key: usize, waker: Waker) {
    self.remove(key);
    self.0.lock().unwrap_or_else(PoisonError::into_inner).push((key, waker));
  }

  /// Who finds nothing waits again. A waker that panics does not keep the others from theirs, nor
  /// end the thread that calls this.
  pub(crate) fn wake_all(&self) {
    let waiters = std::mem::take(&mut *self.0.lock().unwrap_or_else(PoisonError::into_inner));
    for (_, waker) in waiters {
      contain(|| waker.wake());
    }
  }

  pub(crate) fn remove(&self, key: usize) {
    let mut waiters = self.0.lock().unwrap_or_else(PoisonError::into_inner);
    let removed = waiters.iter().position(|(k, _)| *k == key).map(|i| waiters.swap_remove(i));
    drop(waiters);
    drop(removed);
  }
}

/// One future that waits. Forgets its waker when dropped.
pub(crate) struct Waiter<'a>(pub(crate) &'a Waiters);

impl Waiter<'_> {
  /// Its address, so it must stay where it is once this was called.
  pub(crate) fn key(&self) -> usize {
    self as *const Self as usize
  }
}

impl Drop for Waiter<'_> {
  fn drop(&mut self) {
    self.0.remove(self.key());
  }
}

impl Wake for Waiters {
  fn wake(self: Arc<Self>) {
    self.wake_by_ref();
  }

  fn wake_by_ref(self: &Arc<Self>) {
    self.wake_all();
  }
}
