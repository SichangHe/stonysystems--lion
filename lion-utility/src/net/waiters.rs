//! Lets many futures wait for one direction of a socket, for which the reactor holds one waker.
#![cfg_attr(verus_keep_ghost, verus::trusted)]

use std::sync::{Arc, Mutex, PoisonError};
use std::task::{Wake, Waker};

/// The wakers, each with the address of its pinned future as its key.
#[derive(Default)]
pub(crate) struct Waiters(Mutex<Vec<(usize, Waker)>>);

impl Waiters {
  /// Adds this waiter and returns the waker to give to the reactor, which must then look at the
  /// readiness once more.
  pub(crate) fn wait(self: &Arc<Self>, key: usize, waker: Waker) -> lion_reactor::Waker {
    self.remove(key);
    self.0.lock().unwrap_or_else(PoisonError::into_inner).push((key, waker));
    lion_reactor::Waker::from_std(self.clone().into())
  }

  pub(crate) fn remove(&self, key: usize) {
    let mut waiters = self.0.lock().unwrap_or_else(PoisonError::into_inner);
    let removed = waiters.iter().position(|(k, _)| *k == key).map(|i| waiters.swap_remove(i));
    drop(waiters);
    drop(removed);
  }
}

impl Wake for Waiters {
  fn wake(self: Arc<Self>) {
    self.wake_by_ref();
  }

  /// Wakes all, also if one panics: who finds nothing waits again.
  fn wake_by_ref(self: &Arc<Self>) {
    let waiters = std::mem::take(&mut *self.0.lock().unwrap_or_else(PoisonError::into_inner));
    lion_reactor::wake_all(waiters.into_iter().map(|(_, waker)| waker));
  }
}
