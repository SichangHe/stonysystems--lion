//! Who waits, for all of `sync`. The verified `WaiterKernel` decides whose turn it is; this
//! keeps the wakers.
#![cfg_attr(verus_keep_ghost, verus::trusted)]

use crate::sync::waiter::kernel::{SignalAction, WaitAction, WaiterKernel};
use std::collections::VecDeque;
use std::task::{Poll, Waker};

struct Waiter {
  id: u64,
  /// How many permits it waits for.
  n: u64,
  /// `None` once it has them.
  waker: Option<Waker>,
}

/// First come, first served.
pub(crate) struct Queue {
  /// The waiters that have nothing yet.
  kernel: WaiterKernel,
  /// By `id`. Also the ones that have not seen yet that they were served.
  waiters: VecDeque<Waiter>,
  next_id: u64,
}

impl Queue {
  pub(crate) const fn new() -> Self {
    Queue { kernel: WaiterKernel::new(), waiters: VecDeque::new(), next_id: 0 }
  }

  #[inline]
  pub(crate) fn is_empty(&self) -> bool {
    self.kernel.queue.is_empty()
  }

  fn position(&self, id: u64) -> Option<usize> {
    self.waiters.binary_search_by_key(&id, |waiter| waiter.id).ok()
  }

  /// Gives the waiter's ID. There must be no stored permit.
  pub(crate) fn park(&mut self, n: u64, waker: &Waker) -> u64 {
    let id = self.next_id;
    self.next_id += 1;
    let action = self.kernel.wait_step(id);
    debug_assert!(matches!(action, WaitAction::Park(_)));
    self.waiters.push_back(Waiter { id, n, waker: Some(waker.clone()) });
    id
  }

  /// `false` if it was sent away. Once ready, the waiter is gone.
  pub(crate) fn poll(&mut self, id: u64, waker: &Waker) -> Poll<bool> {
    let Some(position) = self.position(id) else {
      return Poll::Ready(false);
    };
    if let Some(stored) = &mut self.waiters[position].waker {
      stored.clone_from(waker);
      return Poll::Pending;
    }
    self.waiters.remove(position);
    Poll::Ready(true)
  }

  /// For a waiter that no longer waits. Gives the permits that it got but did not see.
  pub(crate) fn leave(&mut self, id: u64) -> u64 {
    match self.position(id).and_then(|position| self.waiters.remove(position)) {
      Some(Waiter { n, waker: None, .. }) => n,
      Some(_) => {
        self.kernel.remove_step(id);
        0
      }
      None => 0,
    }
  }

  fn served(&mut self, id: u64) -> Option<Waker> {
    let position = self.position(id)?;
    self.waiters[position].waker.take()
  }

  /// Serves the first one if `take` gives what it waits for.
  pub(crate) fn serve(&mut self, take: impl FnOnce(u64) -> bool) -> Option<Waker> {
    let position = self.position(*self.kernel.queue.first()?)?;
    if !take(self.waiters[position].n) {
      return None;
    }
    match self.kernel.signal_step(0) {
      SignalAction::Woke(id) => self.served(id),
      SignalAction::Stored => None,
    }
  }

  /// Serves waiters until `take` refuses one.
  #[inline]
  pub(crate) fn serve_all(&mut self, mut take: impl FnMut(u64) -> bool) -> Option<Wakers> {
    if self.is_empty() {
      return None;
    }
    let first = self.serve(&mut take)?;
    Some(Wakers { first: Some(first), rest: std::iter::from_fn(|| self.serve(&mut take)).collect() })
  }

  /// Serves the one that came last.
  pub(crate) fn serve_last(&mut self) -> Option<Waker> {
    let id = *self.kernel.queue.last()?;
    self.kernel.remove_step(id);
    self.served(id)
  }

  /// All that wait now get nothing.
  pub(crate) fn send_away(&mut self) -> Wakers {
    let mut rest = Vec::new();
    while !self.is_empty() {
      if let SignalAction::Woke(id) = self.kernel.signal_step(0) {
        let waiter = self.position(id).and_then(|position| self.waiters.remove(position));
        rest.extend(waiter.and_then(|waiter| waiter.waker));
      }
    }
    Wakers { first: None, rest }
  }

  /// For the next that comes, if nobody waits. At most one is kept.
  pub(crate) fn store_permit(&mut self) {
    if self.is_empty() && self.kernel.permit == 0 {
      let _ = self.kernel.signal_step(0);
    }
  }

  pub(crate) fn take_permit(&mut self) -> bool {
    self.kernel.try_acquire_step()
  }
}

/// To be woken after the lock is released, as a waker may run any code.
#[must_use]
pub(crate) struct Wakers {
  first: Option<Waker>,
  rest: Vec<Waker>,
}

impl Wakers {
  pub(crate) fn wake(self) {
    self.first.into_iter().chain(self.rest).for_each(Waker::wake);
  }
}

/// For the only receiver or sender of a channel.
pub(crate) struct Single {
  kernel: WaiterKernel,
  /// Set while it waits.
  waker: Option<Waker>,
}

impl Single {
  pub(crate) const fn new() -> Self {
    Single { kernel: WaiterKernel::new(), waker: None }
  }

  #[inline]
  pub(crate) fn park(&mut self, waker: &Waker) {
    match &mut self.waker {
      Some(stored) => stored.clone_from(waker),
      None => {
        let action = self.kernel.wait_step(0);
        debug_assert!(matches!(action, WaitAction::Park(_)));
        self.waker = Some(waker.clone());
      }
    }
  }

  /// To be woken after the lock is released.
  #[inline]
  #[must_use]
  pub(crate) fn unpark(&mut self) -> Option<Waker> {
    let waker = self.waker.take()?;
    let _ = self.kernel.signal_step(0);
    Some(waker)
  }
}
