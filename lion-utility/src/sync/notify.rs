//! `Notify`: a waiter goes on when another task says so. No data goes with it.
#![cfg_attr(verus_keep_ghost, verus::trusted)]

use crate::sync::queue::{Gives, Look, Queue, USED_UP};
use lion_executor::coop;
use std::future::{poll_fn, Future};
use std::ops::Deref;
use std::pin::Pin;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};
use std::task::{Context, Poll, Waker};
use vstd::prelude::*;

verus! {

/// From which end of the queue a waiter was served. If it goes away before it looks, the next one
/// is served from there, too.
#[derive(Clone, Copy)]
enum End {
  First,
  Last,
}

const fn any_end() -> (r: Ghost<spec_fn(u64, End) -> bool>)
  ensures forall |n: u64, end: End| #[trigger] r@(n, end),
{
  Ghost(|n: u64, end: End| true)
}

/// Gives a notification to anyone.
struct Always;

impl Gives<End> for Always {
  type Id = ();

  open spec fn source(self) {
    ()
  }

  open spec fn is_whole(self) -> bool {
    true
  }

  open spec fn gives(self) -> spec_fn(u64, End) -> bool {
    |n: u64, end: End| true
  }

  open spec fn n_left(self) -> Option<int> {
    None
  }

  open spec fn gave(self, after: Self, n: u64, is_given: bool) -> bool {
    is_given
  }

  #[inline(always)]
  fn give(&mut self, _n: u64) -> Option<End> {
    Some(End::First)
  }
}

}

pub struct Notify {
  /// Keeps the permit of a `notify_one` that found nobody.
  queue: Mutex<Queue<End>>,
  /// How many times `notify_waiters` ran: it also reaches a `Notified` that waits only later. Changes only under the
  /// lock of `queue`, so who holds that sees the last one. Read without it, an old number is harmless: then the
  /// `Notified` finds a newer one when it is polled.
  n_broadcasts: AtomicU64,
}

impl Default for Notify {
  fn default() -> Self {
    Self::new()
  }
}

impl std::fmt::Debug for Notify {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    f.debug_struct("Notify").finish_non_exhaustive()
  }
}

impl Notify {
  pub const fn new() -> Self {
    Notify { queue: Mutex::new(Queue::new(any_end())), n_broadcasts: AtomicU64::new(0) }
  }

  pub const fn const_new() -> Self {
    Self::new()
  }

  fn lock(&self) -> MutexGuard<'_, Queue<End>> {
    self.queue.lock().unwrap_or_else(PoisonError::into_inner)
  }

  /// Wakes who `serve` finds, or keeps one permit.
  fn notify(&self, serve: impl FnOnce(&mut Queue<End>) -> Option<Waker>) {
    let mut queue = self.lock();
    if queue.is_empty() {
      return queue.store_permit();
    }
    let waker = serve(&mut queue);
    drop(queue);
    waker.map(Waker::wake);
  }

  /// If nobody waits, the next one to come does not wait.
  pub fn notify_one(&self) {
    self.notify(|queue| queue.serve(&mut Always));
  }

  /// As `notify_one`, but wakes the one that came last.
  pub fn notify_last(&self) {
    self.notify(|queue| queue.serve_last(End::Last));
  }

  /// Wakes all that called `notified` before.
  pub fn notify_waiters(&self) {
    let mut queue = self.lock();
    // Who reads the new number without the lock also sees what the caller did before.
    self.n_broadcasts.fetch_add(1, Ordering::Release);
    let wakers = queue.send_away();
    drop(queue);
    wakers.wake();
  }

  pub fn notified(&self) -> Notified<'_> {
    NotifiedBy::new(self)
  }

  pub fn notified_owned(self: Arc<Self>) -> OwnedNotified {
    NotifiedBy::new(self)
  }

  /// Until `look` finds something. Each change it looks for must call `notify_waiters` after.
  pub(crate) async fn wait_until<R>(&self, mut look: impl FnMut() -> Option<R>) -> R {
    loop {
      // Before the look: a change after that wakes it.
      let notified = self.notified();
      if let Some(found) = poll_fn(|cx| coop::limited(cx, coop::CHEAP, |_| Poll::Ready(look()))).await {
        return found;
      }
      let mut notified = notified;
      poll_fn(|cx| coop::limited(cx, coop::CHEAP, |cx| {
        // Before the lock, which the first poll then takes only once. Nobody leaves a permit here that a panic could lose.
        let own = matches!(notified.step, Step::Made(_)).then(|| cx.waker().clone());
        notified.poll_with(cx.waker(), own)
      })).await;
    }
  }
}

enum Step {
  /// With `n_broadcasts` as it was then.
  Made(u64),
  /// With its ID in the queue.
  Waits(u64),
  Done,
}

/// May be moved between polls: nothing relies on its place.
pub struct NotifiedBy<N: Deref<Target = Notify>> {
  notify: N,
  step: Step,
}

pub type Notified<'a> = NotifiedBy<&'a Notify>;
pub type OwnedNotified = NotifiedBy<Arc<Notify>>;

impl<N: Deref<Target = Notify> + Unpin> NotifiedBy<N> {
  fn new(notify: N) -> Self {
    let n_broadcasts = notify.n_broadcasts.load(Ordering::Acquire);
    NotifiedBy { notify, step: Step::Made(n_broadcasts) }
  }

  /// `own` is a clone of `waker`, if there is one yet. It is dropped after the lock is released.
  fn poll_with(&mut self, waker: &Waker, mut own: Option<Waker>) -> Poll<()> {
    loop {
      let mut queue = self.notify.lock();
      let is_done = match self.step {
        Step::Made(n) => self.notify.n_broadcasts.load(Ordering::Relaxed) != n || queue.take_permit(),
        Step::Waits(id) => match queue.poll(id, waker, &mut own) {
          Look::Ready(_) => true,
          Look::Pending => return Poll::Pending,
          Look::NeedsWaker => false,
        },
        Step::Done => true,
      };
      if is_done {
        self.step = Step::Done;
        return Poll::Ready(());
      }
      if let (Step::Made(_), Some(waker)) = (&self.step, own.take()) {
        match queue.park(1, waker) {
          Ok(id) => self.step = Step::Waits(id),
          Err(waker) => {
            own = Some(waker);
            drop(queue);
            panic!("{USED_UP}");
          }
        }
        return Poll::Pending;
      }
      drop(queue);
      own = Some(waker.clone());
    }
  }

  /// Waits from now on, without a poll. `true` if it is notified already.
  pub fn enable(self: Pin<&mut Self>) -> bool {
    self.get_mut().poll_with(Waker::noop(), None).is_ready()
  }
}

impl<N: Deref<Target = Notify> + Unpin> Future for NotifiedBy<N> {
  type Output = ();

  fn poll(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<()> {
    let this = self.get_mut();
    coop::limited(cx, coop::CHEAP, |cx| this.poll_with(cx.waker(), None))
  }
}

impl<N: Deref<Target = Notify>> Drop for NotifiedBy<N> {
  fn drop(&mut self) {
    if let Step::Waits(id) = self.step {
      let (unseen, _waker) = self.notify.lock().leave(id);
      match unseen {
        Some(End::First) => self.notify.notify_one(),
        Some(End::Last) => self.notify.notify_last(),
        None => {}
      }
    }
  }
}

#[cfg(test)]
mod tests {
  use super::*;
  use std::pin::pin;

  /// As if another thread changed something just after the look.
  #[test]
  fn a_change_right_after_the_look_is_not_missed() {
    let notify = Notify::new();
    let mut has_changed = false;
    let mut waits = pin!(notify.wait_until(|| {
      let seen = has_changed.then_some(());
      has_changed = true;
      notify.notify_waiters();
      seen
    }));
    assert!(waits.as_mut().poll(&mut Context::from_waker(Waker::noop())).is_ready());
  }
}
