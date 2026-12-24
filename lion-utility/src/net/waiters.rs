//! Who waits for one direction of a socket. The socket's resource has two places for a waker, and an event calls both:
//! - the first is the reactor's, which logs it. It gets the own waker of one task on the reactor's thread, the holder.
//!   No other waker: the reactor clones it under the resource's lock, and wakes it in a park or while a runtime ends. So
//!   it must run no foreign code and not panic.
//! - the second gets the waker of the list here, which has everybody else: further tasks there, and all from other threads.
//!
//! So neither overwrites the other. No wake is lost as long as:
//! 1. the holder is noted and removed under the lock of the list, and nothing foreign (a user's waker that is cloned, woken
//!    or dropped) runs between noting it and storing its waker
//! 2. a holder that waits elsewhere, or whose waker the reactor does not take, joins the list, and stops being the holder
//!    under the same lock. All `poll_*` methods share a key, so there only the holder's task ends the hold, with its own waker, or
//!    another task that has to wait takes it over. If its task
//!    joins with another one, both places call it
//! 3. a new holder leaves the list, and its older waker is dropped after that of now is stored
//! 4. each poll that ends `Pending` stores its waker again, even the same one: the theorem needs a new entry each time.
//!    A poll that the budget of the task refuses (`coop`) does not come here: it wakes its waker itself
#![cfg_attr(verus_keep_ghost, verus::trusted)]

use lion_executor::{contain, tls::is_own_waker};
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};
use std::task::{Wake, Waker};

/// The key of whoever calls a `poll_*` method of a socket. The last one is woken; an earlier one need not be.
pub(crate) const POLLER: usize = 0;

/// No key: neither `POLLER` nor the address of a `Waiter`, which is aligned.
const NOBODY: usize = 1;

type List = Vec<(usize, Waker)>;

pub(crate) struct Waiters {
  /// The key of who has the first place. Changed only under the lock.
  holder: AtomicUsize,
  /// The data of its waker, which stays in the reactor as long, so no other task has the same.
  task: AtomicUsize,
  /// The others, each with its key.
  list: Mutex<List>,
}

impl Default for Waiters {
  fn default() -> Self {
    Waiters { holder: AtomicUsize::new(NOBODY), task: AtomicUsize::new(0), list: Mutex::default() }
  }
}

/// Drop what this returns after the lock is released: it can run any code.
fn remove(list: &mut List, key: usize) -> Option<Waker> {
  list.iter().position(|(k, _)| *k == key).map(|i| list.swap_remove(i).1)
}

impl Waiters {
  fn lock(&self) -> MutexGuard<'_, List> {
    self.list.lock().unwrap_or_else(PoisonError::into_inner)
  }

  /// Makes `key` the holder if there is no other. `waker` is its task's own. Then the caller stores it in the reactor at once, and only
  /// then drops the older one that this returns.
  ///
  /// TODO: a task that waits twice for one direction, as with two reads in one `join!`, holds the place for one wait
  /// only. The log does not show the other, so the theorem does not cover it. Better: store a waker that wakes the same
  /// task as the holder's in the first place too, and also keep it in the list, for when the holder leaves.
  ///
  /// Also not in the log: a wait that is no `poll_*` method, on a socket where a `poll_*` method waited in a task that
  /// was cancelled or never came back. Nothing tells that this wait is over, so it holds the place until a task here
  /// has to wait with such a method again and is done, or the socket is gone.
  pub(crate) fn hold(&self, key: usize, waker: &Waker) -> Result<Option<Waker>, ()> {
    let mut list = self.lock();
    if ![NOBODY, key].contains(&self.holder.load(Relaxed)) {
      return Err(());
    }
    self.holder.store(key, Relaxed);
    self.task.store(waker.data() as usize, Relaxed);
    Ok(remove(&mut list, key))
  }

  /// Adds this waiter to the list and returns the waker for the second place. Whoever stores it must then look at
  /// the readiness once more.
  pub(crate) fn join(self: &Arc<Self>, key: usize, waker: Waker) -> lion_reactor::Waker {
    let mut list = self.lock();
    self.stop_holding(key, Some(&waker), &list);
    let older = remove(&mut list, key);
    list.push((key, waker));
    drop(list);
    drop(older);
    lion_reactor::Waker::from_std(self.clone().into())
  }

  /// `waker` may be missing if `key` is the caller's alone.
  fn stop_holding(&self, key: usize, waker: Option<&Waker>, _list: &List) {
    let is_own = || key != POLLER || waker.is_some_and(|waker| waker.data() as usize == self.task.load(Relaxed));
    if self.holder.load(Relaxed) == key && is_own() {
      self.holder.store(NOBODY, Relaxed);
    }
  }

  /// The wait of `key` is over, so another may hold the place. Its waker stays there until then.
  pub(crate) fn done(&self, key: usize, waker: &Waker) {
    // Without the lock where nobody waited. If the caller holds the place, it noted that itself, so it sees it.
    // Another thread may poll with a clone of the holder's waker: that does not end the wait of the task.
    if self.holder.load(Relaxed) == key && (key != POLLER || is_own_waker(waker)) {
      self.stop_holding(key, Some(waker), &self.lock());
    }
  }

  /// Who finds nothing waits again. A waker that panics does not keep the others from theirs, nor
  /// end the thread that calls this.
  fn wake_all(&self) {
    let waiters = std::mem::take(&mut *self.lock());
    for (_, waker) in waiters {
      contain(|| waker.wake());
    }
  }

  #[cfg(test)]
  pub(crate) fn is_holder(&self, key: usize) -> bool {
    self.holder.load(Relaxed) == key
  }

  #[cfg(test)]
  pub(crate) fn is_free(&self) -> bool {
    self.is_holder(NOBODY)
  }

  #[cfg(test)]
  pub(crate) fn n_listed(&self) -> usize {
    self.lock().len()
  }
}

/// One future that waits. Leaves the list or the place when dropped; the reactor keeps its waker until the next.
pub(crate) struct Waiter<'a>(pub(crate) &'a Waiters);

impl Waiter<'_> {
  /// Its address, so it must stay where it is once this was called.
  pub(crate) fn key(&self) -> usize {
    self as *const Self as usize
  }
}

impl Drop for Waiter<'_> {
  fn drop(&mut self) {
    let mut list = self.0.lock();
    self.0.stop_holding(self.key(), None, &list);
    let waker = remove(&mut list, self.key());
    drop(list);
    drop(waker);
  }
}

impl Wake for Waiters {
  fn wake(self: Arc<Self>) {
    self.wake_all();
  }

  fn wake_by_ref(self: &Arc<Self>) {
    self.wake_all();
  }
}
