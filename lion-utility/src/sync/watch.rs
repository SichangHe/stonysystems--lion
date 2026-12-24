//! A channel that keeps only the last value. The verified `WatchKernel` counts the versions.
//!
//! TODO: slow: with 1 receiver, a message costs 146 ns instead of 112 in the version before, which had one lock for all. This
//! one takes four locks to send and six to wait, wake up and read. To try: keep the version and the number of senders in
//! atomic numbers too, so that `look` needs no lock and `borrow` only that of the value.
//!
//! TODO: slow: the budget of a turn (`coop`) makes a message cost 149 ns instead of 141 with 1 receiver, 95 instead of 89
//! with 64. `Notify::wait_until` looks at it up to four times for each message, but to look only once for all steps, or not while it
//! waits, did not help. Neither the cause nor a better way is known.
#![cfg_attr(verus_keep_ghost, verus::trusted)]

use crate::sync::notify::Notify;
use crate::sync::watch_kernel::WatchKernel;
use lion_executor::coop;
use std::future::poll_fn;
use std::sync::{Arc, Mutex, MutexGuard, PoisonError, RwLock, RwLockReadGuard};
use std::task::Poll;

pub mod error {
  #[derive(Clone, Debug)]
  pub struct RecvError(pub(super) ());

  impl std::fmt::Display for RecvError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
      write!(f, "channel closed")
    }
  }

  impl std::error::Error for RecvError {}

  #[derive(Clone, Copy, PartialEq, Eq)]
  pub struct SendError<T>(pub T);

  impl<T> std::fmt::Debug for SendError<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
      f.debug_struct("SendError").finish_non_exhaustive()
    }
  }

  impl<T> std::fmt::Display for SendError<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
      write!(f, "channel closed")
    }
  }

  impl<T> std::error::Error for SendError<T> {}
}

pub use error::{RecvError, SendError};

struct State {
  kernel: WatchKernel,
  n_senders: usize,
  n_receivers: usize,
}

struct Channel<T> {
  /// Locked before `state` if both are.
  value: RwLock<T>,
  state: Mutex<State>,
  /// Of a new value, or that the last sender has gone.
  changed: Notify,
  /// That the last receiver has gone.
  receivers_gone: Notify,
}

impl<T> Channel<T> {
  fn state(&self) -> MutexGuard<'_, State> {
    self.state.lock().unwrap_or_else(PoisonError::into_inner)
  }

  fn read(&self) -> RwLockReadGuard<'_, T> {
    self.value.read().unwrap_or_else(PoisonError::into_inner)
  }

  fn receiver(self: &Arc<Self>, version: u64) -> Receiver<T> {
    self.state().n_receivers += 1;
    Receiver { channel: self.clone(), version }
  }

  /// `None` if nothing changed. Marks the value as seen.
  fn look(&self, version: &mut u64) -> Option<Result<(), RecvError>> {
    let state = self.state();
    if state.kernel.changed_step(*version) {
      *version = state.kernel.current();
      return Some(Ok(()));
    }
    (state.n_senders == 0).then_some(Err(RecvError(())))
  }
}

pub struct Sender<T> {
  channel: Arc<Channel<T>>,
}

pub struct Receiver<T> {
  channel: Arc<Channel<T>>,
  /// The last one seen.
  version: u64,
}

pub fn channel<T>(init: T) -> (Sender<T>, Receiver<T>) {
  let sender = Sender::new(init);
  let receiver = sender.subscribe();
  (sender, receiver)
}

/// The value cannot change while this lives, so keep it only shortly.
#[derive(Debug)]
pub struct Ref<'a, T> {
  value: RwLockReadGuard<'a, T>,
  has_changed: bool,
}

impl<T> Ref<'_, T> {
  /// Whether the receiver had not seen it before.
  pub fn has_changed(&self) -> bool {
    self.has_changed
  }
}

impl<T> std::ops::Deref for Ref<'_, T> {
  type Target = T;

  fn deref(&self) -> &T {
    &self.value
  }
}

impl<T> Sender<T> {
  pub fn new(init: T) -> Self {
    let state = State { kernel: WatchKernel::new(), n_senders: 1, n_receivers: 0 };
    let (changed, receivers_gone) = (Notify::new(), Notify::new());
    let channel = Channel { value: RwLock::new(init), state: Mutex::new(state), changed, receivers_gone };
    Sender { channel: Arc::new(channel) }
  }

  /// Gives the value back if there is no receiver.
  pub fn send(&self, value: T) -> Result<(), SendError<T>> {
    // Before the value is locked: without receivers, this must also work while somebody holds a `Ref`.
    if self.receiver_count() == 0 {
      return Err(SendError(value));
    }
    self.send_replace(value);
    Ok(())
  }

  /// Gives the old value.
  pub fn send_replace(&self, mut value: T) -> T {
    self.send_modify(|old| std::mem::swap(old, &mut value));
    value
  }

  pub fn send_modify(&self, modify: impl FnOnce(&mut T)) {
    self.send_if_modified(|value| {
      modify(value);
      true
    });
  }

  /// Receivers hear of it only if `modify` says so.
  pub fn send_if_modified(&self, modify: impl FnOnce(&mut T) -> bool) -> bool {
    let mut value = self.channel.value.write().unwrap_or_else(PoisonError::into_inner);
    let is_modified = modify(&mut value);
    if is_modified {
      self.channel.state().kernel.send_step();
    }
    drop(value);
    if is_modified {
      self.channel.changed.notify_waiters();
    }
    is_modified
  }

  pub fn borrow(&self) -> Ref<'_, T> {
    Ref { value: self.channel.read(), has_changed: false }
  }

  /// The current value counts as seen.
  pub fn subscribe(&self) -> Receiver<T> {
    let version = self.channel.state().kernel.current();
    self.channel.receiver(version)
  }

  pub fn is_closed(&self) -> bool {
    self.receiver_count() == 0
  }

  /// Until there is no receiver.
  pub async fn closed(&self) {
    self.channel.receivers_gone.wait_until(|| self.is_closed().then_some(())).await
  }

  pub fn receiver_count(&self) -> usize {
    self.channel.state().n_receivers
  }

  pub fn sender_count(&self) -> usize {
    self.channel.state().n_senders
  }

  pub fn same_channel(&self, other: &Self) -> bool {
    Arc::ptr_eq(&self.channel, &other.channel)
  }
}

impl<T: Default> Default for Sender<T> {
  fn default() -> Self {
    Self::new(T::default())
  }
}

impl<T> Clone for Sender<T> {
  fn clone(&self) -> Self {
    self.channel.state().n_senders += 1;
    Sender { channel: self.channel.clone() }
  }
}

impl<T> Drop for Sender<T> {
  fn drop(&mut self) {
    let mut state = self.channel.state();
    state.n_senders -= 1;
    let is_last = state.n_senders == 0;
    drop(state);
    if is_last {
      self.channel.changed.notify_waiters();
    }
  }
}

impl<T> Receiver<T> {
  /// Until a value comes that was not seen. Cancel safe.
  pub async fn changed(&mut self) -> Result<(), RecvError> {
    let Receiver { channel, version } = self;
    channel.changed.wait_until(|| channel.look(version)).await
  }

  pub fn borrow(&self) -> Ref<'_, T> {
    let value = self.channel.read();
    let has_changed = self.channel.state().kernel.changed_step(self.version);
    Ref { value, has_changed }
  }

  pub fn borrow_and_update(&mut self) -> Ref<'_, T> {
    let Receiver { channel, version } = self;
    let value = channel.read();
    let has_changed = matches!(channel.look(version), Some(Ok(())));
    Ref { value, has_changed }
  }

  /// Fails if there is no sender.
  pub fn has_changed(&self) -> Result<bool, RecvError> {
    let state = self.channel.state();
    if state.n_senders == 0 {
      return Err(RecvError(()));
    }
    Ok(state.kernel.changed_step(self.version))
  }

  /// Until `is_wanted` accepts the current value.
  pub async fn wait_for(&mut self, mut is_wanted: impl FnMut(&T) -> bool) -> Result<Ref<'_, T>, RecvError> {
    // The value may be wanted at once, each time this is called.
    poll_fn(|cx| coop::limited(cx, coop::CHEAP, |_| Poll::Ready(()))).await;
    let Receiver { channel, version } = self;
    let mut result = Ok(());
    loop {
      // In a block of its own, as the guard must not live while this waits.
      {
        let value = channel.read();
        let has_changed = matches!(channel.look(version), Some(Ok(())));
        if (result.is_ok() || has_changed) && is_wanted(&value) {
          return Ok(Ref { value, has_changed });
        }
      }
      result?;
      result = channel.changed.wait_until(|| channel.look(version)).await;
    }
  }

  pub fn mark_changed(&mut self) {
    self.version = self.version.wrapping_sub(1);
  }

  pub fn mark_unchanged(&mut self) {
    self.version = self.channel.state().kernel.current();
  }

  /// Whether there is no sender.
  pub fn is_closed(&self) -> bool {
    self.channel.state().n_senders == 0
  }

  pub fn same_channel(&self, other: &Self) -> bool {
    Arc::ptr_eq(&self.channel, &other.channel)
  }
}

impl<T> Clone for Receiver<T> {
  fn clone(&self) -> Self {
    self.channel.receiver(self.version)
  }
}

impl<T> Drop for Receiver<T> {
  fn drop(&mut self) {
    let mut state = self.channel.state();
    state.n_receivers -= 1;
    let is_last = state.n_receivers == 0;
    drop(state);
    if is_last {
      self.channel.receivers_gone.notify_waiters();
    }
  }
}

impl<T> std::fmt::Debug for Sender<T> {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    f.debug_struct("watch::Sender").finish_non_exhaustive()
  }
}

impl<T> std::fmt::Debug for Receiver<T> {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    f.debug_struct("watch::Receiver").finish_non_exhaustive()
  }
}
