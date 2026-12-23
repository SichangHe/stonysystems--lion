//! A channel whose every receiver gets every value, unless it falls behind. The verified
//! `BroadcastKernel` decides what each one gets next.
#![cfg_attr(verus_keep_ghost, verus::trusted)]

use crate::sync::block_on;
use crate::sync::broadcast_kernel::{BRecv, BroadcastKernel};
use crate::sync::notify::Notify;
use std::collections::VecDeque;
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};

pub mod error {
  use std::fmt::{Display, Formatter, Result};

  #[derive(Debug)]
  pub struct SendError<T>(pub T);

  impl<T> Display for SendError<T> {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
      write!(f, "channel closed")
    }
  }

  impl<T: std::fmt::Debug> std::error::Error for SendError<T> {}

  #[derive(Clone, Debug, PartialEq, Eq)]
  pub enum RecvError {
    Closed,
    /// So many values were missed.
    Lagged(u64),
  }

  impl Display for RecvError {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
      match self {
        RecvError::Closed => write!(f, "channel closed"),
        RecvError::Lagged(n) => write!(f, "channel lagged by {n}"),
      }
    }
  }

  impl std::error::Error for RecvError {}

  #[derive(Clone, Debug, PartialEq, Eq)]
  pub enum TryRecvError {
    Empty,
    Closed,
    /// So many values were missed.
    Lagged(u64),
  }

  impl Display for TryRecvError {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
      match self {
        TryRecvError::Empty => write!(f, "channel empty"),
        TryRecvError::Closed => write!(f, "channel closed"),
        TryRecvError::Lagged(n) => write!(f, "channel lagged by {n}"),
      }
    }
  }

  impl std::error::Error for TryRecvError {}
}

pub use error::{RecvError, SendError, TryRecvError};

struct State<T> {
  kernel: BroadcastKernel,
  /// The last ones, up to the capacity.
  values: VecDeque<Arc<Value<T>>>,
  n_senders: usize,
  n_weak: usize,
  n_receivers: usize,
}

/// `T::clone` runs under a lock, as `T` need not be `Sync`. But under one of the value's own: it may
/// use the channel. No `T` is dropped under either lock.
struct Value<T>(Mutex<T>);

struct Channel<T> {
  state: Mutex<State<T>>,
  /// Of a new value, or that the last sender has gone.
  changed: Notify,
  /// That the last receiver has gone.
  receivers_gone: Notify,
}

impl<T> Channel<T> {
  fn lock(&self) -> MutexGuard<'_, State<T>> {
    self.state.lock().unwrap_or_else(PoisonError::into_inner)
  }

  /// One that gets what is sent from now on.
  fn receiver(self: &Arc<Self>) -> Receiver<T> {
    let mut state = self.lock();
    state.n_receivers += 1;
    Receiver { channel: self.clone(), next_seq: state.kernel.next_seq }
  }
}

impl<T: Clone> Channel<T> {
  fn try_recv(&self, next_seq: &mut u64) -> Result<T, TryRecvError> {
    let state = self.lock();
    let value = match state.kernel.recv_step(*next_seq) {
      BRecv::Lagged { skipped, new_cursor } => {
        *next_seq = new_cursor;
        return Err(TryRecvError::Lagged(skipped));
      }
      BRecv::Ready { seq } => {
        *next_seq = seq + 1;
        let n_from_end = (state.kernel.next_seq - seq) as usize;
        state.values[state.values.len() - n_from_end].clone()
      }
      BRecv::Park if state.n_senders == 0 => return Err(TryRecvError::Closed),
      BRecv::Park => return Err(TryRecvError::Empty),
    };
    drop(state);
    let cloned = value.0.lock().unwrap_or_else(PoisonError::into_inner).clone();
    Ok(cloned)
  }
}

pub struct Sender<T> {
  channel: Arc<Channel<T>>,
}

pub struct WeakSender<T> {
  channel: Arc<Channel<T>>,
}

pub struct Receiver<T> {
  channel: Arc<Channel<T>>,
  next_seq: u64,
}

pub fn channel<T: Clone>(capacity: usize) -> (Sender<T>, Receiver<T>) {
  let sender = Sender::new(capacity);
  let receiver = sender.subscribe();
  (sender, receiver)
}

impl<T> Sender<T> {
  pub fn new(capacity: usize) -> Self {
    assert!(capacity > 0, "broadcast channel capacity must be > 0");
    let kernel = BroadcastKernel::new(capacity as u64);
    let state = State { kernel, values: VecDeque::new(), n_senders: 1, n_weak: 0, n_receivers: 0 };
    let (changed, receivers_gone) = (Notify::new(), Notify::new());
    Sender { channel: Arc::new(Channel { state: Mutex::new(state), changed, receivers_gone }) }
  }

  /// Gives the number of receivers, or the value back if there is none.
  pub fn send(&self, value: T) -> Result<usize, SendError<T>> {
    let mut state = self.channel.lock();
    if state.n_receivers == 0 {
      return Err(SendError(value));
    }
    state.kernel.send_step();
    let is_full = state.values.len() as u64 == state.kernel.capacity;
    let oldest = is_full.then(|| state.values.pop_front());
    state.values.push_back(Arc::new(Value(Mutex::new(value))));
    let n_receivers = state.n_receivers;
    drop(state);
    // Not under the lock: its `drop` may run any code.
    drop(oldest);
    self.channel.changed.notify_waiters();
    Ok(n_receivers)
  }

  pub fn subscribe(&self) -> Receiver<T> {
    self.channel.receiver()
  }

  pub fn downgrade(&self) -> WeakSender<T> {
    self.channel.lock().n_weak += 1;
    WeakSender { channel: self.channel.clone() }
  }

  /// Until there is no receiver.
  pub async fn closed(&self) {
    self.channel.receivers_gone.wait_until(|| (self.receiver_count() == 0).then_some(())).await
  }

  pub fn receiver_count(&self) -> usize {
    self.channel.lock().n_receivers
  }

  pub fn strong_count(&self) -> usize {
    self.channel.lock().n_senders
  }

  pub fn weak_count(&self) -> usize {
    self.channel.lock().n_weak
  }

  pub fn same_channel(&self, other: &Self) -> bool {
    Arc::ptr_eq(&self.channel, &other.channel)
  }
}

impl<T> Clone for Sender<T> {
  fn clone(&self) -> Self {
    self.channel.lock().n_senders += 1;
    Sender { channel: self.channel.clone() }
  }
}

impl<T> Drop for Sender<T> {
  fn drop(&mut self) {
    let mut state = self.channel.lock();
    state.n_senders -= 1;
    let is_last = state.n_senders == 0;
    drop(state);
    if is_last {
      self.channel.changed.notify_waiters();
    }
  }
}

impl<T> WeakSender<T> {
  /// `None` if there is no sender any more.
  pub fn upgrade(&self) -> Option<Sender<T>> {
    let mut state = self.channel.lock();
    if state.n_senders == 0 {
      return None;
    }
    state.n_senders += 1;
    Some(Sender { channel: self.channel.clone() })
  }

  pub fn strong_count(&self) -> usize {
    self.channel.lock().n_senders
  }

  pub fn weak_count(&self) -> usize {
    self.channel.lock().n_weak
  }
}

impl<T> Clone for WeakSender<T> {
  fn clone(&self) -> Self {
    self.channel.lock().n_weak += 1;
    WeakSender { channel: self.channel.clone() }
  }
}

impl<T> Drop for WeakSender<T> {
  fn drop(&mut self) {
    self.channel.lock().n_weak -= 1;
  }
}

impl<T> Receiver<T> {
  /// Also counts values that were missed.
  pub fn len(&self) -> usize {
    (self.channel.lock().kernel.next_seq - self.next_seq) as usize
  }

  pub fn is_empty(&self) -> bool {
    self.len() == 0
  }

  /// Whether there is no sender.
  pub fn is_closed(&self) -> bool {
    self.sender_strong_count() == 0
  }

  pub fn sender_strong_count(&self) -> usize {
    self.channel.lock().n_senders
  }

  pub fn sender_weak_count(&self) -> usize {
    self.channel.lock().n_weak
  }

  pub fn same_channel(&self, other: &Self) -> bool {
    Arc::ptr_eq(&self.channel, &other.channel)
  }
}

impl<T: Clone> Receiver<T> {
  /// Cancel safe.
  pub async fn recv(&mut self) -> Result<T, RecvError> {
    let Receiver { channel, next_seq } = self;
    let look = || match channel.try_recv(next_seq) {
      Ok(value) => Some(Ok(value)),
      Err(TryRecvError::Closed) => Some(Err(RecvError::Closed)),
      Err(TryRecvError::Lagged(n)) => Some(Err(RecvError::Lagged(n))),
      Err(TryRecvError::Empty) => None,
    };
    channel.changed.wait_until(look).await
  }

  pub fn try_recv(&mut self) -> Result<T, TryRecvError> {
    self.channel.try_recv(&mut self.next_seq)
  }

  pub fn blocking_recv(&mut self) -> Result<T, RecvError> {
    block_on(self.recv())
  }

  /// A new one, which gets what is sent from now on.
  pub fn resubscribe(&self) -> Receiver<T> {
    self.channel.receiver()
  }
}

impl<T> Drop for Receiver<T> {
  fn drop(&mut self) {
    let mut state = self.channel.lock();
    state.n_receivers -= 1;
    if state.n_receivers > 0 {
      return;
    }
    // Nobody can get them any more: later receivers get only what comes later.
    let values = std::mem::take(&mut state.values);
    drop(state);
    drop(values);
    self.channel.receivers_gone.notify_waiters();
  }
}

impl<T> std::fmt::Debug for Sender<T> {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    f.debug_struct("broadcast::Sender").finish_non_exhaustive()
  }
}

impl<T> std::fmt::Debug for WeakSender<T> {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    f.debug_struct("broadcast::WeakSender").finish_non_exhaustive()
  }
}

impl<T> std::fmt::Debug for Receiver<T> {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    f.debug_struct("broadcast::Receiver").finish_non_exhaustive()
  }
}
