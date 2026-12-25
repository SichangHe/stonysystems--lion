//! A queue with many senders and one receiver. The verified `ChannelKernel` decides when there
//! is a place and when there is a value; senders wait for places first come, first served.
//!
//! TODO: slow: with 1 place and 1 sender, 138 ns for each message instead of 97 on the branch `one_queue_per_worker_for_all_threads`. Neither
//! the cause nor a better way is known.
#![cfg_attr(verus_keep_ghost, verus::trusted)]

use crate::sync::block_on;
use crate::sync::channel_kernel::ChannelKernel;
use crate::sync::notify::Notify;
use crate::sync::queue::{any_unit, both, drop_each, Look, Queue, Single, Wakers, USED_UP};
use crate::time::{timeout, Duration};
use lion_executor::{contain, coop};
use std::collections::VecDeque;
use std::future::{poll_fn, Future};
use std::pin::Pin;
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};
use std::task::{ready, Context, Poll, Waker};

pub mod error {
  use std::error::Error;
  use std::fmt::{Debug, Display, Formatter, Result};

  /// The receiver is gone. With the value that was not sent.
  #[derive(Clone, Copy, PartialEq, Eq)]
  pub struct SendError<T>(pub T);

  impl<T> Debug for SendError<T> {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
      f.debug_struct("SendError").finish_non_exhaustive()
    }
  }

  impl<T> Display for SendError<T> {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
      write!(f, "channel closed")
    }
  }

  impl<T> Error for SendError<T> {}

  macro_rules! send_error {
    ($Name:ident, $NoPlace:ident, $text:literal) => {
      #[derive(Clone, Copy, PartialEq, Eq)]
      pub enum $Name<T> {
        $NoPlace(T),
        Closed(T),
      }

      impl<T> $Name<T> {
        pub fn into_inner(self) -> T {
          match self {
            $Name::$NoPlace(value) | $Name::Closed(value) => value,
          }
        }
      }

      impl<T> Debug for $Name<T> {
        fn fmt(&self, f: &mut Formatter<'_>) -> Result {
          match self {
            $Name::$NoPlace(_) => write!(f, concat!(stringify!($NoPlace), "(..)")),
            $Name::Closed(_) => write!(f, "Closed(..)"),
          }
        }
      }

      impl<T> Display for $Name<T> {
        fn fmt(&self, f: &mut Formatter<'_>) -> Result {
          match self {
            $Name::$NoPlace(_) => write!(f, $text),
            $Name::Closed(_) => write!(f, "channel closed"),
          }
        }
      }

      impl<T> Error for $Name<T> {}
    };
  }

  send_error!(TrySendError, Full, "no available capacity");
  send_error!(SendTimeoutError, Timeout, "timed out waiting on send operation");

  impl<T> From<SendError<T>> for TrySendError<T> {
    fn from(SendError(value): SendError<T>) -> Self {
      TrySendError::Closed(value)
    }
  }

  #[derive(Clone, Copy, Debug, PartialEq, Eq)]
  pub enum TryRecvError {
    Empty,
    Disconnected,
  }

  impl Display for TryRecvError {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
      match self {
        TryRecvError::Empty => write!(f, "receiving on an empty channel"),
        TryRecvError::Disconnected => write!(f, "receiving on a closed channel"),
      }
    }
  }

  impl Error for TryRecvError {}
}

use error::{SendError, SendTimeoutError, TryRecvError, TrySendError};

struct State<T> {
  kernel: ChannelKernel,
  values: VecDeque<T>,
  receiver: Single,
  /// The senders that wait for a place.
  queue: Queue<()>,
  n_senders: usize,
  n_weak: usize,
  /// By the receiver. Places reserved before may still be filled.
  is_closed: bool,
  is_receiver_gone: bool,
}

struct Channel<T> {
  state: Mutex<State<T>>,
  closed: Notify,
}

impl<T> State<T> {
  fn try_reserve(&mut self, n: u64) -> Result<(), TrySendError<()>> {
    if self.is_closed || n > self.kernel.capacity {
      Err(TrySendError::Closed(()))
    } else if (n == 0 || self.queue.is_empty()) && self.kernel.reserve(n) {
      Ok(())
    } else {
      Err(TrySendError::Full(()))
    }
  }

  fn pop(&mut self) -> Option<T> {
    if self.kernel.pop() { self.values.pop_front() } else { None }
  }

  /// To be called once places are free.
  fn serve_senders(&mut self) -> Option<Wakers> {
    let State { kernel, queue, .. } = self;
    queue.serve_all(kernel)
  }

  /// Whether no further value can come.
  fn is_ended(&self) -> bool {
    self.n_senders == 0 || (self.is_closed && self.kernel.reserved == 0)
  }
}

impl<T> Channel<T> {
  fn new(capacity: u64) -> Arc<Self> {
    let state = State {
      kernel: ChannelKernel::new(capacity),
      values: VecDeque::new(),
      receiver: Single::new(),
      queue: Queue::new(any_unit()),
      n_senders: 1,
      n_weak: 0,
      is_closed: false,
      is_receiver_gone: false,
    };
    Arc::new(Channel { state: Mutex::new(state), closed: Notify::new() })
  }

  fn lock(&self) -> MutexGuard<'_, State<T>> {
    self.state.lock().unwrap_or_else(PoisonError::into_inner)
  }

  #[inline(always)]
  fn try_send(&self, value: T) -> Result<(), TrySendError<T>> {
    let mut state = self.lock();
    if state.is_closed {
      return Err(TrySendError::Closed(value));
    }
    if !state.queue.is_empty() || !state.kernel.try_push() {
      return Err(TrySendError::Full(value));
    }
    state.values.push_back(value);
    let waker = state.receiver.unpark();
    drop(state);
    if let Some(waker) = waker {
      waker.wake();
    }
    Ok(())
  }

  /// Into a reserved place.
  fn fill(&self, value: T) {
    let mut state = self.lock();
    if state.is_receiver_gone {
      drop(state);
      self.unreserve(1);
      return drop(value);
    }
    state.kernel.fill();
    state.values.push_back(value);
    let waker = state.receiver.unpark();
    drop(state);
    waker.map(Waker::wake);
  }

  fn unreserve(&self, n: u64) {
    let mut state = self.lock();
    state.kernel.unreserve(n);
    let wakers = state.serve_senders();
    let receiver = if state.is_ended() { state.receiver.unpark() } else { None };
    drop(state);
    wakers.map(Wakers::wake);
    receiver.map(Waker::wake);
  }

  #[inline(always)]
  fn poll_recv(&self, cx: &mut Context<'_>) -> Poll<Option<T>> {
    coop::limited(cx, coop::CHEAP, |cx| self.poll_once(cx, &mut None).unwrap_or_else(|| self.poll_again(cx)))
  }

  #[cold]
  fn poll_again(&self, cx: &mut Context<'_>) -> Poll<Option<T>> {
    let mut own = Some(cx.waker().clone());
    self.poll_once(cx, &mut own).expect("it has a waker")
  }

  /// `own` as in `Queue::poll`. `None` if it needs one.
  #[inline(always)]
  fn poll_once(&self, cx: &mut Context<'_>, own: &mut Option<Waker>) -> Option<Poll<Option<T>>> {
    let mut state = self.lock();
    if let Some(value) = state.pop() {
      // `serve_senders` looks too, but its result is slow to pass on.
      if !state.queue.is_empty() {
        let wakers = state.serve_senders();
        drop(state);
        wake_with_value(wakers);
      }
      return Some(Poll::Ready(Some(value)));
    }
    if state.is_ended() {
      return Some(Poll::Ready(None));
    }
    state.receiver.park(cx.waker(), own).then_some(Poll::Pending)
  }

  /// Up to `limit` values, but waits only for the first. 0 at the end.
  fn poll_recv_many(&self, cx: &mut Context<'_>, buffer: &mut Vec<T>, limit: usize) -> Poll<usize> {
    if limit == 0 {
      return Poll::Ready(0);
    }
    let Some(first) = ready!(self.poll_recv(cx)) else {
      return Poll::Ready(0);
    };
    buffer.push(first);
    let mut state = self.lock();
    let n_before = buffer.len();
    buffer.extend(std::iter::from_fn(|| state.pop()).take(limit - 1));
    let wakers = state.serve_senders();
    drop(state);
    wake_with_value(wakers);
    Poll::Ready(1 + buffer.len() - n_before)
  }

  fn try_recv(&self) -> Result<T, TryRecvError> {
    let mut state = self.lock();
    let Some(value) = state.pop() else {
      return Err(if state.is_ended() { TryRecvError::Disconnected } else { TryRecvError::Empty });
    };
    let wakers = state.serve_senders();
    drop(state);
    wake_with_value(wakers);
    Ok(value)
  }

  /// Who waits for a place gets none.
  fn close(&self) {
    let mut state = self.lock();
    state.is_closed = true;
    let wakers = state.queue.send_away();
    drop(state);
    both(|| drop(wakers.wake()), || self.closed.notify_waiters());
  }

  fn drop_receiver(&self) {
    both(|| self.close(), || {
      let mut state = self.lock();
      state.is_receiver_gone = true;
      let values: Vec<T> = std::iter::from_fn(|| state.pop()).collect();
      drop(state);
      // Not under the lock: their `drop` may run any code.
      drop_each(values);
    });
  }
}

/// For who has taken values out: a waker that panics must lose neither them nor their number.
#[inline(always)]
fn wake_with_value(wakers: Option<Wakers>) {
  if let Some(wakers) = wakers {
    contain(|| drop(wakers.wake()));
  }
}

/// Waits for places. Dropping it leaves the queue.
struct Reserve<'a, T> {
  channel: &'a Channel<T>,
  n: u64,
  /// Its ID, while it is in the queue.
  waits: Option<u64>,
}

impl<T> Future for Reserve<'_, T> {
  type Output = Result<(), SendError<()>>;

  fn poll(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Self::Output> {
    let this = self.get_mut();
    coop::limited(cx, coop::CHEAP, |cx| {
      // Declared before the lock is taken, so dropped after it is released.
      let mut own = None;
      let has_places = loop {
        let mut state = this.channel.lock();
        match this.waits {
          Some(id) => match state.queue.poll(id, cx.waker(), &mut own) {
            Look::Ready(places) => break places.is_some(),
            Look::Pending => return Poll::Pending,
            Look::NeedsWaker => {}
          },
          None => match state.try_reserve(this.n) {
            Ok(()) => break true,
            Err(TrySendError::Closed(())) => break false,
            Err(TrySendError::Full(())) => {
              if let Some(waker) = own.take() {
                match state.queue.park(this.n, waker) {
                  Ok(id) => this.waits = Some(id),
                  Err(waker) => {
                    own = Some(waker);
                    drop(state);
                    panic!("{USED_UP}");
                  }
                }
                return Poll::Pending;
              }
            }
          },
        }
        drop(state);
        own = Some(cx.waker().clone());
      };
      this.waits = None;
      Poll::Ready(if has_places { Ok(()) } else { Err(SendError(())) })
    })
  }
}

impl<T> Drop for Reserve<'_, T> {
  fn drop(&mut self) {
    if let Some(id) = self.waits {
      let (unseen, _waker) = self.channel.lock().queue.leave(id);
      // Also if it got nothing: it may have been in the way of smaller ones.
      self.channel.unreserve(unseen.map_or(0, |()| self.n));
    }
  }
}

pub struct Sender<T> {
  channel: Arc<Channel<T>>,
}

/// Does not keep the channel open.
pub struct WeakSender<T> {
  channel: Arc<Channel<T>>,
}

pub struct Receiver<T> {
  channel: Arc<Channel<T>>,
}

pub struct UnboundedSender<T> {
  channel: Arc<Channel<T>>,
}

/// Does not keep the channel open.
pub struct WeakUnboundedSender<T> {
  channel: Arc<Channel<T>>,
}

pub struct UnboundedReceiver<T> {
  channel: Arc<Channel<T>>,
}

pub fn channel<T>(capacity: usize) -> (Sender<T>, Receiver<T>) {
  assert!(capacity > 0, "mpsc bounded channel requires buffer > 0");
  let channel = Channel::new(capacity as u64);
  (Sender { channel: channel.clone() }, Receiver { channel })
}

pub fn unbounded_channel<T>() -> (UnboundedSender<T>, UnboundedReceiver<T>) {
  let channel = Channel::new(u64::MAX);
  (UnboundedSender { channel: channel.clone() }, UnboundedReceiver { channel })
}

/// What the ends of both kinds of channels have.
macro_rules! ends {
  ($Sender:ident, $WeakSender:ident, $Receiver:ident) => {
    impl<T> $Sender<T> {
      /// Until the receiver is gone or closed the channel.
      pub async fn closed(&self) {
        self.channel.closed.wait_until(|| self.is_closed().then_some(())).await
      }

      pub fn is_closed(&self) -> bool {
        self.channel.lock().is_closed
      }

      pub fn same_channel(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.channel, &other.channel)
      }

      pub fn downgrade(&self) -> $WeakSender<T> {
        self.channel.lock().n_weak += 1;
        $WeakSender { channel: self.channel.clone() }
      }

      pub fn strong_count(&self) -> usize {
        self.channel.lock().n_senders
      }

      pub fn weak_count(&self) -> usize {
        self.channel.lock().n_weak
      }
    }

    impl<T> Clone for $Sender<T> {
      fn clone(&self) -> Self {
        self.channel.lock().n_senders += 1;
        $Sender { channel: self.channel.clone() }
      }
    }

    impl<T> Drop for $Sender<T> {
      fn drop(&mut self) {
        let mut state = self.channel.lock();
        state.n_senders -= 1;
        let waker = if state.n_senders == 0 { state.receiver.unpark() } else { None };
        drop(state);
        waker.map(Waker::wake);
      }
    }

    impl<T> $WeakSender<T> {
      /// `None` if there is no sender any more.
      pub fn upgrade(&self) -> Option<$Sender<T>> {
        let mut state = self.channel.lock();
        if state.n_senders == 0 {
          return None;
        }
        state.n_senders += 1;
        Some($Sender { channel: self.channel.clone() })
      }

      pub fn strong_count(&self) -> usize {
        self.channel.lock().n_senders
      }

      pub fn weak_count(&self) -> usize {
        self.channel.lock().n_weak
      }
    }

    impl<T> Clone for $WeakSender<T> {
      fn clone(&self) -> Self {
        self.channel.lock().n_weak += 1;
        $WeakSender { channel: self.channel.clone() }
      }
    }

    impl<T> Drop for $WeakSender<T> {
      fn drop(&mut self) {
        self.channel.lock().n_weak -= 1;
      }
    }

    impl<T> $Receiver<T> {
      /// `None` once no value can come any more. Cancel safe.
      pub async fn recv(&mut self) -> Option<T> {
        poll_fn(|cx| self.poll_recv(cx)).await
      }

      /// Appends up to `limit` values, but waits only for the first. 0 at the end. Cancel safe.
      pub async fn recv_many(&mut self, buffer: &mut Vec<T>, limit: usize) -> usize {
        poll_fn(|cx| self.poll_recv_many(cx, buffer, limit)).await
      }

      pub fn poll_recv(&mut self, cx: &mut Context<'_>) -> Poll<Option<T>> {
        self.channel.poll_recv(cx)
      }

      pub fn poll_recv_many(&mut self, cx: &mut Context<'_>, buffer: &mut Vec<T>, limit: usize) -> Poll<usize> {
        self.channel.poll_recv_many(cx, buffer, limit)
      }

      pub fn try_recv(&mut self) -> Result<T, TryRecvError> {
        self.channel.try_recv()
      }

      pub fn blocking_recv(&mut self) -> Option<T> {
        block_on(self.recv())
      }

      pub fn blocking_recv_many(&mut self, buffer: &mut Vec<T>, limit: usize) -> usize {
        block_on(self.recv_many(buffer, limit))
      }

      /// Nothing can be sent any more. What is in the queue can still be received.
      pub fn close(&mut self) {
        self.channel.close();
      }

      pub fn is_closed(&self) -> bool {
        self.channel.lock().is_ended()
      }

      pub fn is_empty(&self) -> bool {
        self.len() == 0
      }

      pub fn len(&self) -> usize {
        self.channel.lock().values.len()
      }

      pub fn sender_strong_count(&self) -> usize {
        self.channel.lock().n_senders
      }

      pub fn sender_weak_count(&self) -> usize {
        self.channel.lock().n_weak
      }
    }

    impl<T> Drop for $Receiver<T> {
      fn drop(&mut self) {
        self.channel.drop_receiver();
      }
    }

    ends!(debug $Sender $WeakSender $Receiver);
  };
  (debug $($End:ident)*) => {$(
    impl<T> std::fmt::Debug for $End<T> {
      fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct(stringify!($End)).finish_non_exhaustive()
      }
    }
  )*};
}

ends!(Sender, WeakSender, Receiver);
ends!(UnboundedSender, WeakUnboundedSender, UnboundedReceiver);
ends!(debug OwnedPermit);

impl<T> UnboundedSender<T> {
  pub fn send(&self, value: T) -> Result<(), SendError<T>> {
    self.channel.try_send(value).map_err(|e| SendError(e.into_inner()))
  }
}

impl<T> Receiver<T> {
  /// How many places are free.
  pub fn capacity(&self) -> usize {
    self.channel.lock().kernel.n_free() as usize
  }

  pub fn max_capacity(&self) -> usize {
    self.channel.lock().kernel.capacity as usize
  }
}

impl<T> Sender<T> {
  /// Waits for a place. If cancelled, the value is dropped, not sent.
  pub async fn send(&self, value: T) -> Result<(), SendError<T>> {
    let mut value = Some(value);
    // Under one lock if there is a place.
    let sent = poll_fn(|cx| {
      coop::limited(cx, coop::CHEAP, |_| Poll::Ready(value.take().map_or(Ok(()), |value| self.channel.try_send(value))))
    });
    let value = match sent.await {
      Ok(()) => return Ok(()),
      Err(TrySendError::Closed(value)) => return Err(SendError(value)),
      Err(TrySendError::Full(value)) => value,
    };
    match self.reserve().await {
      Ok(permit) => Ok(permit.send(value)),
      Err(_) => Err(SendError(value)),
    }
  }

  pub async fn send_timeout(&self, value: T, bound: Duration) -> Result<(), SendTimeoutError<T>> {
    match timeout(bound, self.reserve()).await {
      Ok(Ok(permit)) => Ok(permit.send(value)),
      Ok(Err(_)) => Err(SendTimeoutError::Closed(value)),
      Err(_) => Err(SendTimeoutError::Timeout(value)),
    }
  }

  pub fn try_send(&self, value: T) -> Result<(), TrySendError<T>> {
    self.channel.try_send(value)
  }

  pub fn blocking_send(&self, value: T) -> Result<(), SendError<T>> {
    block_on(self.send(value))
  }

  async fn reserve_places(&self, n: usize) -> Result<(), SendError<()>> {
    Reserve { channel: &self.channel, n: n as u64, waits: None }.await
  }

  /// Waits for a place, and keeps it for a value that comes later.
  pub async fn reserve(&self) -> Result<Permit<'_, T>, SendError<()>> {
    self.reserve_places(1).await?;
    Ok(Permit { channel: &self.channel })
  }

  /// Waits until all of them are there. Fails also if the channel never has so many.
  pub async fn reserve_many(&self, n: usize) -> Result<PermitIterator<'_, T>, SendError<()>> {
    self.reserve_places(n).await?;
    Ok(PermitIterator { channel: &self.channel, n })
  }

  pub async fn reserve_owned(self) -> Result<OwnedPermit<T>, SendError<()>> {
    self.reserve_places(1).await?;
    Ok(OwnedPermit { sender: Some(self) })
  }

  pub fn try_reserve(&self) -> Result<Permit<'_, T>, TrySendError<()>> {
    self.channel.lock().try_reserve(1)?;
    Ok(Permit { channel: &self.channel })
  }

  pub fn try_reserve_many(&self, n: usize) -> Result<PermitIterator<'_, T>, TrySendError<()>> {
    self.channel.lock().try_reserve(n as u64)?;
    Ok(PermitIterator { channel: &self.channel, n })
  }

  pub fn try_reserve_owned(self) -> Result<OwnedPermit<T>, TrySendError<Self>> {
    let result = self.channel.lock().try_reserve(1);
    match result {
      Ok(()) => Ok(OwnedPermit { sender: Some(self) }),
      Err(TrySendError::Full(())) => Err(TrySendError::Full(self)),
      Err(TrySendError::Closed(())) => Err(TrySendError::Closed(self)),
    }
  }

  /// How many places are free.
  pub fn capacity(&self) -> usize {
    self.channel.lock().kernel.n_free() as usize
  }

  pub fn max_capacity(&self) -> usize {
    self.channel.lock().kernel.capacity as usize
  }
}

/// A reserved place. Dropping it makes the place free.
pub struct Permit<'a, T> {
  channel: &'a Channel<T>,
}

impl<T> Permit<'_, T> {
  pub fn send(self, value: T) {
    std::mem::ManuallyDrop::new(self).channel.fill(value);
  }
}

impl<T> Drop for Permit<'_, T> {
  fn drop(&mut self) {
    self.channel.unreserve(1);
  }
}

impl<T> std::fmt::Debug for Permit<'_, T> {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    f.debug_struct("Permit").finish_non_exhaustive()
  }
}

/// `n` reserved places.
pub struct PermitIterator<'a, T> {
  channel: &'a Channel<T>,
  n: usize,
}

impl<'a, T> Iterator for PermitIterator<'a, T> {
  type Item = Permit<'a, T>;

  fn next(&mut self) -> Option<Permit<'a, T>> {
    self.n = self.n.checked_sub(1)?;
    Some(Permit { channel: self.channel })
  }

  fn size_hint(&self) -> (usize, Option<usize>) {
    (self.n, Some(self.n))
  }
}

impl<T> ExactSizeIterator for PermitIterator<'_, T> {}

impl<T> Drop for PermitIterator<'_, T> {
  fn drop(&mut self) {
    if self.n > 0 {
      self.channel.unreserve(self.n as u64);
    }
  }
}

impl<T> std::fmt::Debug for PermitIterator<'_, T> {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    f.debug_struct("PermitIterator").field("n", &self.n).finish_non_exhaustive()
  }
}

/// A reserved place that keeps the sender.
pub struct OwnedPermit<T> {
  /// `None` only once the place is used or given back.
  sender: Option<Sender<T>>,
}

impl<T> OwnedPermit<T> {
  fn take(&mut self) -> Sender<T> {
    self.sender.take().expect("used only once")
  }

  pub fn send(mut self, value: T) -> Sender<T> {
    let sender = self.take();
    sender.channel.fill(value);
    sender
  }

  /// Makes the place free.
  pub fn release(mut self) -> Sender<T> {
    let sender = self.take();
    sender.channel.unreserve(1);
    sender
  }

  pub fn same_channel(&self, other: &Self) -> bool {
    matches!((&self.sender, &other.sender), (Some(a), Some(b)) if a.same_channel(b))
  }

  pub fn same_channel_as_sender(&self, sender: &Sender<T>) -> bool {
    self.sender.as_ref().is_some_and(|own| own.same_channel(sender))
  }
}

impl<T> Drop for OwnedPermit<T> {
  fn drop(&mut self) {
    if let Some(sender) = &self.sender {
      sender.channel.unreserve(1);
    }
  }
}
