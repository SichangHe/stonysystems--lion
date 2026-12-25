//! A channel for one value. The verified `OneshotKernel` decides whether it comes.
#![cfg_attr(verus_keep_ghost, verus::trusted)]

use crate::sync::block_on;
use crate::sync::oneshot_kernel::{OState, OneshotKernel, RecvDecision};
use crate::sync::queue::{both, Single};
use lion_executor::coop;
use std::future::{poll_fn, Future};
use std::pin::Pin;
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};
use std::task::{Context, Poll, Waker};

pub mod error {
  #[derive(Clone, Debug, PartialEq, Eq)]
  pub struct RecvError(pub(super) ());

  impl std::fmt::Display for RecvError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
      write!(f, "channel closed")
    }
  }

  impl std::error::Error for RecvError {}

  #[derive(Clone, Debug, PartialEq, Eq)]
  pub enum TryRecvError {
    Empty,
    Closed,
  }

  impl std::fmt::Display for TryRecvError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
      match self {
        TryRecvError::Empty => write!(f, "channel empty"),
        TryRecvError::Closed => write!(f, "channel closed"),
      }
    }
  }

  impl std::error::Error for TryRecvError {}
}

pub use error::RecvError;
use error::TryRecvError;

struct State<T> {
  /// `Closed` if either side left before the value was sent.
  kernel: OneshotKernel,
  value: Option<T>,
  receiver: Single,
  /// Waits in `closed`.
  sender: Single,
}

impl<T> State<T> {
  fn is_closed(&self) -> bool {
    matches!(self.kernel.st, OState::Closed)
  }
}

struct Channel<T> {
  state: Mutex<State<T>>,
}

impl<T> Channel<T> {
  fn lock(&self) -> MutexGuard<'_, State<T>> {
    self.state.lock().unwrap_or_else(PoisonError::into_inner)
  }

  /// One side goes. A value that was sent stays.
  fn close(&self) {
    let mut state = self.lock();
    state.kernel.close_step();
    let (receiver, sender) = (state.receiver.unpark(), state.sender.unpark());
    drop(state);
    both(|| drop(receiver.map(Waker::wake)), || drop(sender.map(Waker::wake)));
  }

  fn try_recv(&self) -> Result<T, TryRecvError> {
    let mut state = self.lock();
    match state.kernel.recv_step() {
      RecvDecision::Ready => state.value.take().ok_or(TryRecvError::Closed),
      RecvDecision::Closed => Err(TryRecvError::Closed),
      RecvDecision::Park => Err(TryRecvError::Empty),
    }
  }
}

pub struct Sender<T> {
  channel: Arc<Channel<T>>,
}

pub struct Receiver<T> {
  channel: Arc<Channel<T>>,
  is_terminated: bool,
}

pub fn channel<T>() -> (Sender<T>, Receiver<T>) {
  let state = State { kernel: OneshotKernel::new(), value: None, receiver: Single::new(), sender: Single::new() };
  let channel = Arc::new(Channel { state: Mutex::new(state) });
  (Sender { channel: channel.clone() }, Receiver { channel, is_terminated: false })
}

impl<T> Sender<T> {
  /// Gives the value back if the receiver is gone.
  pub fn send(self, value: T) -> Result<(), T> {
    let mut state = self.channel.lock();
    if !state.kernel.send_step() {
      return Err(value);
    }
    state.value = Some(value);
    let waker = state.receiver.unpark();
    drop(state);
    waker.map(Waker::wake);
    Ok(())
  }

  pub fn is_closed(&self) -> bool {
    self.channel.lock().is_closed()
  }

  /// Until the receiver is gone.
  pub async fn closed(&mut self) {
    poll_fn(|cx| self.poll_closed(cx)).await
  }

  pub fn poll_closed(&mut self, cx: &mut Context<'_>) -> Poll<()> {
    coop::limited(cx, coop::CHEAP, |cx| {
      // Declared before the lock is taken, so dropped after it is released.
      let mut own = None;
      loop {
        let mut state = self.channel.lock();
        if state.is_closed() {
          return Poll::Ready(());
        }
        if state.sender.park(cx.waker(), &mut own) {
          return Poll::Pending;
        }
        drop(state);
        own = Some(cx.waker().clone());
      }
    })
  }
}

impl<T> Drop for Sender<T> {
  fn drop(&mut self) {
    self.channel.close();
  }
}

impl<T> Receiver<T> {
  /// Nothing can be sent any more. What was sent before can still be received.
  pub fn close(&mut self) {
    self.channel.close();
  }

  pub fn is_terminated(&self) -> bool {
    self.is_terminated
  }

  pub fn is_empty(&self) -> bool {
    self.channel.lock().value.is_none()
  }

  pub fn try_recv(&mut self) -> Result<T, TryRecvError> {
    let result = self.channel.try_recv();
    self.is_terminated |= !matches!(result, Err(TryRecvError::Empty));
    result
  }

  pub fn blocking_recv(self) -> Result<T, RecvError> {
    block_on(self)
  }
}

impl<T> Future for Receiver<T> {
  type Output = Result<T, RecvError>;

  fn poll(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Self::Output> {
    let this = self.get_mut();
    coop::limited(cx, coop::CHEAP, |cx| {
      // Declared before the lock is taken, so dropped after it is released.
      let mut own = None;
      let result = loop {
        let mut state = this.channel.lock();
        match state.kernel.recv_step() {
          RecvDecision::Ready => break state.value.take().ok_or(RecvError(())),
          RecvDecision::Closed => break Err(RecvError(())),
          RecvDecision::Park => {
            if state.receiver.park(cx.waker(), &mut own) {
              return Poll::Pending;
            }
          }
        }
        drop(state);
        own = Some(cx.waker().clone());
      };
      this.is_terminated = true;
      Poll::Ready(result)
    })
  }
}

impl<T> Drop for Receiver<T> {
  fn drop(&mut self) {
    self.channel.close();
    // Not under the lock: its `drop` may run any code.
    let value = self.channel.lock().value.take();
    drop(value);
  }
}

impl<T> std::fmt::Debug for Sender<T> {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    f.debug_struct("oneshot::Sender").finish_non_exhaustive()
  }
}

impl<T> std::fmt::Debug for Receiver<T> {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    f.debug_struct("oneshot::Receiver").finish_non_exhaustive()
  }
}
