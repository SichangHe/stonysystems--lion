#![cfg_attr(verus_keep_ghost, verus::trusted)]

use super::block_on;
use error::TryRecvError;
use std::future::Future;
use std::panic::UnwindSafe;
use std::pin::Pin;
use std::task::{Context, Poll};
use tokio::sync::oneshot;

pub use error::RecvError;
pub use oneshot::error;

pub struct Sender<T>(oneshot::Sender<T>);
pub struct Receiver<T>(oneshot::Receiver<T>);

debug_any!(Sender Receiver);
converts!(oneshot: Sender<T>, Receiver<T>);

// A panic leaves no value half sent.
impl<T> UnwindSafe for Sender<T> {}
impl<T> UnwindSafe for Receiver<T> {}

pub fn channel<T>() -> (Sender<T>, Receiver<T>) {
  let (tx, rx) = oneshot::channel();
  (Sender(tx), Receiver(rx))
}

impl<T> Sender<T> {
  pass! {
    async fn closed(&mut self);
    fn is_closed(&self) -> bool;
    fn poll_closed(&mut self, cx: &mut Context<'_>) -> Poll<()>;
  }

  pub fn send(self, value: T) -> Result<(), T> {
    self.0.send(value)
  }
}

impl<T> Receiver<T> {
  pass! {
    fn close(&mut self);
    fn is_terminated(&self) -> bool;
    fn is_empty(&self) -> bool;
    fn try_recv(&mut self) -> Result<T, TryRecvError>;
  }

  #[track_caller]
  pub fn blocking_recv(self) -> Result<T, RecvError> {
    block_on(self)
  }
}

impl<T> Future for Receiver<T> {
  type Output = Result<T, RecvError>;

  fn poll(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Self::Output> {
    Pin::new(&mut self.0).poll(cx)
  }
}
