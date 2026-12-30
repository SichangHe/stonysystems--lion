#![cfg_attr(verus_keep_ghost, verus::trusted)]

use super::block_on;
use crate::time::{timeout, Duration};
use error::{SendError, SendTimeoutError, TryRecvError, TrySendError};
use std::task::{Context, Poll};
use tokio::sync::mpsc;

pub use mpsc::{error, Permit, PermitIterator, UnboundedSender, WeakUnboundedSender};

pub struct Sender<T>(mpsc::Sender<T>);
pub struct WeakSender<T>(mpsc::WeakSender<T>);
pub struct OwnedPermit<T>(mpsc::OwnedPermit<T>);
pub struct Receiver<T>(mpsc::Receiver<T>);
pub struct UnboundedReceiver<T>(mpsc::UnboundedReceiver<T>);

debug_any!(Sender WeakSender OwnedPermit Receiver UnboundedReceiver);
converts!(mpsc: Sender<T>, WeakSender<T>, OwnedPermit<T>, Receiver<T>, UnboundedReceiver<T>);

#[track_caller]
pub fn channel<T>(capacity: usize) -> (Sender<T>, Receiver<T>) {
  let (tx, rx) = mpsc::channel(capacity);
  (Sender(tx), Receiver(rx))
}

pub fn unbounded_channel<T>() -> (UnboundedSender<T>, UnboundedReceiver<T>) {
  let (tx, rx) = mpsc::unbounded_channel();
  (tx, UnboundedReceiver(rx))
}

impl<T> Sender<T> {
  pass! {
    async fn send(&self, value: T) -> Result<(), SendError<T>>;
    fn try_send(&self, value: T) -> Result<(), TrySendError<T>>;
    async fn closed(&self);
    fn is_closed(&self) -> bool;
    async fn reserve(&self) -> Result<Permit<'_, T>, SendError<()>>;
    async fn reserve_many(&self, n: usize) -> Result<PermitIterator<'_, T>, SendError<()>>;
    fn try_reserve(&self) -> Result<Permit<'_, T>, TrySendError<()>>;
    fn try_reserve_many(&self, n: usize) -> Result<PermitIterator<'_, T>, TrySendError<()>>;
    fn capacity(&self) -> usize;
    fn max_capacity(&self) -> usize;
    fn strong_count(&self) -> usize;
    fn weak_count(&self) -> usize;
  }

  pub async fn send_timeout(&self, value: T, bound: Duration) -> Result<(), SendTimeoutError<T>> {
    match timeout(bound, self.reserve()).await {
      Ok(Ok(permit)) => Ok(permit.send(value)),
      Ok(Err(_)) => Err(SendTimeoutError::Closed(value)),
      Err(_) => Err(SendTimeoutError::Timeout(value)),
    }
  }

  #[track_caller]
  pub fn blocking_send(&self, value: T) -> Result<(), SendError<T>> {
    block_on(self.send(value))
  }

  pub async fn reserve_owned(self) -> Result<OwnedPermit<T>, SendError<()>> {
    self.0.reserve_owned().await.map(OwnedPermit)
  }

  pub fn try_reserve_owned(self) -> Result<OwnedPermit<T>, TrySendError<Self>> {
    self.0.try_reserve_owned().map(OwnedPermit).map_err(|error| match error {
      TrySendError::Full(tx) => TrySendError::Full(Sender(tx)),
      TrySendError::Closed(tx) => TrySendError::Closed(Sender(tx)),
    })
  }

  pub fn same_channel(&self, other: &Self) -> bool {
    self.0.same_channel(&other.0)
  }

  pub fn downgrade(&self) -> WeakSender<T> {
    WeakSender(self.0.downgrade())
  }
}

impl<T> Clone for Sender<T> {
  fn clone(&self) -> Self {
    Sender(self.0.clone())
  }
}

impl<T> WeakSender<T> {
  pass! {
    fn strong_count(&self) -> usize;
    fn weak_count(&self) -> usize;
  }

  pub fn upgrade(&self) -> Option<Sender<T>> {
    self.0.upgrade().map(Sender)
  }
}

impl<T> Clone for WeakSender<T> {
  fn clone(&self) -> Self {
    WeakSender(self.0.clone())
  }
}

impl<T> OwnedPermit<T> {
  pub fn send(self, value: T) -> Sender<T> {
    Sender(self.0.send(value))
  }

  pub fn release(self) -> Sender<T> {
    Sender(self.0.release())
  }

  pub fn same_channel(&self, other: &Self) -> bool {
    self.0.same_channel(&other.0)
  }

  pub fn same_channel_as_sender(&self, sender: &Sender<T>) -> bool {
    self.0.same_channel_as_sender(&sender.0)
  }
}

macro_rules! receives {
  ($Receiver:ident) => {
    impl<T> $Receiver<T> {
      pass! {
        async fn recv(&mut self) -> Option<T>;
        async fn recv_many(&mut self, buffer: &mut Vec<T>, limit: usize) -> usize;
        fn poll_recv(&mut self, cx: &mut Context<'_>) -> Poll<Option<T>>;
        fn poll_recv_many(&mut self, cx: &mut Context<'_>, buffer: &mut Vec<T>, limit: usize) -> Poll<usize>;
        fn try_recv(&mut self) -> Result<T, TryRecvError>;
        fn close(&mut self);
        fn is_closed(&self) -> bool;
        fn is_empty(&self) -> bool;
        fn len(&self) -> usize;
        fn sender_strong_count(&self) -> usize;
        fn sender_weak_count(&self) -> usize;
      }

      #[track_caller]
      pub fn blocking_recv(&mut self) -> Option<T> {
        block_on(self.recv())
      }

      #[track_caller]
      pub fn blocking_recv_many(&mut self, buffer: &mut Vec<T>, limit: usize) -> usize {
        block_on(self.recv_many(buffer, limit))
      }
    }
  };
}

receives!(Receiver);
receives!(UnboundedReceiver);

impl<T> Receiver<T> {
  pass! {
    fn capacity(&self) -> usize;
    fn max_capacity(&self) -> usize;
  }
}
