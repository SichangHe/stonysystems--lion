#![cfg_attr(verus_keep_ghost, verus::trusted)]

use super::block_on;
use tokio::sync::broadcast;

pub use broadcast::error;
pub use error::{RecvError, SendError, TryRecvError};

pub struct Sender<T>(broadcast::Sender<T>);
pub struct WeakSender<T>(broadcast::WeakSender<T>);
pub struct Receiver<T>(broadcast::Receiver<T>);

debug_any!(Sender WeakSender Receiver);
converts!(broadcast: Sender<T>, WeakSender<T>, Receiver<T>);

#[track_caller]
pub fn channel<T: Clone>(capacity: usize) -> (Sender<T>, Receiver<T>) {
  let (tx, rx) = broadcast::channel(capacity);
  (Sender(tx), Receiver(rx))
}

impl<T> Sender<T> {
  pass! {
    fn send(&self, value: T) -> Result<usize, SendError<T>>;
    async fn closed(&self);
    fn len(&self) -> usize;
    fn is_empty(&self) -> bool;
    fn receiver_count(&self) -> usize;
    fn strong_count(&self) -> usize;
    fn weak_count(&self) -> usize;
  }

  #[track_caller]
  pub fn new(capacity: usize) -> Self {
    Sender(broadcast::Sender::new(capacity))
  }

  pub fn subscribe(&self) -> Receiver<T> {
    Receiver(self.0.subscribe())
  }

  pub fn downgrade(&self) -> WeakSender<T> {
    WeakSender(self.0.downgrade())
  }

  pub fn same_channel(&self, other: &Self) -> bool {
    self.0.same_channel(&other.0)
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

impl<T> Receiver<T> {
  pass! {
    fn len(&self) -> usize;
    fn is_empty(&self) -> bool;
    fn is_closed(&self) -> bool;
    fn sender_strong_count(&self) -> usize;
    fn sender_weak_count(&self) -> usize;
  }

  pub fn same_channel(&self, other: &Self) -> bool {
    self.0.same_channel(&other.0)
  }
}

impl<T: Clone> Receiver<T> {
  pass! {
    async fn recv(&mut self) -> Result<T, RecvError>;
    fn try_recv(&mut self) -> Result<T, TryRecvError>;
  }

  #[track_caller]
  pub fn blocking_recv(&mut self) -> Result<T, RecvError> {
    block_on(self.recv())
  }

  pub fn resubscribe(&self) -> Self {
    Receiver(self.0.resubscribe())
  }
}
