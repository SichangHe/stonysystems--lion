//! `watch` blocks nowhere. Its ends have types of their own as they are `Debug` for any `T` here.
#![cfg_attr(verus_keep_ghost, verus::trusted)]

use tokio::sync::watch;

pub use error::{RecvError, SendError};
pub use watch::{error, Ref};

pub struct Sender<T>(watch::Sender<T>);
pub struct Receiver<T>(watch::Receiver<T>);

debug_any!(Sender Receiver);
converts!(watch: Sender<T>, Receiver<T>);

pub fn channel<T>(init: T) -> (Sender<T>, Receiver<T>) {
  let (tx, rx) = watch::channel(init);
  (Sender(tx), Receiver(rx))
}

impl<T> Sender<T> {
  pass! {
    fn send(&self, value: T) -> Result<(), SendError<T>>;
    fn send_replace(&self, value: T) -> T;
    fn borrow(&self) -> Ref<'_, T>;
    fn is_closed(&self) -> bool;
    async fn closed(&self);
    fn receiver_count(&self) -> usize;
    fn sender_count(&self) -> usize;
  }

  pub fn send_modify<F: FnOnce(&mut T)>(&self, modify: F) {
    self.0.send_modify(modify);
  }

  pub fn send_if_modified<F: FnOnce(&mut T) -> bool>(&self, modify: F) -> bool {
    self.0.send_if_modified(modify)
  }

  pub fn new(init: T) -> Self {
    Sender(watch::Sender::new(init))
  }

  pub fn subscribe(&self) -> Receiver<T> {
    Receiver(self.0.subscribe())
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

impl<T: Default> Default for Sender<T> {
  fn default() -> Self {
    Self::new(T::default())
  }
}

impl<T> Receiver<T> {
  pass! {
    async fn changed(&mut self) -> Result<(), RecvError>;
    async fn wait_for(&mut self, is_wanted: impl FnMut(&T) -> bool) -> Result<Ref<'_, T>, RecvError>;
    fn borrow(&self) -> Ref<'_, T>;
    fn borrow_and_update(&mut self) -> Ref<'_, T>;
    fn has_changed(&self) -> Result<bool, RecvError>;
    fn mark_changed(&mut self);
    fn mark_unchanged(&mut self);
  }

  pub fn is_closed(&self) -> bool {
    self.has_changed().is_err()
  }

  pub fn same_channel(&self, other: &Self) -> bool {
    self.0.same_channel(&other.0)
  }
}

impl<T> Clone for Receiver<T> {
  fn clone(&self) -> Self {
    Receiver(self.0.clone())
  }
}
