//! `Notify` blocks nowhere. It has a type of its own as `new` is `const` here, and programs use that in statics.
#![cfg_attr(verus_keep_ghost, verus::trusted)]

use std::sync::Arc;
use tokio::sync;

pub use sync::futures::{Notified, OwnedNotified};

#[repr(transparent)]
#[derive(Debug, Default)]
pub struct Notify(sync::Notify);

converts!(sync: Notify);

impl Notify {
  pub const fn new() -> Self {
    Notify(sync::Notify::const_new())
  }

  pub const fn const_new() -> Self {
    Self::new()
  }

  pass! {
    fn notify_one(&self);
    fn notify_last(&self);
    fn notify_waiters(&self);
    fn notified(&self) -> Notified<'_>;
  }

  arc_of_tokios!(sync::Notify);

  pub fn notified_owned(self: Arc<Self>) -> OwnedNotified {
    self.tokios().notified_owned()
  }
}
