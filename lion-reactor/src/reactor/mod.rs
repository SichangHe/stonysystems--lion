#![cfg_attr(verus_keep_ghost, verus::trusted)]

pub(crate) mod enter;
pub mod ext;
pub(crate) mod new;
mod park;
mod register;
mod timer;
mod waker;

use crate::resource_slab::ResourceSlab;
use crate::spec::log::Log;
use crate::io_resource::IoDriver;
use lion_timer_wheel::{Timer, TimerWheel};
use std::sync::Arc;
use crate::types::{IoEventQueue, Poll, ResourceId, Waker};
use vstd::prelude::*;

verus! {

pub struct Reactor {
  pub next_resource_id: u64,
  pub poll: Poll,
  pub events: IoEventQueue,
  pub wheel: TimerWheel,
  pub resources: ResourceSlab,
  /// Of `poll`; public only because specs read the other fields. Never exchange it.
  pub io: Arc<IoDriver>,
  pub log: Ghost<Log>,
  pub free_rids: Vec<u64>,
  /// The timer deregistered last. It leaves the wheel at the next `park`, unless the next
  /// registration takes it over.
  pub pending_deregister: Option<(ResourceId, Arc<Timer>)>,
}

pub struct ReactorGuard {
  pub _private: (),
}

}

impl Drop for Reactor {
  fn drop(&mut self) {
    self.io.close();
  }
}
