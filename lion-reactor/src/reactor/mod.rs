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
use crate::io_driver::Registrations;
use crate::io_resource::{IoResource, WakersView};
use crate::spec::types::WakerView;
#[cfg(verus_keep_ghost)]
use crate::types::wakes;
use lion_timer_wheel::{Entry, Timer, TimerWheel};
use std::sync::Arc;
use crate::types::{ResourceId, Waker};
use vstd::prelude::*;
use vstd::resource::ghost_var::GhostVarAuth;

verus! {

pub struct Reactor {
  pub next_resource_id: u64,
  pub wheel: TimerWheel,
  pub resources: ResourceSlab,
  pub registrations: Registrations,
  /// By resource ID, the other half of `IoResource::wakers`.
  pub io_wakers: Tracked<Map<nat, GhostVarAuth<WakersView>>>,
  pub log: Ghost<Log>,
  pub free_rids: Vec<u64>,
  /// The timer deregistered last. It leaves the wheel at the next `park`, unless the next
  /// registration takes it over.
  pub pending_deregister: Option<(ResourceId, Arc<Timer>)>,
}

pub open spec fn timer_wakers_held(entries: IMap<u64, Entry>, wakers: IMap<nat, WakerView>) -> bool {
  forall |id: u64| #[trigger] entries.contains_key(id) ==>
    wakers.contains_key(id as nat) && wakers[id as nat] == wakes(entries[id].waker)
}

pub open spec fn io_wakers(read: IMap<nat, WakerView>, write: IMap<nat, WakerView>, id: nat) -> WakersView {
  WakersView {
    read: if read.contains_key(id) { Some(read[id]) } else { None },
    write: if write.contains_key(id) { Some(write[id]) } else { None },
  }
}

impl Reactor {
  /// Each timer in the wheel has the waker that it was registered with, and each socket that
  /// can have events has those that were set last.
  pub open spec fn wakers_held(&self) -> bool {
    &&& timer_wakers_held(self.wheel.entries@, self.resources.timer_wakers_view())
    &&& forall |id: nat| #[trigger] self.registrations.resources().contains_key(id) ==> {
          let resource = self.registrations.resources()[id];
          &&& id < self.next_resource_id
          &&& resource@ == id
          &&& self.io_wakers@.contains_key(id)
          &&& self.io_wakers@[id].id() == resource.wakers_id()
          &&& self.io_wakers@[id]@ == io_wakers(self.resources.read_wakers_view(), self.resources.write_wakers_view(), id)
        }
  }

  /// This reactor registered this resource, and has not deregistered it.
  pub open spec fn is_registered(&self, resource: IoResource) -> bool {
    &&& self.registrations.resources().contains_key(resource@)
    &&& self.registrations.resources()[resource@] == resource
    &&& self.registrations.sources().contains_key(resource@)
  }
}

pub struct ReactorGuard {
  pub _private: (),
}

}

impl Drop for Reactor {
  /// While the reactor is whole: a waker that is freed here may use it.
  fn drop(&mut self) {
    self.registrations.close();
  }
}
