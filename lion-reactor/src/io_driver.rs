//! What the OS knows of the sockets. It has a number for each `IoResource` and returns it with
//! each event. No number is used twice, so an event of a resource that is gone is ignored.
//!
//! TODO: slow: each event looks its number up in a hash map and counts a reference, and each
//! registration locks and hashes. Better: a vector with a generation in each number, or the
//! address again, once something proves that no event can outlive its registration.

#![cfg_attr(verus_keep_ghost, verus::trusted)]

use crate::io_resource::IoResource;
use crate::spec::types::SourceView;
use crate::types::{
  Duration, Interest, InterruptHandle, InterruptHandleInner, IoError, IoEvent, IoMode, IoResult,
  Source,
};
use std::collections::HashMap;
use std::sync::atomic::{AtomicU8, Ordering};
use std::sync::{Arc, Mutex, MutexGuard};
use mio::unix::SourceFd;
use vstd::prelude::*;

verus! {

/// What a socket needs of its reactor, also on another thread or after the reactor is gone.
#[verifier::external_body]
pub struct IoDriver {
  registry: mio::Registry,
  registered: Mutex<Registered>,
  /// A `Role`.
  role: AtomicU8,
}

/// The resource that an event is for.
#[verifier::external_body]
pub struct IoResourcePtr(Arc<IoResource>);

impl IoResourcePtr {
  pub uninterp spec fn resource(&self) -> IoResource;
}

/// The reactor's side: its epoll instance and what is registered there. Only this can poll or
/// free, so no resource is freed while an event is looked at.
#[verifier::external_body]
pub struct Registrations {
  poll: mio::Poll,
  events: mio::Events,
  driver: Arc<IoDriver>,
}

impl Registrations {
  /// By ID, the resources that are not freed. Each registration keeps a reference.
  pub uninterp spec fn resources(&self) -> Map<nat, IoResource>;

  /// By ID, the sockets that this reactor registered and has not deregistered itself. One that
  /// was deregistered on another thread stays here.
  pub uninterp spec fn sources(&self) -> Map<nat, SourceView>;

  /// The events that the last poll returned. Only a poll changes it.
  pub uninterp spec fn polled(&self) -> Seq<IoEvent>;

  /// `free_released` ran since the last poll.
  pub uninterp spec fn has_freed(&self) -> bool;

  /// The resource of the event is not freed.
  pub open spec fn has(&self, ptr: IoResourcePtr) -> bool {
    let resource = ptr.resource();
    self.resources().contains_key(resource@) && self.resources()[resource@] == resource
  }

  #[verifier::external_body]
  #[inline(always)]
  pub(crate) fn get<'a>(&self, ptr: &'a IoResourcePtr) -> (r: &'a IoResource)
    requires self.has(*ptr),
    ensures *r == ptr.resource(),
  {
    &ptr.0
  }

  /// Frees what was deregistered before now, also on other threads: the proofs cannot know what
  /// that is. Call it when the events of the last poll are done with.
  #[verifier::external_body]
  pub(crate) fn free_released(&mut self)
    ensures
      final(self).resources() <= old(self).resources(),
      final(self).sources() == old(self).sources(),
      final(self).has_freed(),
  {
    let released = std::mem::take(&mut lock(&self.driver.registered).released);
    drop(released);
  }

  /// With the handle that interrupts its poll.
  #[verifier::external_body]
  pub(crate) fn new() -> (r: IoResult<(Self, InterruptHandle)>)
    ensures
      r matches IoResult::Ok((registrations, _)) ==> {
        &&& registrations.resources() == Map::<nat, IoResource>::empty()
        &&& registrations.sources() == Map::<nat, SourceView>::empty()
      },
  {
    match Self::setup() {
      Ok(r) => IoResult::Ok(r),
      Err(e) => IoResult::Err(IoError { inner: e }),
    }
  }

  #[verifier::external_body]
  pub(crate) fn driver(&self) -> &Arc<IoDriver> {
    &self.driver
  }
}

}

/// Not the key of any resource.
const INTERRUPT: mio::Token = mio::Token(0);

impl Registrations {
  fn setup() -> std::io::Result<(Self, InterruptHandle)> {
    let poll = mio::Poll::new()?;
    let driver = Arc::new(IoDriver {
      registry: poll.registry().try_clone()?,
      registered: Mutex::default(),
      role: AtomicU8::new(Role::Alone as u8),
    });
    let waker = mio::Waker::new(poll.registry(), INTERRUPT)?;
    let interrupt_handle = InterruptHandle { inner: InterruptHandleInner::new(waker) };
    Ok((Registrations { poll, events: mio::Events::with_capacity(1024), driver }, interrupt_handle))
  }

  pub(crate) fn poll(&mut self, timeout: Option<Duration>) -> IoResult<Vec<IoEvent>> {
    let timeout = timeout.map(|d| std::time::Duration::from_millis(d.as_millis()));
    match self.poll.poll(&mut self.events, timeout) {
      Ok(()) => IoResult::Ok(collect_io_events(&self.events, &lock(&self.driver.registered).resources)),
      Err(e) => IoResult::Err(IoError { inner: e }),
    }
  }
}

impl Drop for Registrations {
  fn drop(&mut self) {
    self.close();
  }
}

impl Registrations {
  /// There will be no more polls. Frees what was released, lets later deregistrations free at once, and
  /// wakes who waits for a socket: they find that it `is_abandoned`.
  pub(crate) fn close(&mut self) {
    let mut registered = lock(&self.driver.registered);
    registered.closed = true;
    let released = std::mem::take(&mut registered.released);
    // Also those that the OS may still know, as their deregistration failed: nobody will look at an event.
    let abandoned = std::mem::take(&mut registered.resources);
    drop(registered);
    drop(released);
    abandoned.values().for_each(|resource| resource.abandon());
  }
}

fn interest_to_mio(interest: Interest) -> mio::Interest {
  match (interest.readable, interest.writable) {
    (true, true) => mio::Interest::READABLE.add(mio::Interest::WRITABLE),
    (true, false) => mio::Interest::READABLE,
    (false, true) => mio::Interest::WRITABLE,
    (false, false) => mio::Interest::READABLE,
  }
}

/// What a reactor's thread is in its runtime. TRIAL: not for merging.
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum Role {
  /// The runtime has one thread.
  Alone,
  /// Of several threads, one that polls only while somebody is inside `block_on`.
  Caller,
  /// Of several threads, one that always polls.
  Worker,
}

impl IoDriver {
  pub(crate) fn role(&self) -> Role {
    match self.role.load(Ordering::Relaxed) {
      0 => Role::Alone,
      1 => Role::Caller,
      _ => Role::Worker,
    }
  }
}

impl crate::reactor::Reactor {
  pub fn set_role(&self, role: Role) {
    self.registrations.driver.role.store(role as u8, Ordering::Relaxed);
  }
}

/// Without those of resources that are deregistered.
fn collect_io_events(
  mio_events: &mio::event::Events,
  resources: &HashMap<usize, Arc<IoResource>>,
) -> Vec<IoEvent> {
  let mut events = Vec::with_capacity(64);
  for e in mio_events.iter() {
    // None also for `INTERRUPT`.
    let Some(resource) = resources.get(&e.token().0) else { continue };
    let error = e.is_error();
    let read_closed = e.is_read_closed();
    let write_closed = e.is_write_closed();
    // The next read gives the error, e.g. that nobody listens where a datagram went.
    if e.is_readable() || read_closed || error {
      events.push(IoEvent {
        resource: IoResourcePtr(resource.clone()),
        mode: IoMode::Readable,
        error,
        read_closed,
        write_closed,
      });
    }
    if e.is_writable() || write_closed {
      events.push(IoEvent {
        resource: IoResourcePtr(resource.clone()),
        mode: IoMode::Writable,
        error,
        read_closed,
        write_closed,
      });
    }
  }
  events
}

#[derive(Default)]
struct Registered {
  /// What the OS knows, by `IoResource::key`.
  resources: HashMap<usize, Arc<IoResource>>,
  last_key: usize,
  /// Deregistered, but the events of the last poll may still name them.
  released: Vec<Arc<IoResource>>,
  /// Nothing will poll again.
  closed: bool,
}

/// Nothing here runs foreign code under the lock.
fn lock<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
  mutex.lock().unwrap_or_else(|e| e.into_inner())
}

impl IoDriver {
  pub(crate) fn register(
    &self,
    resource: &Arc<IoResource>,
    source: &mut Source,
    interest: Interest,
  ) -> IoResult<()> {
    let mut registered = lock(&self.registered);
    // From 1, as 0 is `INTERRUPT`.
    registered.last_key = registered.last_key.checked_add(1).expect("no numbers left");
    let key = registered.last_key;
    resource.key.store(key, Ordering::Relaxed);
    registered.resources.insert(key, resource.clone());
    drop(registered);
    match self.registry.register(&mut SourceFd(&source.fd), mio::Token(key), interest_to_mio(interest)) {
      Ok(()) => IoResult::Ok(()),
      Err(e) => {
        lock(&self.registered).resources.remove(&key);
        IoResult::Err(IoError { inner: e })
      }
    }
  }

  /// `source` must be what `resource` was registered with, here: else another source gets no
  /// more events.
  pub(crate) fn deregister(
    &self,
    resource: &Arc<IoResource>,
    source: &mut Source,
  ) -> IoResult<()> {
    if let Err(e) = self.registry.deregister(&mut SourceFd(&source.fd)) {
      // The OS may still send events for it, so the resource stays as long as the reactor.
      return IoResult::Err(IoError { inner: e });
    }
    let mut registered = lock(&self.registered);
    let registration = registered.resources.remove(&resource.key.load(Ordering::Relaxed));
    if !registered.closed {
      registered.released.extend(registration);
    }
    IoResult::Ok(())
  }
}
