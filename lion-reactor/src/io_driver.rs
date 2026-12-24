//! What the OS knows of the sockets. It has the address of an `IoResource` and returns it with
//! each event, so the registration keeps a reference to the resource.

#![cfg_attr(verus_keep_ghost, verus::trusted)]

use crate::handle::ReturnedTimers;
use crate::io_resource::IoResource;
use crate::spec::types::SourceView;
use crate::types::{
  Duration, Interest, InterruptHandle, InterruptHandleInner, IoError, IoEvent, IoMode, IoResult,
  Source,
};
use mio::unix::SourceFd;
use std::collections::HashMap;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, MutexGuard, OnceLock};
use vstd::prelude::*;

verus! {

/// What a socket needs of its reactor, also on another thread or after the reactor is gone.
#[verifier::external_body]
pub struct IoDriver {
  registry: mio::Registry,
  registered: Mutex<Registered>,
  role: OnceLock<Role>,
  /// Empty if tasks of this reactor's thread never move to others.
  returned_timers: OnceLock<Arc<ReturnedTimers>>,
  /// Empty if tasks of this reactor's thread never move to others.
  sockets: OnceLock<Arc<SocketCount>>,
}

/// The address of the resource that an event is for.
#[verifier::external_body]
pub struct IoResourcePtr(*const IoResource);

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
  interrupt: InterruptHandleInner,
}

impl Registrations {
  /// By ID, the resources that are not freed. Each registration keeps a reference.
  pub uninterp spec fn resources(&self) -> Map<nat, IoResource>;

  /// By ID, the sockets that this reactor registered and has not deregistered itself. One that
  /// was deregistered on another thread stays here.
  pub uninterp spec fn sources(&self) -> Map<nat, SourceView>;

  /// The resource that this is the address of is not freed.
  pub open spec fn has(&self, ptr: IoResourcePtr) -> bool {
    let resource = ptr.resource();
    self.resources().contains_key(resource@) && self.resources()[resource@] == resource
  }

  #[verifier::external_body]
  #[inline(always)]
  pub(crate) fn get(&self, ptr: &IoResourcePtr) -> (r: &IoResource)
    requires self.has(*ptr),
    ensures *r == ptr.resource(),
  {
    // SAFETY: the address of an `Arc` in `Registered`, which stays there while `self` is borrowed:
    // only `free_released` drops it.
    unsafe { &*ptr.0 }
  }

  /// Frees what was deregistered before now, also on other threads: the proofs cannot know what
  /// that is. Call it when the events of the last poll are done with.
  #[verifier::external_body]
  pub(crate) fn free_released(&mut self)
    ensures
      final(self).resources() <= old(self).resources(),
      final(self).sources() == old(self).sources(),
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

/// Not the address of any resource.
const INTERRUPT: mio::Token = mio::Token(0);

impl Registrations {
  fn setup() -> std::io::Result<(Self, InterruptHandle)> {
    let poll = mio::Poll::new()?;
    let driver = Arc::new(IoDriver {
      registry: poll.registry().try_clone()?,
      registered: Mutex::default(),
      role: OnceLock::new(),
      returned_timers: OnceLock::new(),
      sockets: OnceLock::new(),
    });
    let waker = mio::Waker::new(poll.registry(), INTERRUPT)?;
    let interrupt = InterruptHandleInner::new(waker);
    let handle = InterruptHandle { inner: interrupt.clone() };
    Ok((Registrations { poll, events: mio::Events::with_capacity(1024), driver, interrupt }, handle))
  }

  pub(crate) fn poll(&mut self, timeout: Option<Duration>) -> IoResult<Vec<IoEvent>> {
    // Older versions of mio cut off what is more than this, 24.8 days. Ending early does no harm.
    let mut timeout = timeout.map(|d| std::time::Duration::from_millis(d.as_millis().min(i32::MAX as u64)));
    // Last thing before the poll: other code in the park, as wakers' destructors, may interrupt.
    let sleeps = timeout.is_none_or(|t| !t.is_zero()) && self.interrupt.try_sleep();
    if !sleeps {
      timeout = Some(std::time::Duration::ZERO);
    }
    let result = self.poll.poll(&mut self.events, timeout);
    if sleeps {
      self.interrupt.end_sleep();
    }
    match result {
      Ok(()) => IoResult::Ok(collect_io_events(&self.events)),
      Err(e) => IoResult::Err(IoError { inner: e }),
    }
  }
}

impl crate::reactor::Reactor {
  /// Only the first call counts. If the reactor `is_worker`, its thread does nothing but poll it and run
  /// tasks until the whole group ends. So it takes over sockets that its tasks wait for from those of
  /// the group that are not.
  pub fn join_group(&self, group: Group, is_worker: bool) {
    let _ = self.registrations.driver.role.set(Role { group, is_worker });
  }

  /// From now on, `deregister_returned` finds the timers of this reactor that sleeps on other threads leave.
  pub fn accept_returned_timers(&self) {
    let _ = self.registrations.driver.returned_timers.set(Arc::default());
  }

  /// Has this reactor's sockets counted with those of the other workers. To be called before it has any.
  pub fn count_sockets(&self, sockets: Arc<SocketCount>) {
    let _ = self.registrations.driver.sockets.set(sockets);
  }

  /// Whether the last park saw an event of a source, or there was an interrupt.
  pub fn saw_events(&self) -> bool {
    !self.registrations.events.is_empty() || self.registrations.interrupt.is_interrupted()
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

fn collect_io_events(mio_events: &mio::event::Events) -> Vec<IoEvent> {
  let mut events = Vec::with_capacity(64);
  for e in mio_events.iter() {
    if e.token() == INTERRUPT {
      continue;
    }
    let resource = || IoResourcePtr(std::ptr::with_exposed_provenance(e.token().0));
    let error = e.is_error();
    let read_closed = e.is_read_closed();
    let write_closed = e.is_write_closed();
    if e.is_readable() || read_closed {
      events.push(IoEvent {
        resource: resource(),
        mode: IoMode::Readable,
        error,
        read_closed,
        write_closed,
      });
    }
    if e.is_writable() || write_closed {
      events.push(IoEvent {
        resource: resource(),
        mode: IoMode::Writable,
        error,
        read_closed,
        write_closed,
      });
    }
  }
  events
}

/// The reactors of one runtime with several threads. No two calls of `new` give the same.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Group(u64);

impl Group {
  pub fn new() -> Self {
    static NEXT: AtomicU64 = AtomicU64::new(0);
    Group(NEXT.fetch_add(1, Ordering::Relaxed))
  }
}

impl Default for Group {
  fn default() -> Self {
    Self::new()
  }
}

impl std::fmt::Display for Group {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    self.0.fmt(f)
  }
}

/// How many sockets the reactors of all workers of one runtime have.
pub struct SocketCount {
  n_workers: usize,
  n_sockets: AtomicUsize,
}

impl SocketCount {
  pub fn new(n_workers: usize) -> Arc<Self> {
    Arc::new(SocketCount { n_workers, n_sockets: AtomicUsize::new(0) })
  }
}

struct Role {
  group: Group,
  is_worker: bool,
}

#[derive(Default)]
struct Registered {
  /// What the OS knows, by the address that it knows. So each stays where it is.
  resources: HashMap<usize, Arc<IoResource>>,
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
  /// Whether a socket of `other` should move here when a task here waits for it.
  pub(crate) fn takes_over_from(&self, other: &IoDriver) -> bool {
    match (self.role.get(), other.role.get()) {
      (Some(here), Some(there)) => here.is_worker && !there.is_worker && here.group == there.group,
      _ => false,
    }
  }

  /// Whether this has over one socket more than the workers have on average. So it is not true of all of them,
  /// unless others change the count meanwhile: it only helps to spread the sockets.
  pub(crate) fn has_many_sockets(&self) -> bool {
    self.sockets.get().is_some_and(|all| {
      let ours = lock(&self.registered).resources.len();
      ours.saturating_sub(1) * all.n_workers > all.n_sockets.load(Ordering::Relaxed)
    })
  }

  #[inline]
  pub(crate) fn returned_timers(&self) -> Option<&Arc<ReturnedTimers>> {
    self.returned_timers.get()
  }

  pub(crate) fn register(
    &self,
    resource: &Arc<IoResource>,
    source: &mut Source,
    interest: Interest,
  ) -> IoResult<()> {
    let address = Arc::as_ptr(resource).expose_provenance();
    lock(&self.registered).resources.insert(address, resource.clone());
    match self.registry.register(&mut SourceFd(&source.fd), mio::Token(address), interest_to_mio(interest)) {
      Ok(()) => {
        if let Some(all) = self.sockets.get() {
          all.n_sockets.fetch_add(1, Ordering::Relaxed);
        }
        IoResult::Ok(())
      }
      Err(e) => {
        lock(&self.registered).resources.remove(&address);
        IoResult::Err(IoError { inner: e })
      }
    }
  }

  /// # Safety
  ///
  /// `source` must be what `resource` was registered with, here, and this must be called at most once:
  /// else the resource may be freed while the OS still knows its address.
  pub(crate) unsafe fn deregister(
    &self,
    resource: &Arc<IoResource>,
    source: &mut Source,
  ) -> IoResult<()> {
    if let Err(e) = self.registry.deregister(&mut SourceFd(&source.fd)) {
      // The OS may still know the address, so the resource stays as long as the reactor.
      return IoResult::Err(IoError { inner: e });
    }
    if let Some(all) = self.sockets.get() {
      all.n_sockets.fetch_sub(1, Ordering::Relaxed);
    }
    let mut registered = lock(&self.registered);
    let resource = registered.resources.remove(&Arc::as_ptr(resource).addr());
    if !registered.closed {
      registered.released.extend(resource);
    }
    IoResult::Ok(())
  }
}
