//! One I/O resource: a single reference-counted allocation, held by the socket and, while the
//! OS knows the socket, by the registration. The OS returns its address with each event.

#![cfg_attr(verus_keep_ghost, verus::trusted)]

use crate::reactor::ext::interest_to_mio;
use crate::spec::types::ResourceIdView;
use crate::types::{Interest, IoError, IoMode, IoResult, ResourceId, Source, Waker};
use std::sync::atomic::{AtomicU8, Ordering::*};
use std::sync::{Arc, Mutex, MutexGuard};
use vstd::prelude::*;

const READABLE: u8 = 1;
const WRITABLE: u8 = 2;

verus! {

/// What a socket needs of its reactor, also on another thread or after the reactor is gone.
#[verifier::external_body]
pub struct IoDriver {
  registry: mio::Registry,
  released: Mutex<Released>,
}

}

struct Released {
  resources: Vec<Arc<IoResource>>,
  /// Nothing will poll again.
  closed: bool,
}

#[derive(Default)]
struct Wakers {
  read: Option<Waker>,
  write: Option<Waker>,
}

/// Nothing here runs foreign code under a lock except `Waker::clone`.
fn lock<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
  mutex.lock().unwrap_or_else(|e| e.into_inner())
}

impl IoDriver {
  pub(crate) fn new(poll: &mio::Poll) -> std::io::Result<Arc<Self>> {
    Ok(Arc::new(IoDriver {
      registry: poll.registry().try_clone()?,
      released: Mutex::new(Released { resources: Vec::new(), closed: false }),
    }))
  }

  /// Frees what was released before now. Call it only when no event of an earlier poll is
  /// still to be looked at.
  pub(crate) fn free_released(&self) {
    let resources = std::mem::take(&mut lock(&self.released).resources);
    drop(resources);
  }

  /// As `free_released`, for when there will be no more polls.
  pub(crate) fn close(&self) {
    let mut released = lock(&self.released);
    released.closed = true;
    let resources = std::mem::take(&mut released.resources);
    drop(released);
    drop(resources);
  }
}

verus! {

#[verifier::external_body]
pub struct IoResource {
  id: ResourceId,
  readiness: AtomicU8,
  wakers: Mutex<Wakers>,
  driver: Arc<IoDriver>,
}

impl View for IoResource {
  type V = ResourceIdView;

  uninterp spec fn view(&self) -> ResourceIdView;
}

/// A resource that an event is for.
#[verifier::external_body]
pub struct IoResourcePtr(*const IoResource);

impl View for IoResourcePtr {
  type V = ResourceIdView;

  uninterp spec fn view(&self) -> ResourceIdView;
}

impl IoResource {
  #[verifier::external_body]
  #[inline]
  pub fn id(&self) -> (result: ResourceId)
    ensures result@ == self@,
  {
    self.id
  }
}

impl IoResourcePtr {
  // No `ensures`: that this is the waker that `set_waker` stored is still to prove.
  /// Notes that the resource is ready, and returns whom to wake.
  #[verifier::external_body]
  pub(crate) fn mark_ready(&self, mode: IoMode) -> Option<Waker> {
    // SAFETY: this came with an event of the last poll, so the resource was registered then.
    // The registration's reference goes at the earliest in `free_released`, at the next poll.
    let resource = unsafe { &*self.0 };
    let bit = match mode { IoMode::Readable => READABLE, IoMode::Writable => WRITABLE };
    resource.readiness.fetch_or(bit, AcqRel);
    let wakers = lock(&resource.wakers);
    match mode { IoMode::Readable => wakers.read.clone(), IoMode::Writable => wakers.write.clone() }
  }
}

}

impl IoResourcePtr {
  pub(crate) fn from_token(token: mio::Token) -> Self {
    IoResourcePtr(std::ptr::with_exposed_provenance(token.0))
  }
}

impl IoResource {
  pub(crate) fn new(id: ResourceId, driver: Arc<IoDriver>) -> Arc<Self> {
    Arc::new(IoResource {
      id,
      // Assume ready: the first attempt finds out.
      readiness: AtomicU8::new(READABLE | WRITABLE),
      wakers: Mutex::default(),
      driver,
    })
  }

  pub(crate) fn driver(&self) -> &Arc<IoDriver> {
    &self.driver
  }

  pub(crate) fn register(self: &Arc<Self>, source: &mut Source, interest: Interest) -> IoResult<()> {
    let registration = Arc::into_raw(self.clone());
    let token = mio::Token(registration.expose_provenance());
    match self.driver.registry.register(source.inner, token, interest_to_mio(interest)) {
      Ok(()) => IoResult::Ok(()),
      Err(e) => {
        // SAFETY: from `into_raw` just above, and the OS did not take it.
        drop(unsafe { Arc::from_raw(registration) });
        IoResult::Err(IoError { inner: e })
      }
    }
  }

  /// # Safety
  ///
  /// `source` must be what this resource was registered with, and this must be called at most
  /// once: it gives up the registration's reference.
  pub(crate) unsafe fn deregister(self: &Arc<Self>, source: &mut Source) -> IoResult<()> {
    let wakers = std::mem::take(&mut *lock(&self.wakers));
    drop(wakers);
    if let Err(e) = self.driver.registry.deregister(source.inner) {
      // The OS may still know the address, so the registration keeps its reference for good.
      return IoResult::Err(IoError { inner: e });
    }
    // SAFETY: `register` made this reference, and the caller promises that it is still there.
    let registration = unsafe { Arc::from_raw(Arc::as_ptr(self)) };
    let mut released = lock(&self.driver.released);
    if !released.closed {
      // The events of the last poll may still name it.
      released.resources.push(registration);
    } else {
      drop(released);
      drop(registration);
    }
    IoResult::Ok(())
  }

  pub(crate) fn set_waker(&self, interest: Interest, waker: Waker) {
    let write = interest.writable.then(|| waker.clone());
    let read = interest.readable.then_some(waker);
    let mut wakers = lock(&self.wakers);
    // The old wakers, if any, are dropped after the lock.
    let _old_read = read.and_then(|w| wakers.read.replace(w));
    let _old_write = write.and_then(|w| wakers.write.replace(w));
    drop(wakers);
  }

  #[inline]
  pub fn is_readable(&self) -> bool {
    self.readiness.load(Acquire) & READABLE != 0
  }

  #[inline]
  pub fn is_writable(&self) -> bool {
    self.readiness.load(Acquire) & WRITABLE != 0
  }

  #[inline]
  pub fn clear_readable(&self) {
    self.readiness.fetch_and(!READABLE, AcqRel);
  }

  #[inline]
  pub fn clear_writable(&self) {
    self.readiness.fetch_and(!WRITABLE, AcqRel);
  }
}

#[cfg(test)]
mod tests {
  use super::*;
  use crate::reactor::enter::ReactorGuard;
  use std::cell::RefCell;
  use std::rc::Rc;
  use crate::types::Duration;
  use crate::{Reactor, ReactorHandle};
  use mio::net::UnixStream;
  use std::io::Write;
  use std::sync::atomic::AtomicUsize;

  struct CountWakes(AtomicUsize);

  impl std::task::Wake for CountWakes {
    fn wake(self: Arc<Self>) {
      self.0.fetch_add(1, SeqCst);
    }
  }

  fn reactor() -> Rc<RefCell<Reactor>> {
    match Reactor::new() {
      IoResult::Ok((reactor, _)) => Rc::new(RefCell::new(reactor)),
      IoResult::Err(e) => panic!("{e:?}"),
    }
  }

  fn register(socket: &mut UnixStream) -> Arc<IoResource> {
    match ReactorHandle::new().register_io_resource(&mut Source::new(socket), Interest::READABLE) {
      IoResult::Ok(resource) => resource,
      IoResult::Err(e) => panic!("{e:?}"),
    }
  }

  fn deregister(resource: &Arc<IoResource>, socket: &mut UnixStream) {
    let result = unsafe {
      ReactorHandle::new().deregister_io_resource(resource, &mut Source::new(socket))
    };
    assert!(matches!(result, IoResult::Ok(())));
  }

  #[test]
  fn an_event_wakes_and_marks_ready() {
    let reactor = reactor();
    let _guard = ReactorGuard::new(&reactor);
    let (mut a, mut b) = UnixStream::pair().unwrap();
    let resource = register(&mut a);
    resource.clear_readable();
    let wakes = Arc::new(CountWakes(AtomicUsize::new(0)));
    let waker = Waker::from_std(wakes.clone().into());
    ReactorHandle::new().set_waker(&resource, Interest::READABLE, waker);
    b.write_all(b"x").unwrap();
    reactor.borrow_mut().park(Some(Duration::from_millis(1000)));
    assert_eq!(wakes.0.load(SeqCst), 1);
    assert!(resource.is_readable());
    let _guard = ReactorGuard::new(&reactor);
    deregister(&resource, &mut a);
    assert_eq!(Arc::strong_count(&wakes), 1);
  }

  /// Both sockets are ready in one poll, and the first wake deregisters both.
  #[test]
  fn an_event_may_come_after_deregistering() {
    struct DeregisterAll(Mutex<Vec<(Arc<IoResource>, UnixStream)>>);

    impl std::task::Wake for DeregisterAll {
      fn wake(self: Arc<Self>) {
        for (resource, mut socket) in std::mem::take(&mut *lock(&self.0)) {
          let result = unsafe { resource.deregister(&mut Source::new(&mut socket)) };
          assert!(matches!(result, IoResult::Ok(())));
        }
      }
    }

    let reactor = reactor();
    let guard = ReactorGuard::new(&reactor);
    let all = Arc::new(DeregisterAll(Mutex::default()));
    let mut resources = Vec::new();
    for _ in 0..2 {
      let (mut a, mut b) = UnixStream::pair().unwrap();
      let resource = register(&mut a);
      ReactorHandle::new().set_waker(&resource, Interest::READABLE, Waker::from_std(all.clone().into()));
      b.write_all(b"x").unwrap();
      resources.push((Arc::downgrade(&resource), b));
      lock(&all.0).push((resource, a));
    }
    drop(guard);
    reactor.borrow_mut().park(Some(Duration::from_millis(1000)));
    assert!(lock(&all.0).is_empty());
    assert!(resources.iter().all(|(r, _)| r.strong_count() == 1), "freed before the next poll");
    reactor.borrow_mut().park(Some(Duration::from_millis(0)));
    assert!(resources.iter().all(|(r, _)| r.strong_count() == 0), "not freed by the next poll");
  }

  #[test]
  fn deregistering_after_the_reactor_is_gone_frees() {
    let reactor = reactor();
    let guard = ReactorGuard::new(&reactor);
    let (mut a, _b) = UnixStream::pair().unwrap();
    let resource = register(&mut a);
    let weak = Arc::downgrade(&resource);
    drop(guard);
    drop(reactor);
    deregister(&resource, &mut a);
    drop(resource);
    assert_eq!(weak.strong_count(), 0);
  }

  #[test]
  fn deregistering_on_another_thread_frees_at_the_next_poll() {
    let reactor = reactor();
    let guard = ReactorGuard::new(&reactor);
    let (mut a, mut b) = UnixStream::pair().unwrap();
    let resource = register(&mut a);
    b.write_all(b"x").unwrap();
    let weak = Arc::downgrade(&resource);
    drop(guard);
    std::thread::spawn(move || deregister(&resource, &mut a)).join().unwrap();
    assert_eq!(weak.strong_count(), 1);
    reactor.borrow_mut().park(Some(Duration::from_millis(0)));
    assert_eq!(weak.strong_count(), 0);
  }

  #[test]
  fn a_failed_registration_frees() {
    let reactor = reactor();
    let _guard = ReactorGuard::new(&reactor);
    let (mut a, _b) = UnixStream::pair().unwrap();
    let resource = register(&mut a);
    let again = ReactorHandle::new()
      .register_io_resource(&mut Source::new(&mut a), Interest::READABLE);
    assert!(matches!(again, IoResult::Err(_)));
    deregister(&resource, &mut a);
  }
}
