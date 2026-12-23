//! One I/O resource: a single reference-counted allocation, held by the socket and, while the
//! OS knows the socket, by the registration.

use crate::io_driver::IoDriver;
use crate::lock::{Invariant, Lock};
use crate::spec::types::{ResourceIdView, WakerView};
use crate::types::{Interest, IoMode, ResourceId, Waker};
use std::sync::atomic::{AtomicU8, Ordering};
use std::sync::Arc;
use vstd::open_local_invariant;
use vstd::prelude::*;
use vstd::resource::ghost_var::{GhostVar, GhostVarAuth};
use vstd::resource::Loc;

verus! {

const READABLE: u8 = 1;
const WRITABLE: u8 = 2;
/// The other side sends no more, or takes no more. Then no event comes again, so these stay.
const READ_CLOSED: u8 = 4;
const WRITE_CLOSED: u8 = 8;

pub struct Wakers {
  pub read: Option<Waker>,
  pub write: Option<Waker>,
}

pub ghost struct WakersView {
  pub read: Option<WakerView>,
  pub write: Option<WakerView>,
}

impl View for Wakers {
  type V = WakersView;

  open spec fn view(&self) -> WakersView {
    WakersView {
      read: match self.read { Some(w) => Some(w@), None => None },
      write: match self.write { Some(w) => Some(w@), None => None },
    }
  }
}

/// Only the reactor can change the wakers: it has the other half of `half`.
struct Held {
  wakers: Wakers,
  half: Tracked<GhostVar<WakersView>>,
}

impl Invariant for Held {
  type Constant = Loc;

  closed spec fn inv(self, constant: Loc) -> bool {
    self.half@.id() == constant && self.half@@ == self.wakers@
  }
}

pub struct IoResource {
  id: ResourceId,
  readiness: AtomicU8,
  /// Locked because the socket can be dropped or used on another thread.
  wakers: Lock<Held>,
  driver: Arc<IoDriver>,
}

impl View for IoResource {
  type V = ResourceIdView;

  closed spec fn view(&self) -> ResourceIdView {
    self.id@
  }
}

impl IoResource {
  pub closed spec fn wakers_id(&self) -> Loc {
    self.wakers.constant()
  }

  pub(crate) fn new(id: ResourceId, driver: Arc<IoDriver>)
    -> (r: (Arc<Self>, Tracked<GhostVarAuth<WakersView>>))
    ensures
      r.0@ == id@,
      r.1@.id() == r.0.wakers_id(),
      r.1@@ == (WakersView { read: None, write: None }),
  {
    let tracked (auth, half) = GhostVarAuth::new(WakersView { read: None, write: None });
    let held = Held { wakers: Wakers { read: None, write: None }, half: Tracked(half) };
    let resource = IoResource {
      id,
      // Assume ready: the first attempt finds out.
      readiness: AtomicU8::new(READABLE | WRITABLE),
      wakers: Lock::new(held, Ghost(auth.id())),
      driver,
    };
    (Arc::new(resource), Tracked(auth))
  }

  #[inline]
  pub fn id(&self) -> (result: ResourceId)
    ensures result@ == self@,
  {
    self.id
  }

  pub(crate) fn driver(&self) -> &Arc<IoDriver> {
    &self.driver
  }

  /// Notes that the resource is ready, for good if this side is closed, and returns whom to wake.
  pub(crate) fn mark_ready(&self, mode: IoMode, closed: bool, Tracked(auth): Tracked<&GhostVarAuth<WakersView>>)
    -> (r: Option<Waker>)
    requires auth.id() == self.wakers_id(),
    ensures
      match mode { IoMode::Readable => auth@.read, IoMode::Writable => auth@.write }
        == match r { Some(w) => Some(w@), None => None },
  {
    let bits = match (mode, closed) {
      (IoMode::Readable, false) => READABLE,
      (IoMode::Readable, true) => READABLE | READ_CLOSED,
      (IoMode::Writable, false) => WRITABLE,
      (IoMode::Writable, true) => WRITABLE | WRITE_CLOSED,
    };
    self.readiness.fetch_or(bits, Ordering::AcqRel);
    let locked = self.wakers.lock();
    let held = locked.get();
    proof { auth.agree(held.half.borrow()); }
    let waker = match mode { IoMode::Readable => &held.wakers.read, IoMode::Writable => &held.wakers.write };
    match waker {
      Some(w) => Some(w.clone()),
      None => None,
    }
  }

  /// Returns the wakers that this one replaces.
  pub(crate) fn set_waker(
    &self,
    interest: Interest,
    waker: Waker,
    Tracked(auth): Tracked<&mut GhostVarAuth<WakersView>>,
  ) -> (old_wakers: Wakers)
    requires old(auth).id() == self.wakers_id(),
    ensures
      final(auth).id() == old(auth).id(),
      final(auth)@.read == if interest.readable { Some(waker@) } else { old(auth)@.read },
      final(auth)@.write == if interest.writable { Some(waker@) } else { old(auth)@.write },
  {
    let mut write = if interest.writable { Some(waker.clone()) } else { None };
    let mut read = if interest.readable { Some(waker) } else { None };
    let mut locked = self.wakers.lock();
    let (cell, Tracked(inv)) = locked.open();
    open_local_invariant!(inv => perm => {
      let held = cell.borrow_mut(Tracked(&mut perm));
      proof { auth.agree(held.half.borrow()); }
      if interest.readable {
        std::mem::swap(&mut held.wakers.read, &mut read);
      }
      if interest.writable {
        std::mem::swap(&mut held.wakers.write, &mut write);
      }
      proof { auth.update(held.half.borrow_mut(), held.wakers@); }
    });
    Wakers { read, write }
  }

  pub(crate) fn clear_wakers(&self, Tracked(auth): Tracked<&mut GhostVarAuth<WakersView>>)
    -> (old_wakers: Wakers)
    requires old(auth).id() == self.wakers_id(),
    ensures
      final(auth).id() == old(auth).id(),
      final(auth)@ == (WakersView { read: None, write: None }),
  {
    let mut wakers = Wakers { read: None, write: None };
    let mut locked = self.wakers.lock();
    let (cell, Tracked(inv)) = locked.open();
    open_local_invariant!(inv => perm => {
      let held = cell.borrow_mut(Tracked(&mut perm));
      std::mem::swap(&mut held.wakers, &mut wakers);
      proof { auth.update(held.half.borrow_mut(), held.wakers@); }
    });
    wakers
  }

  #[inline]
  pub fn is_readable(&self) -> bool {
    self.readiness.load(Ordering::Acquire) & (READABLE | READ_CLOSED) != 0
  }

  #[inline]
  pub fn is_writable(&self) -> bool {
    self.readiness.load(Ordering::Acquire) & (WRITABLE | WRITE_CLOSED) != 0
  }

  pub fn is_read_closed(&self) -> bool {
    self.readiness.load(Ordering::Acquire) & READ_CLOSED != 0
  }

  pub fn is_write_closed(&self) -> bool {
    self.readiness.load(Ordering::Acquire) & WRITE_CLOSED != 0
  }

  #[inline]
  pub fn clear_readable(&self) {
    self.readiness.fetch_and(!READABLE, Ordering::AcqRel);
  }

  #[inline]
  pub fn clear_writable(&self) {
    self.readiness.fetch_and(!WRITABLE, Ordering::AcqRel);
  }
}

}

#[cfg(test)]
mod tests {
  use super::*;
  use crate::ReactorGuard;
  use std::cell::RefCell;
  use std::rc::Rc;
  use crate::types::{Duration, IoResult, Source};
  use crate::{Reactor, ReactorHandle};
  use mio::net::UnixStream;
  use std::io::Write;
  use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};
  use std::sync::Mutex;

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
    let _guard = ReactorGuard::new(Some(reactor.clone()));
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
    deregister(&resource, &mut a);
    assert_eq!(Arc::strong_count(&wakes), 1);
  }

  /// Both sockets are ready in one poll, and the first wake deregisters both.
  #[test]
  fn an_event_may_come_after_deregistering() {
    struct DeregisterAll(Mutex<Vec<(Arc<IoResource>, UnixStream)>>);

    impl std::task::Wake for DeregisterAll {
      fn wake(self: Arc<Self>) {
        for (resource, mut socket) in std::mem::take(&mut *self.0.lock().unwrap()) {
          let result = unsafe {
            resource.driver().deregister(&resource, &mut Source::new(&mut socket))
          };
          assert!(matches!(result, IoResult::Ok(())));
        }
      }
    }

    let reactor = reactor();
    let guard = ReactorGuard::new(Some(reactor.clone()));
    let all = Arc::new(DeregisterAll(Mutex::default()));
    let mut resources = Vec::new();
    for _ in 0..2 {
      let (mut a, mut b) = UnixStream::pair().unwrap();
      let resource = register(&mut a);
      ReactorHandle::new().set_waker(&resource, Interest::READABLE, Waker::from_std(all.clone().into()));
      b.write_all(b"x").unwrap();
      resources.push((Arc::downgrade(&resource), b));
      all.0.lock().unwrap().push((resource, a));
    }
    drop(guard);
    reactor.borrow_mut().park(Some(Duration::from_millis(1000)));
    assert!(all.0.lock().unwrap().is_empty());
    assert!(resources.iter().all(|(r, _)| r.strong_count() == 1), "freed before the next poll");
    reactor.borrow_mut().park(Some(Duration::from_millis(0)));
    assert!(resources.iter().all(|(r, _)| r.strong_count() == 0), "not freed by the next poll");
  }

  #[test]
  fn deregistering_after_the_reactor_is_gone_frees() {
    let reactor = reactor();
    let guard = ReactorGuard::new(Some(reactor.clone()));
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
    let guard = ReactorGuard::new(Some(reactor.clone()));
    let (mut a, mut b) = UnixStream::pair().unwrap();
    let resource = register(&mut a);
    b.write_all(b"x").unwrap();
    let wakes = Arc::new(CountWakes(AtomicUsize::new(0)));
    let waker = Waker::from_std(wakes.clone().into());
    ReactorHandle::new().set_waker(&resource, Interest::READABLE, waker);
    let weak = Arc::downgrade(&resource);
    drop(guard);
    std::thread::spawn(move || deregister(&resource, &mut a)).join().unwrap();
    assert_eq!(weak.strong_count(), 1);
    assert_eq!(Arc::strong_count(&wakes), 2);
    reactor.borrow_mut().park(Some(Duration::from_millis(0)));
    assert_eq!(weak.strong_count(), 0);
    assert_eq!(Arc::strong_count(&wakes), 1);
  }

  /// The last event of a stream may come with its last data.
  #[test]
  fn a_closed_side_stays_ready() {
    let reactor = reactor();
    let _guard = ReactorGuard::new(Some(reactor.clone()));
    let (mut a, mut b) = UnixStream::pair().unwrap();
    let resource = register(&mut a);
    b.write_all(b"x").unwrap();
    reactor.borrow_mut().park(Some(Duration::from_millis(1000)));
    resource.clear_readable();
    assert!(!resource.is_readable());
    b.write_all(b"x").unwrap();
    drop(b);
    reactor.borrow_mut().park(Some(Duration::from_millis(1000)));
    resource.clear_readable();
    assert!(resource.is_readable());
    deregister(&resource, &mut a);
  }

  #[test]
  fn a_failed_registration_frees() {
    let reactor = reactor();
    let _guard = ReactorGuard::new(Some(reactor.clone()));
    let (mut a, _b) = UnixStream::pair().unwrap();
    let resource = register(&mut a);
    let again = ReactorHandle::new()
      .register_io_resource(&mut Source::new(&mut a), Interest::READABLE);
    assert!(matches!(again, IoResult::Err(_)));
    deregister(&resource, &mut a);
  }
}
