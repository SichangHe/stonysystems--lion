//! One I/O resource: a single reference-counted allocation, held by the socket and, while the
//! OS knows the socket, by the registration.

use crate::io_driver::IoDriver;
use crate::lock::{Invariant, Lock};
use crate::spec::types::{ResourceIdView, WakerView};
use crate::types::{Interest, IoMode, ResourceId, Waker};
use std::sync::atomic::{AtomicU32, AtomicUsize, Ordering};
use std::sync::Arc;
use vstd::open_local_invariant;
use vstd::prelude::*;
use vstd::resource::ghost_var::{GhostVar, GhostVarAuth};
use vstd::resource::Loc;

verus! {

const READABLE: u32 = 1;
const WRITABLE: u32 = 2;
/// The other side sends no more, or takes no more. Then no event comes again, so these stay.
const READ_CLOSED: u32 = 4;
const WRITE_CLOSED: u32 = 8;
/// The reactor is gone, so no event comes any more.
const ABANDONED: u32 = 16;
/// The rest of the word counts events.
const ONE_EVENT: u32 = 32;

/// What was known of a resource at one time.
#[derive(Clone, Copy)]
pub struct Seen<'a> {
  resource: &'a IoResource,
  word: u32,
}

impl<'a> Seen<'a> {
  pub fn resource(self) -> &'a IoResource {
    self.resource
  }

  #[inline]
  pub fn is_readable(self) -> bool {
    self.word & (READABLE | READ_CLOSED) != 0
  }

  #[inline]
  pub fn is_writable(self) -> bool {
    self.word & (WRITABLE | WRITE_CLOSED) != 0
  }

  pub fn is_read_closed(self) -> bool {
    self.word & READ_CLOSED != 0
  }

  pub fn is_write_closed(self) -> bool {
    self.word & WRITE_CLOSED != 0
  }
}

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
  readiness: AtomicU32,
  /// Locked because the socket can be dropped or used on another thread.
  wakers: Lock<Held>,
  driver: Arc<IoDriver>,
  /// Set when it is registered: what the OS returns with its events. For `IoDriver` only.
  pub(crate) key: AtomicUsize,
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
      readiness: AtomicU32::new(READABLE | WRITABLE),
      wakers: Lock::new(held, Ghost(auth.id())),
      driver,
      key: AtomicUsize::new(0),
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
    // In this order: whoever sees the new count, but not yet the bits, asks the OS after the event
    // came, so it may clear what it saw. The other way round, a `clear` between the two could take
    // the new bits away.
    self.readiness.fetch_add(ONE_EVENT, Ordering::AcqRel);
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

  /// What is known now.
  #[inline]
  pub fn look(&self) -> Seen<'_> {
    Seen { resource: self, word: self.readiness.load(Ordering::Acquire) }
  }
}

}

// A socket may be used on another thread than its reactor's, which marks it ready meanwhile.
impl Seen<'_> {
  /// Notes that the OS had no more to read when it was asked after this look. If there was an event
  /// since the look, that may be news, for which no other event comes, and this does nothing.
  #[inline]
  pub fn clear_readable(self) {
    self.clear(READABLE);
  }

  /// As `clear_readable`.
  #[inline]
  pub fn clear_writable(self) {
    self.clear(WRITABLE);
  }

  #[inline]
  fn clear(self, bit: u32) {
    let mut word = self.word;
    // Fails also if another task just cleared the other bit.
    while let Err(now) = self.resource.readiness.compare_exchange_weak(
      word, word & !bit, Ordering::AcqRel, Ordering::Acquire,
    ) {
      if now / ONE_EVENT != self.word / ONE_EVENT {
        return;
      }
      word = now;
    }
  }

  /// To be called after a waker was stored: wakes it if an event came since this look.
  ///
  /// Such an event may have found no waker, or an earlier one. But `mark_ready` sets the readiness
  /// before it takes the lock. So if it had the lock before the new waker was stored, this sees the
  /// event: the count moved, or, if this look was between the count and the bits, a side that was not
  /// ready is now. A side that was ready then, with the same count, is no news: the OS was asked after
  /// the event. So one that is closed for good wakes nobody again and again.
  pub(crate) fn wake_if_event_since(self, interest: Interest) {
    let now = self.resource.look();
    let moved = now.word / ONE_EVENT != self.word / ONE_EVENT;
    let read = interest.readable && now.is_readable() && (moved || !self.is_readable());
    let write = interest.writable && now.is_writable() && (moved || !self.is_writable());
    if !read && !write {
      return;
    }
    let locked = self.resource.wakers.lock();
    let wakers = &locked.get().wakers;
    let ready = [read.then(|| wakers.read.clone()), write.then(|| wakers.write.clone())];
    drop(locked);
    ready.into_iter().flatten().flatten().for_each(|waker| waker.inner.wake());
  }
}

/// As `Seen`, but it keeps the resource.
pub struct Kept {
  resource: Arc<IoResource>,
  word: u32,
}

impl Kept {
  /// Panics if `seen` is of another resource.
  pub fn new(resource: Arc<IoResource>, seen: Seen<'_>) -> Self {
    assert!(std::ptr::eq(resource.as_ref(), seen.resource), "a look at another resource");
    Kept { resource, word: seen.word }
  }

  pub fn seen(&self) -> Seen<'_> {
    Seen { resource: &self.resource, word: self.word }
  }
}

impl IoResource {
  /// The reactor is gone: wakes who waits, for good.
  pub(crate) fn abandon(&self) {
    // In this order: whoever stores a waker later sees the bit after that.
    self.readiness.fetch_or(ABANDONED, Ordering::AcqRel);
    let locked = self.wakers.lock();
    let Wakers { read, write } = &locked.get().wakers;
    let wakers = [read.clone(), write.clone()];
    drop(locked);
    wakers.into_iter().flatten().for_each(|waker| waker.inner.wake());
  }

  /// Whether nothing will wake a waker of this resource any more. To be asked after one was stored.
  pub fn is_abandoned(&self) -> bool {
    self.look().word & ABANDONED != 0
  }

  /// `Reactor::set_waker` where the resource's reactor is not at hand: on another thread, inside
  /// another runtime, or during a park. Returns the wakers that this one replaces.
  ///
  /// Trusted: the permission to change the wakers is the reactor's, and is made up here. Its log
  /// does not hear of this waker, so its proof that an event wakes the waker set last does not hold
  /// for such a socket. `mark_ready` still returns the waker that is stored.
  pub(crate) fn set_waker_elsewhere(&self, interest: Interest, waker: Waker) -> Wakers {
    self.set_waker(interest, waker, Tracked::assume_new())
  }
}

#[cfg(test)]
mod tests {
  use super::*;
  use crate::ReactorGuard;
  use std::cell::RefCell;
  use std::rc::Rc;
  use crate::types::{Duration, IoResult, Source};
  use crate::{Reactor, ReactorHandle, Registration};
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

  fn register(socket: &UnixStream) -> Registration {
    match ReactorHandle::new().register_io_resource(socket, Interest::READABLE) {
      IoResult::Ok(resource) => resource,
      IoResult::Err(e) => panic!("{e:?}"),
    }
  }

  fn deregister(resource: Registration, socket: &UnixStream) {
    assert!(matches!(resource.deregister(socket), IoResult::Ok(())));
  }

  /// `mark_ready` on another thread is between the count and the bits when the poll looks, and is over
  /// before the poll stores its waker.
  #[test]
  fn a_look_at_half_an_event_loses_nothing() {
    let reactor = reactor();
    let _guard = ReactorGuard::new(Some(reactor.clone()));
    let (a, _b) = UnixStream::pair().unwrap();
    let resource = register(&a);
    resource.look().clear_readable();
    resource.readiness.fetch_add(ONE_EVENT, Ordering::AcqRel);
    let seen = resource.look();
    assert!(!seen.is_readable());
    resource.readiness.fetch_or(READABLE, Ordering::AcqRel);
    let wakes = Arc::new(CountWakes(AtomicUsize::new(0)));
    ReactorHandle::new().set_waker(seen, Interest::READABLE, Waker::from_std(wakes.clone().into()));
    assert_eq!(wakes.0.load(SeqCst), 1);
    deregister(resource, &a);
  }

  #[test]
  fn an_event_wakes_and_marks_ready() {
    let reactor = reactor();
    let _guard = ReactorGuard::new(Some(reactor.clone()));
    let (a, mut b) = UnixStream::pair().unwrap();
    let resource = register(&a);
    resource.look().clear_readable();
    let wakes = Arc::new(CountWakes(AtomicUsize::new(0)));
    let waker = Waker::from_std(wakes.clone().into());
    ReactorHandle::new().set_waker(resource.look(), Interest::READABLE, waker);
    b.write_all(b"x").unwrap();
    reactor.borrow_mut().park(Some(Duration::from_millis(1000)));
    assert_eq!(wakes.0.load(SeqCst), 1);
    assert!(resource.look().is_readable());
    deregister(resource, &a);
    assert_eq!(Arc::strong_count(&wakes), 1);
  }

  /// The event comes after another thread found nothing to read, and before it notes that.
  #[test]
  fn an_event_since_the_last_look_is_not_cleared() {
    let reactor = reactor();
    let _guard = ReactorGuard::new(Some(reactor.clone()));
    let (a, mut b) = UnixStream::pair().unwrap();
    let resource = register(&a);
    let seen = resource.look();
    b.write_all(b"x").unwrap();
    reactor.borrow_mut().park(Some(Duration::from_millis(1000)));
    seen.clear_readable();
    assert!(resource.look().is_readable());
    // One direction does not keep the other from being cleared.
    let seen = resource.look();
    seen.clear_writable();
    seen.clear_readable();
    assert!(!resource.look().is_readable() && !resource.look().is_writable());
    deregister(resource, &a);
  }

  /// The event comes after the other thread found nothing to read, and before its waker is there.
  #[test]
  fn a_waker_set_on_another_thread_after_the_event_is_woken() {
    let reactor = reactor();
    let guard = ReactorGuard::new(Some(reactor.clone()));
    let (a, mut b) = UnixStream::pair().unwrap();
    let resource = register(&a);
    resource.look().clear_readable();
    drop(guard);
    let seen = resource.look();
    b.write_all(b"x").unwrap();
    reactor.borrow_mut().park(Some(Duration::from_millis(1000)));
    let wakes = Arc::new(CountWakes(AtomicUsize::new(0)));
    let waker = Waker::from_std(wakes.clone().into());
    std::thread::scope(|s| {
      s.spawn(|| ReactorHandle::new().set_waker(seen, Interest::READABLE, waker));
    });
    assert_eq!(wakes.0.load(SeqCst), 1);
    let _guard = ReactorGuard::new(Some(reactor.clone()));
    deregister(resource, &a);
  }

  /// Both sockets are ready in one poll, and the first wake deregisters both.
  #[test]
  fn an_event_may_come_after_deregistering() {
    struct DeregisterAll(Mutex<Vec<(Registration, UnixStream)>>);

    impl std::task::Wake for DeregisterAll {
      fn wake(self: Arc<Self>) {
        for (resource, socket) in std::mem::take(&mut *self.0.lock().unwrap()) {
          deregister(resource, &socket);
        }
      }
    }

    let reactor = reactor();
    let guard = ReactorGuard::new(Some(reactor.clone()));
    let all = Arc::new(DeregisterAll(Mutex::default()));
    let mut resources = Vec::new();
    for _ in 0..2 {
      let (a, mut b) = UnixStream::pair().unwrap();
      let resource = register(&a);
      ReactorHandle::new().set_waker(resource.look(), Interest::READABLE, Waker::from_std(all.clone().into()));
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
    let (a, _b) = UnixStream::pair().unwrap();
    let resource = register(&a);
    let weak = Arc::downgrade(&resource);
    drop(guard);
    drop(reactor);
    deregister(resource, &a);
    assert_eq!(weak.strong_count(), 0);
  }

  #[test]
  fn deregistering_on_another_thread_frees_at_the_next_poll() {
    let reactor = reactor();
    let guard = ReactorGuard::new(Some(reactor.clone()));
    let (a, mut b) = UnixStream::pair().unwrap();
    let resource = register(&a);
    b.write_all(b"x").unwrap();
    let wakes = Arc::new(CountWakes(AtomicUsize::new(0)));
    let waker = Waker::from_std(wakes.clone().into());
    ReactorHandle::new().set_waker(resource.look(), Interest::READABLE, waker);
    let weak = Arc::downgrade(&resource);
    drop(guard);
    std::thread::spawn(move || deregister(resource, &a)).join().unwrap();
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
    let (a, mut b) = UnixStream::pair().unwrap();
    let resource = register(&a);
    b.write_all(b"x").unwrap();
    reactor.borrow_mut().park(Some(Duration::from_millis(1000)));
    resource.look().clear_readable();
    assert!(!resource.look().is_readable());
    b.write_all(b"x").unwrap();
    drop(b);
    reactor.borrow_mut().park(Some(Duration::from_millis(1000)));
    resource.look().clear_readable();
    assert!(resource.look().is_readable());
    deregister(resource, &a);
  }

  /// As if a program closed the descriptor of `a` too early, `b` got its number, and a copy kept `a` open.
  #[test]
  fn an_event_of_a_freed_resource_is_ignored() {
    let reactor = reactor();
    let _guard = ReactorGuard::new(Some(reactor.clone()));
    let ((a, mut a_peer), (b, _b_peer)) = (UnixStream::pair().unwrap(), UnixStream::pair().unwrap());
    let (resource, _other) = (register(&a), register(&b));
    let weak = Arc::downgrade(&resource);
    assert!(matches!(resource.driver().deregister(&resource, &mut Source::new(&b)), IoResult::Ok(())));
    drop(resource);
    reactor.borrow_mut().park(Some(Duration::from_millis(0)));
    assert_eq!(weak.strong_count(), 0);
    // It would keep the memory.
    drop(weak);
    a_peer.write_all(b"x").unwrap();
    reactor.borrow_mut().park(Some(Duration::from_millis(1000)));
    assert!(reactor.borrow().saw_events());
  }

  /// The same mistake, and then new sockets get the freed memory.
  #[test]
  fn an_event_of_a_freed_resource_reaches_no_new_one() {
    let reactor = reactor();
    let _guard = ReactorGuard::new(Some(reactor.clone()));
    let ((a, a_peer), (b, _b_peer)) = (UnixStream::pair().unwrap(), UnixStream::pair().unwrap());
    let (resource, _other) = (register(&a), register(&b));
    let freed = Arc::as_ptr(&resource).addr();
    assert!(matches!(resource.driver().deregister(&resource, &mut Source::new(&b)), IoResult::Ok(())));
    drop(resource);
    reactor.borrow_mut().park(Some(Duration::from_millis(0)));
    let new: Vec<_> = (0..64)
      .map(|_| {
        let pair = UnixStream::pair().unwrap();
        (register(&pair.0), pair)
      })
      .collect();
    // The allocator decides whether one gets the freed address. Miri's often does not.
    if !cfg!(miri) {
      assert!(new.iter().any(|(resource, _)| Arc::as_ptr(resource).addr() == freed), "tests nothing");
    }
    // The first events of the new sockets: they can be written to.
    reactor.borrow_mut().park(Some(Duration::from_millis(1000)));
    new.iter().for_each(|(resource, _)| resource.look().clear_readable());
    drop(a_peer);
    reactor.borrow_mut().park(Some(Duration::from_millis(1000)));
    assert!(reactor.borrow().saw_events());
    assert!(new.iter().all(|(resource, _)| !resource.look().is_readable()));
  }

  #[test]
  fn another_source_deregisters_nothing() {
    let reactor = reactor();
    let _guard = ReactorGuard::new(Some(reactor.clone()));
    let (a, mut b) = UnixStream::pair().unwrap();
    let registration = register(&a);
    let resource = registration.clone();
    assert!(matches!(registration.deregister(&b), IoResult::Err(_)));
    resource.look().clear_readable();
    b.write_all(b"x").unwrap();
    let _ = reactor.borrow_mut().park(Some(Duration::from_millis(0)));
    assert!(resource.look().is_readable());
  }

  /// The program closed the descriptor too early, but a copy keeps the socket open, and the OS goes on
  /// sending events for the resource.
  #[test]
  fn after_a_failed_deregistration_the_memory_stays_as_long_as_the_reactor() {
    let reactor = reactor();
    let guard = ReactorGuard::new(Some(reactor.clone()));
    let (a, mut b) = UnixStream::pair().unwrap();
    let _copy = std::os::fd::AsFd::as_fd(&a).try_clone_to_owned().unwrap();
    let registration = register(&a);
    let resource = registration.clone();
    let a = std::mem::ManuallyDrop::new(a);
    // SAFETY: `a` closes nothing any more.
    drop(unsafe { <std::os::fd::OwnedFd as std::os::fd::FromRawFd>::from_raw_fd(std::os::fd::AsRawFd::as_raw_fd(&*a)) });
    assert!(matches!(registration.deregister(&*a), IoResult::Err(_)));
    resource.look().clear_readable();
    let (resource, last_of_ours) = (Arc::downgrade(&resource), resource);
    drop(last_of_ours);
    b.write_all(b"x").unwrap();
    reactor.borrow_mut().park(Some(Duration::from_millis(1000)));
    assert!(resource.upgrade().expect("the OS still knows it").look().is_readable());
    drop((guard, reactor));
    assert!(resource.upgrade().is_none());
  }

  #[test]
  fn a_failed_registration_frees() {
    let reactor = reactor();
    let _guard = ReactorGuard::new(Some(reactor.clone()));
    let (a, _b) = UnixStream::pair().unwrap();
    let resource = register(&a);
    let again = ReactorHandle::new()
      .register_io_resource(&a, Interest::READABLE);
    assert!(matches!(again, IoResult::Err(_)));
    deregister(resource, &a);
  }
}
