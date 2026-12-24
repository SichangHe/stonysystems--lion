//! One I/O resource: a single reference-counted allocation, held by the socket and, while the
//! OS knows the socket, by the registration.

use crate::io_driver::IoDriver;
use crate::lock::{Invariant, Lock};
use crate::spec::types::{ResourceIdView, WakerView};
use crate::types::{Interest, IoEvent, IoMode, ResourceId, Waker};
use std::sync::atomic::AtomicUsize;
use std::sync::Arc;
use vstd::atomic::{AtomicCellId, PAtomicU8, PermissionU8};
use vstd::invariant::{AtomicInvariant, InvariantPredicate};
use vstd::open_atomic_invariant;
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

impl WakersView {
  pub open spec fn of(self, mode: IoMode) -> Option<WakerView> {
    match mode { IoMode::Readable => self.read, IoMode::Writable => self.write }
  }
}

pub open spec fn waker_view(waker: Option<Waker>) -> Option<WakerView> {
  match waker { Some(w) => Some(w@), None => None }
}

impl Wakers {
  fn of(&self, mode: IoMode) -> (r: Option<Waker>)
    ensures waker_view(r) == self@.of(mode),
  {
    match mode { IoMode::Readable => self.read.clone(), IoMode::Writable => self.write.clone() }
  }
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

struct Held {
  /// Only the reactor can change these: it has the other half of `half`, and its log has them.
  wakers: Wakers,
  half: Tracked<GhostVar<WakersView>>,
  /// Set where the reactor is not at hand, as on another thread. Its log does not have them.
  elsewhere: Wakers,
}

impl Invariant for Held {
  type Constant = Loc;

  closed spec fn inv(self, constant: Loc) -> bool {
    self.half@.id() == constant && self.half@@ == self.wakers@
  }
}

struct BitsInv;

impl InvariantPredicate<AtomicCellId, PermissionU8> for BitsInv {
  closed spec fn inv(readiness: AtomicCellId, bits: PermissionU8) -> bool {
    bits@.patomic == readiness
  }
}

/// The bits that an event sets.
spec fn bits_of(event: IoEvent) -> u8 {
  match (event.mode, event.closed()) {
    (IoMode::Readable, false) => READABLE,
    (IoMode::Readable, true) => READABLE | READ_CLOSED,
    (IoMode::Writable, false) => WRITABLE,
    (IoMode::Writable, true) => WRITABLE | WRITE_CLOSED,
  }
}

/// Shows that the event's resource had the bits of the event set at some moment. Any thread may
/// have cleared them since.
pub tracked struct Marked {
  ghost event: IoEvent,
  ghost elsewhere: Option<WakerView>,
}

impl Marked {
  pub closed spec fn event(self) -> IoEvent {
    self.event
  }

  /// The waker for this event that was set elsewhere, once the bits were set.
  pub closed spec fn elsewhere(self) -> Option<WakerView> {
    self.elsewhere
  }

  proof fn found(tracked self, held: Held) -> (tracked r: Self)
    ensures
      r.event() == self.event(),
      r.elsewhere() == held.elsewhere@.of(self.event().mode),
  {
    Marked { event: self.event, elsewhere: held.elsewhere@.of(self.event.mode) }
  }

  proof fn new(event: IoEvent, tracked bits: &PermissionU8) -> (tracked r: Self)
    requires
      bits@.patomic == event.resource.resource().readiness.id(),
      bits@.value & bits_of(event) == bits_of(event),
    ensures r.event() == event,
  {
    Marked { event, elsewhere: None }
  }
}

pub struct IoResource {
  id: ResourceId,
  readiness: PAtomicU8,
  /// Any thread may change the bits at any time.
  bits: Tracked<AtomicInvariant<AtomicCellId, PermissionU8, BitsInv>>,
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
  #[verifier::type_invariant]
  spec fn wf(self) -> bool {
    self.bits@.constant() == self.readiness.id()
  }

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
    let held = Held { wakers: Wakers { read: None, write: None }, half: Tracked(half), elsewhere: Wakers { read: None, write: None } };
    // Assume ready: the first attempt finds out.
    let (readiness, Tracked(bits)) = PAtomicU8::new(READABLE | WRITABLE);
    let resource = IoResource {
      id,
      bits: Tracked(AtomicInvariant::new(readiness.id(), bits, 0)),
      readiness,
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

  /// Notes that the resource is ready, for good if this side is closed, and returns whom to wake:
  /// the waker that the reactor set, and the one that was set elsewhere.
  pub(crate) fn mark_ready(&self, event: &IoEvent, Tracked(auth): Tracked<&GhostVarAuth<WakersView>>)
    -> (r: (Option<Waker>, Option<Waker>, Tracked<Marked>))
    requires
      event.resource.resource() == *self,
      auth.id() == self.wakers_id(),
    ensures
      waker_view(r.0) == auth@.of(event.mode),
      waker_view(r.1) == r.2@.elsewhere(),
      r.2@.event() == *event,
  {
    proof { use_type_invariant(self); }
    let mode = event.mode;
    let closed = match mode {
      IoMode::Readable => event.read_closed,
      IoMode::Writable => event.write_closed,
    };
    let set = match (mode, closed) {
      (IoMode::Readable, false) => READABLE,
      (IoMode::Readable, true) => READABLE | READ_CLOSED,
      (IoMode::Writable, false) => WRITABLE,
      (IoMode::Writable, true) => WRITABLE | WRITE_CLOSED,
    };
    let tracked mut marked = None;
    open_atomic_invariant!(self.bits.borrow() => bits => {
      let before = self.readiness.fetch_or(Tracked(&mut bits), set);
      proof {
        assert((before | set) & set == set) by (bit_vector);
        marked = Some(Marked::new(*event, &bits));
      }
    });
    let locked = self.wakers.lock();
    let held = locked.get();
    proof { auth.agree(held.half.borrow()); }
    let tracked marked = marked.tracked_unwrap().found(*held);
    (held.wakers.of(mode), held.elsewhere.of(mode), Tracked(marked))
  }

  /// As `set_waker`, where the reactor is not at hand: on another thread, inside another runtime,
  /// or during a park. Returns the wakers that this one replaces.
  pub(crate) fn set_waker_elsewhere(&self, interest: Interest, waker: Waker) -> (old_wakers: Wakers) {
    let mut write = if interest.writable { Some(waker.clone()) } else { None };
    let mut read = if interest.readable { Some(waker) } else { None };
    let (mut held, taken) = self.wakers.lock().take();
    if interest.readable {
      std::mem::swap(&mut held.elsewhere.read, &mut read);
    }
    if interest.writable {
      std::mem::swap(&mut held.elsewhere.write, &mut write);
    }
    taken.put(held);
    Wakers { read, write }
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
    let (mut held, taken) = self.wakers.lock().take();
    proof { auth.agree(held.half.borrow()); }
    if interest.readable {
      std::mem::swap(&mut held.wakers.read, &mut read);
    }
    if interest.writable {
      std::mem::swap(&mut held.wakers.write, &mut write);
    }
    proof { auth.update(held.half.borrow_mut(), held.wakers@); }
    taken.put(held);
    Wakers { read, write }
  }

  /// The next attempt finds out. For a caller that cleared the readiness but cannot wait, as an event
  /// may have come before it did so.
  pub(crate) fn assume_ready(&self, interest: Interest) {
    proof { use_type_invariant(self); }
    let set = match (interest.readable, interest.writable) {
      (true, true) => READABLE | WRITABLE,
      (true, false) => READABLE,
      (false, true) => WRITABLE,
      (false, false) => 0,
    };
    open_atomic_invariant!(self.bits.borrow() => bits => { self.readiness.fetch_or(Tracked(&mut bits), set); });
  }

  pub(crate) fn clear_wakers(&self, Tracked(auth): Tracked<&mut GhostVarAuth<WakersView>>)
    -> (old_wakers: Wakers)
    requires old(auth).id() == self.wakers_id(),
    ensures
      final(auth).id() == old(auth).id(),
      final(auth)@ == (WakersView { read: None, write: None }),
  {
    let (mut held, taken) = self.wakers.lock().take();
    let mut wakers = Wakers { read: None, write: None };
    std::mem::swap(&mut held.wakers, &mut wakers);
    proof { auth.update(held.half.borrow_mut(), held.wakers@); }
    taken.put(held);
    wakers
  }

  #[inline]
  fn readiness(&self) -> u8 {
    proof { use_type_invariant(self); }
    let r;
    open_atomic_invariant!(self.bits.borrow() => bits => { r = self.readiness.load(Tracked(&bits)); });
    r
  }

  #[inline]
  fn clear(&self, bit: u8) {
    proof { use_type_invariant(self); }
    open_atomic_invariant!(self.bits.borrow() => bits => { self.readiness.fetch_and(Tracked(&mut bits), !bit); });
  }

  #[inline]
  pub fn is_readable(&self) -> bool {
    self.readiness() & (READABLE | READ_CLOSED) != 0
  }

  #[inline]
  pub fn is_writable(&self) -> bool {
    self.readiness() & (WRITABLE | WRITE_CLOSED) != 0
  }

  #[inline]
  pub fn clear_readable(&self) {
    self.clear(READABLE)
  }

  #[inline]
  pub fn clear_writable(&self) {
    self.clear(WRITABLE)
  }
}

}

#[cfg(test)]
mod tests {
  use super::*;
  use crate::reactor::enter::ReactorGuard;
  use std::cell::RefCell;
  use std::rc::Rc;
  use crate::types::{Duration, IoResult, Source};
  use crate::{Reactor, ReactorHandle};
  use mio::net::UnixStream;
  use std::io::Write;
  use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};
  use std::sync::{Mutex, Weak};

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
    let result = ReactorHandle::new().deregister_io_resource(resource, &mut Source::new(socket));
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
    ReactorHandle::new().set_waker(&resource, Interest::READABLE, waker).unwrap();
    b.write_all(b"x").unwrap();
    reactor.borrow_mut().park(Some(Duration::from_millis(1000)));
    assert_eq!(wakes.0.load(SeqCst), 1);
    assert!(resource.is_readable());
    let _guard = ReactorGuard::new(&reactor);
    deregister(&resource, &mut a);
    assert_eq!(Arc::strong_count(&wakes), 1);
  }

  #[test]
  fn an_event_also_wakes_who_waits_on_another_thread() {
    let reactor = reactor();
    let _guard = ReactorGuard::new(&reactor);
    let (mut a, mut b) = UnixStream::pair().unwrap();
    let resource = register(&mut a);
    let [here, there] = [(); 2].map(|_| Arc::new(CountWakes(AtomicUsize::new(0))));
    ReactorHandle::new().set_waker(&resource, Interest::READABLE, Waker::from_std(here.clone().into())).unwrap();
    let waker = Waker::from_std(there.clone().into());
    std::thread::scope(|scope| {
      scope.spawn(|| resource.set_waker_elsewhere(Interest::READABLE, waker));
    });
    b.write_all(b"x").unwrap();
    reactor.borrow_mut().park(Some(Duration::from_millis(1000)));
    assert_eq!([here, there].map(|wakes| wakes.0.load(SeqCst)), [1, 1]);
    deregister(&resource, &mut a);
  }

  /// Both sockets are ready in one poll, and the first wake deregisters both.
  #[test]
  fn an_event_may_come_after_deregistering() {
    struct DeregisterAll(Mutex<Vec<(Arc<IoResource>, UnixStream)>>);

    impl std::task::Wake for DeregisterAll {
      fn wake(self: Arc<Self>) {
        for (resource, mut socket) in std::mem::take(&mut *self.0.lock().unwrap()) {
          let result = resource.driver().deregister(&resource, &mut Source::new(&mut socket));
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
      ReactorHandle::new().set_waker(&resource, Interest::READABLE, Waker::from_std(all.clone().into())).unwrap();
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
    let wakes = Arc::new(CountWakes(AtomicUsize::new(0)));
    let waker = Waker::from_std(wakes.clone().into());
    ReactorHandle::new().set_waker(&resource, Interest::READABLE, waker).unwrap();
    let weak = Arc::downgrade(&resource);
    drop(guard);
    std::thread::spawn(move || deregister(&resource, &mut a)).join().unwrap();
    assert_eq!(weak.strong_count(), 1);
    assert_eq!(Arc::strong_count(&wakes), 2);
    reactor.borrow_mut().park(Some(Duration::from_millis(0)));
    assert_eq!(weak.strong_count(), 0);
    assert_eq!(Arc::strong_count(&wakes), 1);
  }

  /// As if a program closed the descriptor of `a` too early, `b` got its number, and a copy kept
  /// `a` open. Returns the other end of `a`, and `b` with its other end.
  fn free_but_leave_known_to_the_os(reactor: &RefCell<Reactor>)
    -> (Weak<IoResource>, UnixStream, UnixStream, [UnixStream; 2]) {
    let ((mut a, a_peer), (mut b, b_peer)) = (UnixStream::pair().unwrap(), UnixStream::pair().unwrap());
    let (resource, _other) = (register(&mut a), register(&mut b));
    let weak = Arc::downgrade(&resource);
    assert!(matches!(resource.driver().deregister(&resource, &mut Source::new(&mut b)), IoResult::Ok(())));
    drop(resource);
    reactor.borrow_mut().park(Some(Duration::from_millis(0)));
    assert_eq!(weak.strong_count(), 0);
    (weak, a_peer, a, [b, b_peer])
  }

  #[test]
  fn an_event_of_a_freed_resource_is_ignored() {
    let reactor = reactor();
    let _guard = ReactorGuard::new(&reactor);
    let (weak, mut a_peer, _a, _b) = free_but_leave_known_to_the_os(&reactor);
    // It would keep the memory.
    drop(weak);
    a_peer.write_all(b"x").unwrap();
    reactor.borrow_mut().park(Some(Duration::from_millis(1000)));
  }

  /// The same mistake, and then new sockets get the freed memory.
  #[test]
  fn an_event_of_a_freed_resource_reaches_no_new_one() {
    let reactor = reactor();
    let _guard = ReactorGuard::new(&reactor);
    let (weak, a_peer, _a, _b) = free_but_leave_known_to_the_os(&reactor);
    let freed = weak.as_ptr().addr();
    drop(weak);
    let new: Vec<_> = (0..64)
      .map(|_| {
        let mut pair = UnixStream::pair().unwrap();
        (register(&mut pair.0), pair)
      })
      .collect();
    // The allocator decides whether one gets the freed address. Miri's often does not.
    if !cfg!(miri) {
      assert!(new.iter().any(|(resource, _)| Arc::as_ptr(resource).addr() == freed), "tests nothing");
    }
    // The first events of the new sockets: they can be written to.
    reactor.borrow_mut().park(Some(Duration::from_millis(1000)));
    new.iter().for_each(|(resource, _)| resource.clear_readable());
    drop(a_peer);
    reactor.borrow_mut().park(Some(Duration::from_millis(1000)));
    assert!(new.iter().all(|(resource, _)| !resource.is_readable()));
  }

  /// The OS may still send events for the resource then.
  #[test]
  fn after_a_failed_deregistration_the_memory_stays_as_long_as_the_reactor() {
    let reactor = reactor();
    let guard = ReactorGuard::new(&reactor);
    let (mut a, mut never_registered) = UnixStream::pair().unwrap();
    let resource = register(&mut a);
    let result = resource.driver().deregister(&resource, &mut Source::new(&mut never_registered));
    assert!(matches!(result, IoResult::Err(_)));
    let weak = Arc::downgrade(&resource);
    drop(resource);
    reactor.borrow_mut().park(Some(Duration::from_millis(0)));
    assert_eq!(weak.strong_count(), 1);
    drop((guard, reactor));
    assert_eq!(weak.strong_count(), 0);
  }

  /// The last event of a stream may come with its last data.
  #[test]
  fn a_closed_side_stays_ready() {
    let reactor = reactor();
    let _guard = ReactorGuard::new(&reactor);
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
    let _guard = ReactorGuard::new(&reactor);
    let (mut a, _b) = UnixStream::pair().unwrap();
    let resource = register(&mut a);
    let again = ReactorHandle::new()
      .register_io_resource(&mut Source::new(&mut a), Interest::READABLE);
    assert!(matches!(again, IoResult::Err(_)));
    deregister(&resource, &mut a);
  }
}
