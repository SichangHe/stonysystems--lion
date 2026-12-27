//! The record of one socket: a single reference-counted allocation, held by the socket and, while the
//! OS knows the socket, by the `SocketTable`.

use crate::io_driver::IoDriver;
use crate::lock::{Invariant, Lock};
use crate::readiness::*;
use crate::spec::types::{ResourceIdView, WakerView};
use crate::types::{Interest, IoEvent, IoMode, ResourceId, Waker};
use std::sync::atomic::{AtomicBool, AtomicUsize};
use std::sync::Arc;
use vstd::prelude::*;
use vstd::resource::ghost_var::{GhostVar, GhostVarAuth};
use vstd::resource::Loc;

verus! {

/// What was known of a socket at one time.
#[derive(Clone, Copy)]
pub struct Seen<'a> {
  record: &'a SocketRecord,
  word: u32,
}

impl<'a> Seen<'a> {
  pub fn record(self) -> &'a SocketRecord {
    self.record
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
  /// Set by who does not go through the reactor, as on another thread. Its log does not have them.
  elsewhere: Wakers,
}

impl Invariant for Held {
  type Constant = Loc;

  closed spec fn inv(self, constant: Loc) -> bool {
    self.half@.id() == constant && self.half@@ == self.wakers@
  }
}

/// The bits that an event sets.
spec fn bits_of(event: IoEvent) -> u32 {
  match (event.mode, event.closed()) {
    (IoMode::Readable, false) => READABLE,
    (IoMode::Readable, true) => READABLE | READ_CLOSED,
    (IoMode::Writable, false) => WRITABLE,
    (IoMode::Writable, true) => WRITABLE | WRITE_CLOSED,
  }
}

/// Shows that the event's bits, and no others with them, were set in its record, after a count that
/// serves no other event but may be older than this one, and who was found waiting for it afterwards. Any thread may have cleared the bits since.
pub tracked struct Marked {
  ghost event: IoEvent,
  ghost elsewhere: Option<WakerView>,
}

impl Marked {
  pub closed spec fn event(self) -> IoEvent {
    self.event
  }

  /// The waker for this event that was set elsewhere.
  pub closed spec fn elsewhere(self) -> Option<WakerView> {
    self.elsewhere
  }

  /// `held` is what the lock of this record had after the bits were set.
  proof fn new(event: IoEvent, tracked set: BitsSet, held: Held) -> (tracked r: Self)
    requires
      set.of() == event.record_ref.record().readiness.word_id(),
      set.bits() == bits_of(event),
      held.inv(event.record_ref.record().wakers_id()),
    ensures
      r.event() == event,
      r.elsewhere() == held.elsewhere@.of(event.mode),
  {
    Marked { event, elsewhere: held.elsewhere@.of(event.mode) }
  }
}

/// What the reactor and the socket's users know of one socket. Not the socket itself.
pub struct SocketRecord {
  id: ResourceId,
  readiness: Readiness,
  /// Locked because the socket can be dropped or used on another thread.
  wakers: Lock<Held>,
  driver: Arc<IoDriver>,
  /// The socket token: the number that the OS got when the socket was registered, and returns with its events. 0 before that.
  /// For `IoDriver` only.
  pub(crate) socket_token: AtomicUsize,
  /// Whether the driver ever saw TCP urgent data come. For `IoDriver` and `Seen::may_stop_early` only.
  pub(crate) has_urgent: AtomicBool,
}

impl View for SocketRecord {
  type V = ResourceIdView;

  closed spec fn view(&self) -> ResourceIdView {
    self.id@
  }
}

impl SocketRecord {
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
    let record = SocketRecord {
      id,
      // Assume ready: the first attempt finds out.
      readiness: Readiness::new(READABLE | WRITABLE),
      wakers: Lock::new(held, Ghost(auth.id())),
      driver,
      socket_token: AtomicUsize::new(0),
      has_urgent: AtomicBool::new(false),
    };
    (Arc::new(record), Tracked(auth))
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

  /// Notes that the socket is ready, for good if this side is closed, and returns whom to wake:
  /// the waker that the reactor set, and the one that was set elsewhere.
  pub(crate) fn mark_ready(&self, event: &IoEvent, Tracked(auth): Tracked<&GhostVarAuth<WakersView>>)
    -> (r: (Option<Waker>, Option<Waker>, Tracked<Marked>))
    requires
      event.record_ref.record() == *self,
      auth.id() == self.wakers_id(),
    ensures
      waker_view(r.0) == auth@.of(event.mode),
      waker_view(r.1) == r.2@.elsewhere(),
      r.2@.event() == *event,
  {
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
    assert(READABLE | READ_CLOSED < ONE_EVENT && WRITABLE | WRITE_CLOSED < ONE_EVENT) by (compute);
    let Tracked(set) = self.readiness.note_event(set);
    let locked = self.wakers.lock();
    let held = locked.get();
    proof { auth.agree(held.half.borrow()); }
    let tracked marked = Marked::new(*event, set, *held);
    (held.wakers.of(mode), held.elsewhere.of(mode), Tracked(marked))
  }

  /// As `set_waker`, for who does not go through the reactor: it may be of another thread or runtime, or
  /// in a park, or its place may be taken. Returns the wakers that this one replaces.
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

  /// What is known now.
  #[inline]
  pub fn look(&self) -> Seen<'_> {
    Seen { record: self, word: self.readiness.load() }
  }
}

// A socket may be used on another thread than its reactor's, which marks it ready meanwhile.
impl Seen<'_> {
  /// The OS was asked after this look, and had no more to read, or takes no more.
  pub closed spec fn has_no_more(self, mode: IoMode) -> bool {
    os_has_no_more(
      self.record.readiness.id(),
      self.word,
      match mode { IoMode::Readable => READABLE, IoMode::Writable => WRITABLE },
    )
  }

  /// Notes that the OS had no more to read when it was asked after this look. If there was an event
  /// since the look, that may be news, for which no other event comes, and this does nothing.
  #[inline]
  pub fn clear_readable(self)
    requires self.has_no_more(IoMode::Readable),
  {
    self.record.readiness.clear(self.word, READABLE);
  }

  /// As `clear_readable`.
  #[inline]
  pub fn clear_writable(self)
    requires self.has_no_more(IoMode::Writable),
  {
    self.record.readiness.clear(self.word, WRITABLE);
  }
}

}

impl Seen<'_> {
  /// A read may give less than fits though more is there: Linux ends one at TCP urgent data.
  ///
  /// If this says no too early, the event of the urgent data is still to be counted. Then `clear` does nothing
  /// or the event sets the bit again: the driver notes the urgent data first.
  #[inline]
  pub fn may_stop_early(self) -> bool {
    !cfg!(any(target_os = "linux", target_os = "android")) || self.record.has_urgent.load(std::sync::atomic::Ordering::SeqCst)
  }
}

impl Held {
  /// Those of the wanted sides, from both places.
  fn wakers(&self, read: bool, write: bool) -> [Option<Waker>; 4] {
    let of = |wakers: &Wakers| {
      [read.then(|| wakers.read.clone()).flatten(), write.then(|| wakers.write.clone()).flatten()]
    };
    let ([a, b], [c, d]) = (of(&self.wakers), of(&self.elsewhere));
    [a, b, c, d]
  }
}

impl Seen<'_> {
  /// To be called after a waker was stored: wakes it if an event came since this look.
  ///
  /// Such an event may have found no waker, or an earlier one. But `mark_ready` sets the readiness
  /// before it takes the lock. So if it had the lock before the new waker was stored, this sees the
  /// event: the count moved, or, if this look was between the count and the bits, a side that was not
  /// ready is now. A side that was ready then, with the same count, is no news: the OS was asked after
  /// the event. So one that is closed for good wakes nobody again and again.
  pub(crate) fn wake_if_event_since(self, interest: Interest) {
    let now = self.record.look();
    let moved = now.word / ONE_EVENT != self.word / ONE_EVENT;
    let read = interest.readable && now.is_readable() && (moved || !self.is_readable());
    let write = interest.writable && now.is_writable() && (moved || !self.is_writable());
    if !read && !write {
      return;
    }
    let locked = self.record.wakers.lock();
    let ready = locked.get().wakers(read, write);
    drop(locked);
    ready.into_iter().flatten().for_each(|waker| waker.inner.wake());
  }
}

impl SocketRecord {
  /// The reactor is gone: wakes who waits, for good.
  pub(crate) fn abandon(&self) {
    // In this order: whoever stores a waker later sees the bit after that.
    self.readiness.set(ABANDONED);
    let locked = self.wakers.lock();
    let wakers = locked.get().wakers(true, true);
    drop(locked);
    wakers.into_iter().flatten().for_each(|waker| waker.inner.wake());
  }

  /// Whether nothing will wake a waker of this record any more. To be asked after one was stored.
  pub fn is_abandoned(&self) -> bool {
    self.look().word & ABANDONED != 0
  }
}

#[cfg(test)]
mod tests {
  use super::*;
  use crate::reactor::enter::ReactorGuard;
  use std::cell::RefCell;
  use std::rc::Rc;
  use crate::types::{Duration, IoResult, Source};
  use crate::{Reactor, ReactorHandle, SocketRecordRef};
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

  fn register(socket: &UnixStream) -> SocketRecordRef {
    match ReactorHandle::new().register_io_resource(socket, Interest::READABLE) {
      IoResult::Ok(record_ref) => record_ref,
      IoResult::Err(e) => panic!("{e:?}"),
    }
  }

  fn deregister(record_ref: SocketRecordRef, socket: &UnixStream) {
    assert!(matches!(record_ref.deregister(socket), IoResult::Ok(())));
  }

  #[test]
  fn an_event_wakes_and_marks_ready() {
    let reactor = reactor();
    let _guard = ReactorGuard::new(&reactor);
    let (a, mut b) = UnixStream::pair().unwrap();
    let record_ref = register(&a);
    record_ref.look().clear_readable();
    let wakes = Arc::new(CountWakes(AtomicUsize::new(0)));
    let waker = Waker::from_std(wakes.clone().into());
    assert!(ReactorHandle::new().set_waker(record_ref.look(), Interest::READABLE, waker).is_ok());
    b.write_all(b"x").unwrap();
    reactor.borrow_mut().park(Some(Duration::from_millis(1000)));
    assert_eq!(wakes.0.load(SeqCst), 1);
    assert!(record_ref.look().is_readable());
    let _guard = ReactorGuard::new(&reactor);
    deregister(record_ref, &a);
    assert_eq!(Arc::strong_count(&wakes), 1);
  }

  #[test]
  fn an_event_also_wakes_who_waits_on_another_thread() {
    let reactor = reactor();
    let _guard = ReactorGuard::new(&reactor);
    let (a, mut b) = UnixStream::pair().unwrap();
    let record_ref = register(&a);
    let [here, there] = [(); 2].map(|_| Arc::new(CountWakes(AtomicUsize::new(0))));
    assert!(ReactorHandle::new().set_waker(record_ref.look(), Interest::READABLE, Waker::from_std(here.clone().into())).is_ok());
    let waker = Waker::from_std(there.clone().into());
    std::thread::scope(|scope| {
      scope.spawn(|| record_ref.set_waker_elsewhere(Interest::READABLE, waker));
    });
    b.write_all(b"x").unwrap();
    reactor.borrow_mut().park(Some(Duration::from_millis(1000)));
    assert_eq!([here, there].map(|wakes| wakes.0.load(SeqCst)), [1, 1]);
    deregister(record_ref, &a);
  }

  #[test]
  fn a_waker_is_given_back_where_the_reactor_is_not_at_hand() {
    let (home, other) = (reactor(), reactor());
    let guard = ReactorGuard::new(&home);
    let (a, mut b) = UnixStream::pair().unwrap();
    let record_ref = register(&a);
    record_ref.look().clear_readable();
    let wakes = Arc::new(CountWakes(AtomicUsize::new(0)));
    let is_given_back = || {
      let waker = Waker::from_std(wakes.clone().into());
      let given_back = ReactorHandle::new().set_waker(record_ref.look(), Interest::READABLE, waker).is_err();
      given_back && Arc::strong_count(&wakes) == 1
    };
    let in_use = home.borrow_mut();
    assert!(is_given_back());
    drop(in_use);
    let inner = ReactorGuard::new(&other);
    assert!(is_given_back());
    drop(inner);
    assert!(std::thread::scope(|scope| scope.spawn(is_given_back).join().unwrap()));
    b.write_all(b"x").unwrap();
    home.borrow_mut().park(Some(Duration::from_millis(1000)));
    assert!(record_ref.look().is_readable());
    assert_eq!(wakes.0.load(SeqCst), 0);
    let waker = Waker::from_std(wakes.clone().into());
    assert!(ReactorHandle::new().set_waker(record_ref.look(), Interest::READABLE, waker).is_ok());
    deregister(record_ref, &a);
    drop(guard);
  }

  /// `mark_ready` on another thread is between the count and the bits when the poll looks, and is over
  /// before the poll stores its waker.
  #[test]
  fn a_look_at_half_an_event_loses_nothing() {
    let reactor = reactor();
    let _guard = ReactorGuard::new(&reactor);
    let (a, _b) = UnixStream::pair().unwrap();
    let record_ref = register(&a);
    record_ref.look().clear_readable();
    record_ref.readiness.count();
    let seen = record_ref.look();
    assert!(!seen.is_readable());
    record_ref.readiness.set(READABLE);
    let wakes = Arc::new(CountWakes(AtomicUsize::new(0)));
    assert!(ReactorHandle::new().set_waker(seen, Interest::READABLE, Waker::from_std(wakes.clone().into())).is_ok());
    assert_eq!(wakes.0.load(SeqCst), 1);
    deregister(record_ref, &a);
  }

  /// The event comes after another thread found nothing to read, and before it notes that.
  #[test]
  fn an_event_since_the_last_look_is_not_cleared() {
    let reactor = reactor();
    let _guard = ReactorGuard::new(&reactor);
    let (a, mut b) = UnixStream::pair().unwrap();
    let record_ref = register(&a);
    let seen = record_ref.look();
    b.write_all(b"x").unwrap();
    reactor.borrow_mut().park(Some(Duration::from_millis(1000)));
    seen.clear_readable();
    assert!(record_ref.look().is_readable());
    // One direction does not keep the other from being cleared.
    let seen = record_ref.look();
    seen.clear_writable();
    seen.clear_readable();
    assert!(!record_ref.look().is_readable() && !record_ref.look().is_writable());
    deregister(record_ref, &a);
  }

  /// The event comes after the other thread found nothing to read, and before its waker is there.
  #[test]
  fn a_waker_set_on_another_thread_after_the_event_is_woken() {
    let reactor = reactor();
    let _guard = ReactorGuard::new(&reactor);
    let (a, mut b) = UnixStream::pair().unwrap();
    let record_ref = register(&a);
    record_ref.look().clear_readable();
    let seen = record_ref.look();
    b.write_all(b"x").unwrap();
    reactor.borrow_mut().park(Some(Duration::from_millis(1000)));
    let wakes = Arc::new(CountWakes(AtomicUsize::new(0)));
    let waker = Waker::from_std(wakes.clone().into());
    std::thread::scope(|scope| {
      scope.spawn(|| {
        ReactorHandle::new().set_waker_elsewhere(seen, Interest::READABLE, waker);
      });
    });
    assert_eq!(wakes.0.load(SeqCst), 1);
    deregister(record_ref, &a);
  }

  #[test]
  fn when_the_reactor_goes_all_who_wait_are_woken() {
    let reactor = reactor();
    let guard = ReactorGuard::new(&reactor);
    let (a, _b) = UnixStream::pair().unwrap();
    let record_ref = register(&a);
    let [here, there] = [(); 2].map(|_| Arc::new(CountWakes(AtomicUsize::new(0))));
    let [here2, there2] = [&here, &there].map(|wakes| Waker::from_std(wakes.clone().into()));
    assert!(ReactorHandle::new().set_waker(record_ref.look(), Interest::READABLE, here2).is_ok());
    record_ref.set_waker_elsewhere(Interest::WRITABLE, there2);
    assert!(!record_ref.is_abandoned());
    drop(guard);
    drop(reactor);
    assert!(record_ref.is_abandoned());
    assert_eq!([here, there].map(|wakes| wakes.0.load(SeqCst)), [1, 1]);
  }

  /// Both sockets are ready in one poll, and the first wake deregisters both.
  #[test]
  fn an_event_may_come_after_deregistering() {
    struct DeregisterAll(Mutex<Vec<(SocketRecordRef, UnixStream)>>);

    impl std::task::Wake for DeregisterAll {
      fn wake(self: Arc<Self>) {
        for (record_ref, socket) in std::mem::take(&mut *self.0.lock().unwrap()) {
          deregister(record_ref, &socket);
        }
      }
    }

    let reactor = reactor();
    let guard = ReactorGuard::new(&reactor);
    let all = Arc::new(DeregisterAll(Mutex::default()));
    let mut records = Vec::new();
    for _ in 0..2 {
      let (a, mut b) = UnixStream::pair().unwrap();
      let record_ref = register(&a);
      assert!(ReactorHandle::new().set_waker(record_ref.look(), Interest::READABLE, Waker::from_std(all.clone().into())).is_ok());
      b.write_all(b"x").unwrap();
      records.push((Arc::downgrade(&record_ref), b));
      all.0.lock().unwrap().push((record_ref, a));
    }
    drop(guard);
    reactor.borrow_mut().park(Some(Duration::from_millis(1000)));
    assert!(all.0.lock().unwrap().is_empty());
    assert!(records.iter().all(|(r, _)| r.strong_count() == 1), "freed before the next poll");
    reactor.borrow_mut().park(Some(Duration::from_millis(0)));
    assert!(records.iter().all(|(r, _)| r.strong_count() == 0), "not freed by the next poll");
  }

  #[test]
  fn deregistering_after_the_reactor_is_gone_frees() {
    let reactor = reactor();
    let guard = ReactorGuard::new(&reactor);
    let (a, _b) = UnixStream::pair().unwrap();
    let record_ref = register(&a);
    let weak = Arc::downgrade(&record_ref);
    drop(guard);
    drop(reactor);
    deregister(record_ref, &a);
    assert_eq!(weak.strong_count(), 0);
  }

  #[test]
  fn deregistering_on_another_thread_frees_at_the_next_poll() {
    let reactor = reactor();
    let guard = ReactorGuard::new(&reactor);
    let (a, mut b) = UnixStream::pair().unwrap();
    let record_ref = register(&a);
    b.write_all(b"x").unwrap();
    let wakes = Arc::new(CountWakes(AtomicUsize::new(0)));
    let waker = Waker::from_std(wakes.clone().into());
    assert!(ReactorHandle::new().set_waker(record_ref.look(), Interest::READABLE, waker).is_ok());
    let weak = Arc::downgrade(&record_ref);
    drop(guard);
    std::thread::spawn(move || deregister(record_ref, &a)).join().unwrap();
    assert_eq!(weak.strong_count(), 1);
    assert_eq!(Arc::strong_count(&wakes), 2);
    reactor.borrow_mut().park(Some(Duration::from_millis(0)));
    assert_eq!(weak.strong_count(), 0);
    assert_eq!(Arc::strong_count(&wakes), 1);
  }

  /// As if a program closed the descriptor of `a` too early, `b` got its number, and a copy kept
  /// `a` open. Returns the other end of `a`, and `b` with its other end.
  fn free_but_leave_known_to_the_os(reactor: &RefCell<Reactor>)
    -> (Weak<SocketRecord>, UnixStream, UnixStream, [UnixStream; 2]) {
    let ((a, a_peer), (b, b_peer)) = (UnixStream::pair().unwrap(), UnixStream::pair().unwrap());
    let (record_ref, _other) = (register(&a), register(&b));
    let weak = Arc::downgrade(&record_ref);
    assert!(matches!(record_ref.driver().deregister(&record_ref, &mut Source::new(&b)), IoResult::Ok(())));
    drop(record_ref);
    reactor.borrow_mut().park(Some(Duration::from_millis(0)));
    assert_eq!(weak.strong_count(), 0);
    (weak, a_peer, a, [b, b_peer])
  }

  #[test]
  fn an_event_of_a_freed_record_is_ignored() {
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
  fn an_event_of_a_freed_record_reaches_no_new_one() {
    // The allocator decides whether one gets the freed address: with other tests at the same time not
    // always, and Miri's often does not.
    let is_reused = (0..if cfg!(miri) { 1 } else { 20 }).any(|_| an_event_reaches_no_new_record());
    assert!(is_reused || cfg!(miri), "tests nothing");
  }

  /// Returns whether a new record had the address of the freed one.
  fn an_event_reaches_no_new_record() -> bool {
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
    // The first events of the new sockets: they can be written to.
    reactor.borrow_mut().park(Some(Duration::from_millis(1000)));
    new.iter().for_each(|(record_ref, _)| record_ref.look().clear_readable());
    drop(a_peer);
    reactor.borrow_mut().park(Some(Duration::from_millis(1000)));
    assert!(new.iter().all(|(record_ref, _)| !record_ref.look().is_readable()));
    new.iter().any(|(record_ref, _)| Arc::as_ptr(record_ref).addr() == freed)
  }

  /// The OS still sends events for the socket then.
  #[test]
  fn a_failed_deregistration_frees_at_the_next_poll() {
    // Another number than that of the source, or one that the OS refuses.
    for is_refused in [false, true] {
      let reactor = reactor();
      let _guard = ReactorGuard::new(&reactor);
      let (a, mut b) = UnixStream::pair().unwrap();
      let record_ref = register(&a);
      let weak = Arc::downgrade(&record_ref);
      let result = if is_refused {
        let result = record_ref.driver().deregister(&record_ref, &mut Source::new(&b));
        drop(record_ref);
        result
      } else {
        record_ref.deregister(&b)
      };
      assert!(matches!(result, IoResult::Err(_)));
      reactor.borrow_mut().park(Some(Duration::from_millis(0)));
      assert_eq!(weak.strong_count(), 0);
      b.write_all(b"x").unwrap();
      reactor.borrow_mut().park(Some(Duration::from_millis(1000)));
    }
  }

  /// The OS still knows the old sockets, and tells of them, while new ones are registered.
  #[test]
  fn late_events_reach_nobody_else() {
    let reactor = reactor();
    let _guard = ReactorGuard::new(&reactor);
    let park = || reactor.borrow_mut().park(Some(Duration::from_millis(100)));
    // Its waker must see the next event, as the bit that a new record starts with is cleared.
    let register_and_wait = |socket: &UnixStream| {
      let record_ref = register(socket);
      let wakes = Arc::new(CountWakes(AtomicUsize::new(0)));
      let waker = Waker::from_std(wakes.clone().into());
      assert!(ReactorHandle::new().set_waker(record_ref.look(), Interest::READABLE, waker).is_ok());
      (record_ref, wakes)
    };
    let (other, _other) = UnixStream::pair().unwrap();
    let mut old: Vec<_> = (0..6).map(|_| UnixStream::pair().unwrap()).collect();
    let old_resources: Vec<_> = old
      .iter()
      .enumerate()
      .map(|(i, (a, _))| {
        let (record_ref, wakes) = register_and_wait(a);
        let weak = Arc::downgrade(&record_ref);
        // Another number than that of the source, or one that the OS refuses.
        let result = if i % 2 == 0 {
          record_ref.deregister(&other)
        } else {
          record_ref.driver().deregister(&record_ref, &mut Source::new(&other))
        };
        assert!(matches!(result, IoResult::Err(_)));
        (weak, wakes)
      })
      .collect();
    // The events of the last poll may name them.
    assert!(old_resources.iter().all(|(weak, _)| weak.strong_count() == 1));
    let new: Vec<_> = (0..6).map(|_| UnixStream::pair().unwrap()).collect();
    let new_resources: Vec<_> = new.iter().map(|(a, _)| register_and_wait(a)).collect();
    let n_wakes = |wakes: &Arc<CountWakes>| wakes.0.load(SeqCst);
    old.iter_mut().for_each(|(_, b)| b.write_all(b"x").unwrap());
    park();
    assert!(old_resources.iter().all(|(weak, wakes)| weak.strong_count() == 0 && n_wakes(wakes) == 0));
    assert!(new_resources.iter().all(|(_, wakes)| n_wakes(wakes) == 0));
    old.iter_mut().for_each(|(_, b)| b.write_all(b"y").unwrap());
    for (i, (_, b)) in new.iter().enumerate() {
      (&*b).write_all(b"z").unwrap();
      park();
      let woken: Vec<_> = new_resources.iter().map(|(_, wakes)| n_wakes(wakes)).collect();
      assert_eq!(woken, (0..6).map(|j| usize::from(j <= i)).collect::<Vec<_>>());
    }
  }

  /// The last event of a stream may come with its last data.
  #[test]
  fn a_closed_side_stays_ready() {
    let reactor = reactor();
    let _guard = ReactorGuard::new(&reactor);
    let (a, mut b) = UnixStream::pair().unwrap();
    let record_ref = register(&a);
    b.write_all(b"x").unwrap();
    reactor.borrow_mut().park(Some(Duration::from_millis(1000)));
    record_ref.look().clear_readable();
    assert!(!record_ref.look().is_readable());
    b.write_all(b"x").unwrap();
    drop(b);
    reactor.borrow_mut().park(Some(Duration::from_millis(1000)));
    record_ref.look().clear_readable();
    assert!(record_ref.look().is_readable());
    deregister(record_ref, &a);
  }

  #[test]
  fn a_failed_registration_frees() {
    let reactor = reactor();
    let _guard = ReactorGuard::new(&reactor);
    let (a, _b) = UnixStream::pair().unwrap();
    let record_ref = register(&a);
    let again = ReactorHandle::new()
      .register_io_resource(&a, Interest::READABLE);
    assert!(matches!(again, IoResult::Err(_)));
    deregister(record_ref, &a);
  }
}
