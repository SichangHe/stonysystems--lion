#![cfg_attr(verus_keep_ghost, verus::trusted)]

use crate::reactor::Reactor;
use crate::io_driver::IoDriver;
use crate::reactor::enter::with_current_reactor;
use crate::io_resource::{Seen, SocketRecord};
use crate::types::{Instant, Interest, IoError, IoResult, OsSource, ResourceId, Source, Waker};
use lion_timer_wheel::Timer;
use std::cell::{Cell, RefCell};
use std::ops::Deref;
use std::os::fd::RawFd;
use std::sync::{Arc, Weak};

// Park-cycle clock cache. `get_current_time_action` (the reactor's one real
// clock read per park cycle) stores its observation here; `cached_now()` lets
// the trusted utility glue (Sleep::poll etc.) reuse it instead of issuing a
// clock_gettime per task poll. The cached value equals `wheel.elapsed` and the
// maximum logged timestamp, so a caller guarding `deadline > cached` satisfies
// `register_timer`'s preconditions exactly; a completion decided against the
// cached (older) clock can only be later than one decided against the real
// clock — never early. Thread-local: one reactor per thread.
thread_local! {
  static CACHED_NOW: Cell<Option<u64>> = const { Cell::new(None) };
}

#[inline]
pub fn store_cached_now(now_ms: u64) {
  CACHED_NOW.with(|c| c.set(Some(now_ms)));
}

thread_local! {
  /// The reactors whose threads wait until this thread is done, or a task on it.
  static WAIT_FOR_US: RefCell<Vec<Arc<IoDriver>>> = const { RefCell::new(Vec::new()) };
}

/// For a thread that this one will wait for: which reactors stand still meanwhile.
pub struct StandStill(Vec<Arc<IoDriver>>);

impl StandStill {
  pub fn new() -> Self {
    // It may be destroyed already, if this is called in the destructor of another thread-local.
    let mut drivers = WAIT_FOR_US.try_with(|drivers| drivers.borrow().clone()).unwrap_or_default();
    drivers.extend(with_current_reactor(|reactor| reactor.socket_poller.driver().clone()));
    StandStill(drivers)
  }

  /// For when nobody waits any more.
  pub fn none() -> Self {
    StandStill(Vec::new())
  }

  /// To be called on that thread. Replaces what it has noted before.
  pub fn note(self) {
    WAIT_FOR_US.set(self.0);
  }
}

/// Names a reactor, also of another thread or after its end. Does not keep it.
#[derive(Clone)]
pub struct ReactorId {
  driver: Weak<IoDriver>,
  /// `TimerWheel::number`.
  wheel: u64,
}

impl ReactorId {
  /// Of the current reactor.
  pub fn here() -> Self {
    with_current_reactor(|reactor| Self::of(reactor)).expect(NO_REACTOR)
  }

  pub fn of(reactor: &Reactor) -> Self {
    ReactorId { driver: Arc::downgrade(reactor.socket_poller.driver()), wheel: reactor.wheel.number() }
  }

  /// Whether this thread would wait for itself if it waited for that reactor.
  pub fn stands_still(&self) -> bool {
    waits_for_us(self.driver.as_ptr())
  }

  /// Whether that reactor registered the timer.
  pub fn has_made(&self, timer: &Timer) -> bool {
    timer.wheel() == self.wheel
  }

  /// Has that reactor deregister a timer before its next sleep, which it must have made (`has_made`). If it is gone, the timer is
  /// too. `id` and `timer` must be what `register_timer` returned together, and `deregister_timer` gave back.
  pub fn give_back(&self, id: ResourceId, timer: Arc<Timer>) {
    if let Some(driver) = self.driver.upgrade() {
      driver.give_back(id, timer);
    }
  }
}

fn waits_for_us(driver: *const IoDriver) -> bool {
  // Fails in destructors of other thread-locals.
  WAIT_FOR_US.try_with(|drivers| drivers.borrow().iter().any(|ours| Arc::as_ptr(ours) == driver)).unwrap_or(false)
}

const NO_REACTOR: &str = "no Lion runtime is running here, or a waker used its reactor during a park";

/// Of a socket that the OS knows. The only one, used up by `deregister`: neither `Clone` nor made elsewhere, so the socket is
/// deregistered at most once. Without that it stays registered. Any number of `Arc<SocketRecord>` may exist beside it.
pub struct SocketRecordRef {
  record: Arc<SocketRecord>,
  /// What the source gave then.
  fd: RawFd,
}

impl Deref for SocketRecordRef {
  type Target = Arc<SocketRecord>;

  fn deref(&self) -> &Arc<SocketRecord> {
    &self.record
  }
}

impl SocketRecordRef {
  /// Must be called while the source that was registered still lives. Also works where the socket's reactor
  /// is not the current one, or is gone.
  ///
  /// If `source` has another number, it is not the one that was registered. Then that one stays known to the OS, and
  /// its record stays until the reactor ends.
  pub fn deregister(self, source: &impl OsSource) -> IoResult<()> {
    let SocketRecordRef { record, fd } = self;
    let source = &mut Source::new(source);
    if source.fd != fd {
      return IoResult::Err(IoError { inner: std::io::ErrorKind::InvalidInput.into() });
    }
    let result = with_current_reactor(|reactor| {
      let ours = Arc::ptr_eq(reactor.socket_poller.driver(), record.driver());
      ours.then(|| reactor.deregister_io_resource(&record, source))
    });
    match result.flatten() {
      Some((result, _wakers)) => result,
      // Its wakers stay until the record is freed.
      None => record.driver().deregister(&record, source),
    }
  }
}

#[derive(Copy, Clone)]
pub struct ReactorHandle;

impl ReactorHandle {
  #[inline]
  pub fn new() -> Self {
    ReactorHandle
  }

  /// The reactor's park-cycle clock observation (== `wheel.elapsed`), if the
  /// current thread's reactor has parked at least once. `None` before the
  /// first park (callers fall back to `Instant::now()`).
  #[inline]
  pub fn cached_now() -> Option<Instant> {
    CACHED_NOW.with(|c| c.get()).map(|ms| Instant { inner: ms })
  }

  pub fn register_io_resource(&self, source: &impl OsSource, interest: Interest) -> IoResult<SocketRecordRef> {
    let source = &mut Source::new(source);
    let result = with_current_reactor(|reactor| reactor.register_io_resource(source, interest));
    match result.expect(NO_REACTOR) {
      IoResult::Ok(record) => IoResult::Ok(SocketRecordRef { record, fd: source.fd }),
      IoResult::Err(e) => IoResult::Err(e),
    }
  }

  /// Whether there is a current reactor, and it is not in use, as in a waker that a park calls.
  pub fn is_at_hand(&self) -> bool {
    with_current_reactor(|_| ()).is_some()
  }

  /// Whether `set_waker` would take a waker for `record` here.
  pub fn is_here(&self, record: &SocketRecord) -> bool {
    with_current_reactor(|reactor| Arc::ptr_eq(reactor.socket_poller.driver(), record.driver())).unwrap_or(false)
  }

  /// Stores the waker in the reactor's own place, which its log shows. `seen` is the look that found
  /// the socket not ready.
  ///
  /// Gives the waker back, and stores nothing, if the socket's reactor is not at hand: not the current
  /// one, or in use, as in a waker that a park calls.
  ///
  /// Wakes at once if an event came since `seen`, which found the waker before or none: on that
  /// reactor's thread, or here, if code that the caller ran since then parked the reactor.
  pub fn set_waker(&self, seen: Seen<'_>, interest: Interest, waker: Waker) -> Result<(), Waker> {
    let record = seen.record();
    let mut waker = Some(waker);
    let old_wakers = with_current_reactor(|reactor| {
      if !Arc::ptr_eq(reactor.socket_poller.driver(), record.driver()) {
        return None;
      }
      Some(reactor.set_waker(record, interest, waker.take()?))
    });
    if let Some(waker) = waker {
      return Err(waker);
    }
    // When nothing borrows the reactor: this can run any code. If that parks, an event from then finds
    // the new waker.
    drop(old_wakers);
    seen.wake_if_event_since(interest);
    Ok(())
  }

  /// As `set_waker`, but works anywhere: stores the waker in the second place, which no log shows. An
  /// event wakes both places, and neither replaces the waker of the other.
  pub fn set_waker_elsewhere(&self, seen: Seen<'_>, interest: Interest, waker: Waker) {
    drop(seen.record().set_waker_elsewhere(interest, waker));
    seen.wake_if_event_since(interest);
  }

  /// Whether this thread would wait for itself if it waited for an event of `record`.
  pub fn stands_still(&self, record: &SocketRecord) -> bool {
    waits_for_us(Arc::as_ptr(record.driver()))
  }

  /// Uses the allocation of the timer that was deregistered last, if it can. A deadline that
  /// has passed is due at the next `park` after the clock's next step.
  #[inline]
  pub fn register_timer(
    &self,
    deadline: Instant,
    waker: Waker,
  ) -> IoResult<(ResourceId, Arc<Timer>)> {
    // The old waker is dropped when nothing borrows the reactor: that can run any code.
    let (result, _old_waker) = with_current_reactor(|reactor| {
      let deadline = Instant { inner: deadline.inner.max(reactor.wheel.elapsed + 1) };
      reactor.register_timer(deadline, waker)
    })
      .expect(NO_REACTOR);
    result
  }

  /// Gives the timer back if its reactor is not at hand: not the current one, or in use, as in a waker that a park calls. It stays
  /// there until its time, or until `ReactorId::give_back`.
  #[inline]
  pub fn deregister_timer(&self, id: ResourceId, timer: Arc<Timer>) -> Option<(ResourceId, Arc<Timer>)> {
    let mut timer = Some((id, timer));
    // What this returns is dropped when nothing borrows the reactor: it may hold the last
    // reference to a waker.
    let _old = with_current_reactor(|reactor| {
      let (id, timer) = timer.take_if(|(_, timer)| reactor.wheel.owns(timer))?;
      reactor.deregister_timer(id, timer)
    });
    timer
  }
}

impl Reactor {
  /// Those that `ReactorId::give_back` brought. The caller must deregister them.
  pub fn take_timers(&self) -> Vec<(ResourceId, Arc<Timer>)> {
    self.socket_poller.driver().take_timers()
  }
}

#[cfg(test)]
mod tests {
  use super::*;
  use crate::reactor::enter::ReactorGuard;
  use std::cell::RefCell;
  use std::rc::Rc;
  use crate::types::Duration;
  use std::panic::{catch_unwind, AssertUnwindSafe};
  use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};
  use std::sync::Mutex;

  struct Count { wakes: AtomicUsize, panics: bool }

  impl std::task::Wake for Count {
    fn wake(self: Arc<Self>) {
      self.wakes.fetch_add(1, SeqCst);
      if self.panics { panic!("a waker") }
    }
  }

  fn count(panics: bool) -> Arc<Count> {
    Arc::new(Count { wakes: AtomicUsize::new(0), panics })
  }

  fn reactor() -> Rc<RefCell<Reactor>> {
    match Reactor::new() {
      IoResult::Ok((reactor, _)) => Rc::new(RefCell::new(reactor)),
      IoResult::Err(e) => panic!("{e:?}"),
    }
  }

  fn register(deadline: Instant, waker: &Arc<Count>) -> (ResourceId, Arc<Timer>) {
    match ReactorHandle::new().register_timer(deadline, Waker::from_std(waker.clone().into())) {
      IoResult::Ok(r) => r,
      IoResult::Err(e) => panic!("{e:?}"),
    }
  }

  #[test]
  fn a_deadline_in_the_past_is_due_soon() {
    let reactor = reactor();
    reactor.borrow_mut().park(Some(Duration::from_millis(5)));
    let now = reactor.borrow().wheel.elapsed;
    let waker = count(false);
    let guard = ReactorGuard::new(&reactor);
    register(Instant { inner: 0 }, &waker);
    drop(guard);
    while reactor.borrow().wheel.elapsed <= now {
      reactor.borrow_mut().park(Some(Duration::from_millis(5)));
    }
    assert_eq!(waker.wakes.load(SeqCst), 1);
  }

  /// Verus shows only that a park waits no longer than it may.
  #[test]
  fn a_park_without_events_waits() {
    let reactor = reactor();
    let start = std::time::Instant::now();
    reactor.borrow_mut().park(Some(Duration::from_millis(100)));
    assert!(start.elapsed().as_millis() >= 90, "{:?}", start.elapsed());
    let deadline = Instant { inner: reactor.borrow().wheel.elapsed + 200 };
    let guard = ReactorGuard::new(&reactor);
    register(deadline, &count(false));
    drop(guard);
    let start = std::time::Instant::now();
    reactor.borrow_mut().park(None);
    // The clock of the wheel is of the last park, 100 ms ago.
    assert!(start.elapsed().as_millis() >= 50, "{:?}", start.elapsed());
  }

  /// The timers that were due with the panicking one stay in the wheel's list of due timers.
  #[test]
  fn timers_work_after_a_waker_panicked() {
    let reactor = reactor();
    reactor.borrow_mut().park(Some(Duration::from_millis(5)));
    let deadline = Instant { inner: reactor.borrow().wheel.elapsed + 2 };
    let (panics, waker) = (count(true), count(false));
    let guard = ReactorGuard::new(&reactor);
    let mut due = vec![register(deadline, &waker), register(deadline, &waker)];
    due.push(register(deadline, &panics));
    drop(guard);
    let parked = catch_unwind(AssertUnwindSafe(|| loop {
      reactor.borrow_mut().park(Some(Duration::from_millis(5)));
    }));
    assert!(parked.is_err());
    let woken = waker.wakes.load(SeqCst);
    let guard = ReactorGuard::new(&reactor);
    for (id, timer) in due {
      ReactorHandle::new().deregister_timer(id, timer);
      register(deadline, &waker);
    }
    drop(guard);
    let now = reactor.borrow().wheel.elapsed;
    while reactor.borrow().wheel.elapsed <= now + 1 {
      reactor.borrow_mut().park(Some(Duration::from_millis(5)));
    }
    assert_eq!(waker.wakes.load(SeqCst), woken + 3);
  }

  #[test]
  fn the_current_reactor_needs_no_other_owner() {
    let waker = count(false);
    let guard = ReactorGuard::new(&reactor());
    register(Instant { inner: 5 }, &waker);
    assert_eq!(Arc::strong_count(&waker), 2);
    drop(guard);
    assert_eq!(Arc::strong_count(&waker), 1);
  }

  /// A timer that such a waker drops stays in the wheel until its time.
  #[test]
  fn a_waker_cannot_use_the_reactor_during_a_park() {
    struct Uses(Mutex<Option<(ResourceId, Arc<Timer>)>>, Mutex<Vec<bool>>);
    impl std::task::Wake for Uses {
      fn wake(self: Arc<Self>) {
        let register = || register(Instant { inner: 5 }, &count(false));
        self.1.lock().unwrap().push(catch_unwind(AssertUnwindSafe(register)).is_err());
        let (id, timer) = self.0.lock().unwrap().take().unwrap();
        ReactorHandle::new().deregister_timer(id, timer);
      }
    }
    let reactor = reactor();
    let _guard = ReactorGuard::new(&reactor);
    let waker = count(false);
    let other = register(Instant { inner: u64::MAX / 2 }, &waker);
    let uses = Arc::new(Uses(Mutex::new(Some(other)), Mutex::default()));
    let IoResult::Ok(_timer) = ReactorHandle::new()
      .register_timer(Instant { inner: 0 }, Waker::from_std(uses.clone().into())) else { panic!() };
    while uses.1.lock().unwrap().is_empty() {
      reactor.borrow_mut().park(Some(Duration::from_millis(5)));
    }
    assert_eq!(*uses.1.lock().unwrap(), [true]);
    assert_eq!(Arc::strong_count(&waker), 2);
  }

  /// As the executor does before a sleep.
  fn deregister_returned(reactor: &RefCell<Reactor>) {
    let timers = reactor.borrow().take_timers();
    for (id, timer) in timers {
      let _old = reactor.borrow_mut().deregister_timer(id, timer);
    }
    let _old = reactor.borrow_mut().flush_pending_deregister();
  }

  #[test]
  fn a_returned_timer_leaves_before_or_after_its_time() {
    let (ours, other) = (reactor(), reactor());
    for is_due_first in [false, true] {
      ours.borrow_mut().park(Some(Duration::from_millis(5)));
      let waker = count(false);
      let guard = ReactorGuard::new(&ours);
      let made_by = ReactorId::here();
      let deadline = Instant { inner: ours.borrow().wheel.elapsed + 2 };
      let (id, timer) = register(deadline, &waker);
      let guard_other = ReactorGuard::new(&other);
      let (id, timer) = ReactorHandle::new().deregister_timer(id, timer).unwrap();
      assert!(made_by.has_made(&timer) && !ReactorId::here().has_made(&timer));
      made_by.give_back(id, timer);
      drop(guard_other);
      let park = || while ours.borrow().wheel.elapsed <= deadline.inner {
        ours.borrow_mut().park(Some(Duration::from_millis(5)));
      };
      if is_due_first {
        park();
      }
      deregister_returned(&ours);
      assert_eq!(Arc::strong_count(&waker), 1);
      park();
      assert_eq!(waker.wakes.load(SeqCst), usize::from(is_due_first));
      drop(guard);
    }
  }

  /// Also while a socket keeps the driver.
  #[test]
  fn a_reactor_that_is_gone_takes_no_timer() {
    for keeps_driver in [false, true] {
      let ours = reactor();
      let driver = ours.borrow().socket_poller.driver().clone();
      let kept = keeps_driver.then_some(driver);
      let guard = ReactorGuard::new(&ours);
      let made_by = ReactorId::here();
      let far = Instant { inner: u64::MAX / 2 };
      let ((id, early), (late_id, late)) = (register(far, &count(false)), register(far, &count(false)));
      drop(guard);
      let weak = [&early, &late].map(Arc::downgrade);
      made_by.give_back(id, early);
      drop(ours);
      made_by.give_back(late_id, late);
      assert!(weak.iter().all(|timer| timer.strong_count() == 0));
      drop(kept);
    }
  }
}
