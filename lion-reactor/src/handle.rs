#![cfg_attr(verus_keep_ghost, verus::trusted)]

use crate::reactor::Reactor;
use crate::reactor::enter::with_current_reactor;
use crate::io_resource::{IoResource, Seen};
use crate::types::{Instant, Interest, IoResult, ResourceId, Source, Waker};
use lion_timer_wheel::{Entry, Timer};
use std::cell::Cell;
use std::sync::{Arc, Mutex, PoisonError};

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

/// Where other threads leave timers of one reactor that they are done with. Without it such a
/// timer, and its waker, would stay in the wheel until its time.
///
/// `push` does not wake a reactor that sleeps, which would cost a system call for each timeout that ends
/// early. So an idle one keeps the timer until something else wakes it, at the latest the timer.
#[derive(Default)]
pub struct ReturnedTimers(Mutex<Vec<(ResourceId, Arc<Timer>)>>);

impl ReturnedTimers {
  fn push(&self, id: ResourceId, timer: Arc<Timer>) {
    self.0.lock().unwrap_or_else(PoisonError::into_inner).push((id, timer));
  }
}

impl Reactor {
  /// Leaves a timer of another reactor alone. Does nothing without `accept_returned_timers`.
  /// Drop the result when nothing borrows the reactor: it has wakers, and dropping those can run any code.
  #[must_use]
  pub fn deregister_returned(&mut self) -> Vec<Entry> {
    let Some(returned) = self.registrations.driver().returned_timers() else { return Vec::new() };
    let timers = std::mem::take(&mut *returned.0.lock().unwrap_or_else(PoisonError::into_inner));
    let mut old = Vec::new();
    for (id, timer) in timers {
      if self.wheel.owns(&timer) && self.wheel.contains(&timer) {
        old.extend(self.deregister_timer(id, &timer));
      }
    }
    old
  }

  /// Whether a timer or a socket is registered here.
  pub fn is_in_use(&self) -> bool {
    self.next_deadline().is_some() || Arc::strong_count(self.registrations.driver()) > 1
  }
}

#[inline]
pub fn store_cached_now(now_ms: u64) {
  CACHED_NOW.with(|c| c.set(Some(now_ms)));
}

/// For another clock. Without a value, callers read the clock itself.
pub(crate) fn forget_cached_now() {
  CACHED_NOW.with(|c| c.set(None));
}

const NO_REACTOR: &str = "no Lion runtime is running here, or a waker used its reactor during a park";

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

  pub fn register_io_resource(
    &self,
    source: &mut Source,
    interest: Interest,
  ) -> IoResult<Arc<IoResource>> {
    with_current_reactor(|reactor| reactor.register_io_resource(source, interest))
      .expect(NO_REACTOR)
  }

  /// Also works where the resource's reactor is not the current one, or is gone.
  ///
  /// # Safety
  ///
  /// `source` must be what `resource` was registered with, and a resource can be deregistered
  /// only once.
  pub unsafe fn deregister_io_resource(
    &self,
    resource: &Arc<IoResource>,
    source: &mut Source,
  ) -> IoResult<()> {
    let result = with_current_reactor(|reactor| {
      let ours = Arc::ptr_eq(reactor.registrations.driver(), resource.driver());
      ours.then(|| reactor.deregister_io_resource(resource, source))
    });
    match result.flatten() {
      Some((result, _wakers)) => result,
      // Its wakers stay until the resource is freed.
      // SAFETY: as this function's.
      None => unsafe { resource.driver().deregister(resource, source) },
    }
  }

  /// `seen` is the look that found the resource not ready. Also works where the resource's reactor is
  /// not the current one.
  ///
  /// Wakes at once if an event came since `seen`, which found the waker before or none: on that
  /// reactor's thread, or here, if code that the caller ran since then parked the reactor.
  ///
  /// Returns whether the current reactor should take the socket over: it is a worker's, and the
  /// socket's own is another one of the same runtime, but no worker's.
  pub fn set_waker(&self, seen: Seen<'_>, interest: Interest, waker: Waker) -> bool {
    let resource = seen.resource();
    let (mut waker, mut is_better) = (Some(waker), false);
    let old_wakers = with_current_reactor(|reactor| {
      let ours = Arc::ptr_eq(reactor.registrations.driver(), resource.driver());
      if ours {
        return Some(reactor.set_waker(resource, interest, waker.take().unwrap()));
      }
      is_better = reactor.registrations.driver().takes_over_from(resource.driver());
      None
    });
    let old_wakers = old_wakers.flatten().unwrap_or_else(|| {
      resource.set_waker_elsewhere(interest, waker.take().unwrap())
    });
    // When nothing borrows the reactor: this can run any code. If that parks, an event from then finds
    // the new waker.
    drop(old_wakers);
    seen.wake_if_event_since(interest);
    is_better
  }

  /// Whether the current reactor is a worker's that has clearly more sockets than the others of its runtime.
  pub fn has_many_sockets(&self) -> bool {
    with_current_reactor(|reactor| reactor.registrations.driver().has_many_sockets()).unwrap_or(false)
  }

  /// Uses the allocation of the timer that was deregistered last, if it can. A deadline that
  /// has passed is due at the next `park` after the clock's next step.
  ///
  /// The last value is for `deregister_timer`, if tasks of this reactor's thread move to others.
  #[inline]
  pub fn register_timer(
    &self,
    deadline: Instant,
    waker: Waker,
  ) -> IoResult<(ResourceId, Arc<Timer>, Option<Arc<ReturnedTimers>>)> {
    // The old waker is dropped when nothing borrows the reactor: that can run any code.
    let (result, _old_waker) = with_current_reactor(|reactor| {
      let deadline = Instant { inner: deadline.inner.max(reactor.wheel.elapsed + 1) };
      let home = reactor.registrations.driver().returned_timers().cloned();
      let mut old_waker = None;
      let timer = match reactor.pending_deregister.take() {
        Some((id, timer)) => {
          debug_assert!(reactor.wheel.owns(&timer));
          match reactor.wheel.get(&timer).map(|entry| entry.deadline) {
            Some(d) if d == deadline.inner => {
              let (result, old_waker) = reactor.renew_timer(id, &timer, deadline, waker);
              return match result {
                IoResult::Ok(id) => (IoResult::Ok((id, timer, home)), old_waker),
                IoResult::Err(e) => (IoResult::Err(e), old_waker),
              };
            }
            Some(_) => {
              old_waker = reactor.deregister_timer(id, &timer).map(|e| Waker::from_std(e.waker));
            }
            None => {}
          }
          timer
        }
        None => reactor.wheel.new_timer(),
      };
      let result = match reactor.register_timer(&timer, deadline, waker) {
        IoResult::Ok(id) => IoResult::Ok((id, timer, home)),
        IoResult::Err(e) => IoResult::Err(e),
      };
      (result, old_waker)
    })
      .expect(NO_REACTOR);
    result
  }

  /// A timer of another reactor stays there until its time, or until that reactor looks at `home`.
  #[inline]
  pub fn deregister_timer(&self, id: ResourceId, timer: Arc<Timer>, home: Option<Arc<ReturnedTimers>>) {
    let mut timer = Some(timer);
    // What this returns is dropped when nothing borrows the reactor: it may hold the last
    // reference to a waker.
    let _old = with_current_reactor(|reactor| {
      if !reactor.wheel.owns(timer.as_ref().unwrap()) {
        return None;
      }
      let (id, timer) = reactor.pending_deregister.replace((id, timer.take().unwrap()))?;
      if reactor.wheel.contains(&timer) { reactor.deregister_timer(id, &timer) } else { None }
    });
    if let (Some(timer), Some(home)) = (timer, home) {
      home.push(id, timer);
    }
  }
}

#[cfg(test)]
mod tests {
  use super::*;
  use crate::ReactorGuard;
  use std::cell::RefCell;
  use std::rc::Rc;
  use crate::types::Duration;
  use std::panic::{catch_unwind, AssertUnwindSafe};
  use std::sync::Mutex;
  use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};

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
      IoResult::Ok((id, timer, _)) => (id, timer),
      IoResult::Err(e) => panic!("{e:?}"),
    }
  }

  #[test]
  fn a_deadline_in_the_past_is_due_soon() {
    let reactor = reactor();
    reactor.borrow_mut().park(Some(Duration::from_millis(5)));
    let now = reactor.borrow().wheel.elapsed;
    let waker = count(false);
    let guard = ReactorGuard::new(Some(reactor.clone()));
    register(Instant { inner: 0 }, &waker);
    drop(guard);
    while reactor.borrow().wheel.elapsed <= now {
      reactor.borrow_mut().park(Some(Duration::from_millis(5)));
    }
    assert_eq!(waker.wakes.load(SeqCst), 1);
  }

  /// The timers that were due with the panicking one stay in the wheel's list of due timers.
  #[test]
  fn timers_work_after_a_waker_panicked() {
    let reactor = reactor();
    reactor.borrow_mut().park(Some(Duration::from_millis(5)));
    let deadline = Instant { inner: reactor.borrow().wheel.elapsed + 2 };
    let (panics, waker) = (count(true), count(false));
    let guard = ReactorGuard::new(Some(reactor.clone()));
    let mut due = vec![register(deadline, &waker), register(deadline, &waker)];
    due.push(register(deadline, &panics));
    drop(guard);
    let parked = catch_unwind(AssertUnwindSafe(|| loop {
      reactor.borrow_mut().park(Some(Duration::from_millis(5)));
    }));
    assert!(parked.is_err());
    let woken = waker.wakes.load(SeqCst);
    let guard = ReactorGuard::new(Some(reactor.clone()));
    for (id, timer) in due {
      ReactorHandle::new().deregister_timer(id, timer, None);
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
  fn a_guard_keeps_its_reactor() {
    let waker = count(false);
    let guard = {
      let reactor = reactor();
      ReactorGuard::new(Some(reactor.clone()))
    };
    register(Instant { inner: 5 }, &waker);
    assert_eq!(Arc::strong_count(&waker), 2);
    drop(guard);
    assert_eq!(Arc::strong_count(&waker), 1);
  }

  #[test]
  fn a_worker_knows_that_it_has_many_sockets() {
    use crate::{io_driver::SocketCount, types::Source};
    let sockets = SocketCount::new(2);
    let (first, second) = (reactor(), reactor());
    [&first, &second].map(|r| r.borrow().count_sockets(sockets.clone()));
    let mut pairs: Vec<_> = (0..4).map(|_| mio::net::UnixStream::pair().unwrap()).collect();
    let mut has_many = Vec::new();
    let mut resources = Vec::new();
    // The first gets three, then the second one.
    for (i, (socket, _)) in pairs.iter_mut().enumerate() {
      let _guard = ReactorGuard::new(Some(if i < 3 { first.clone() } else { second.clone() }));
      match ReactorHandle::new().register_io_resource(&mut Source::new(socket), Interest::READABLE) {
        IoResult::Ok(resource) => resources.push(resource),
        IoResult::Err(e) => panic!("{e:?}"),
      }
      has_many.push(ReactorHandle::new().has_many_sockets());
    }
    assert_eq!(has_many, [false, false, true, false]);
    let _guard = ReactorGuard::new(Some(first));
    assert!(!ReactorHandle::new().has_many_sockets());
    for ((socket, _), resource) in pairs.iter_mut().zip(&resources) {
      // SAFETY: once for each, and with its own source.
      let result = unsafe { ReactorHandle::new().deregister_io_resource(resource, &mut Source::new(socket)) };
      assert!(matches!(result, IoResult::Ok(())));
    }
    assert!(!ReactorHandle::new().has_many_sockets());
  }

  #[test]
  fn guards_nest() {
    let (first, second) = (reactor(), reactor());
    let waker = count(false);
    let guard = ReactorGuard::new(Some(first.clone()));
    let timer = |r: &Rc<RefCell<Reactor>>, (_, timer): &(ResourceId, Arc<Timer>)| r.borrow().wheel.owns(timer);
    let inner = ReactorGuard::new(Some(second.clone()));
    assert!(timer(&second, &register(Instant { inner: 5 }, &waker)));
    drop(inner);
    assert!(timer(&first, &register(Instant { inner: 5 }, &waker)));
    drop(guard);
    assert!(with_current_reactor(|_| ()).is_none());
  }

  /// Leaks the first reactor, so Miri needs `-Zmiri-ignore-leaks`.
  #[test]
  fn guards_in_the_wrong_order_panic_and_leave_no_dangling_reactor() {
    let guard = ReactorGuard::new(Some(reactor()));
    let inner = ReactorGuard::new(Some(reactor()));
    assert!(catch_unwind(AssertUnwindSafe(|| drop(guard))).is_err());
    drop(inner);
    let waker = count(false);
    register(Instant { inner: 5 }, &waker);
    assert_eq!(Arc::strong_count(&waker), 2);
  }

  /// Else another timer that has the same place in this wheel would go.
  #[test]
  fn a_returned_timer_of_another_reactor_is_left_alone() {
    let (ours, theirs) = (reactor(), reactor());
    let (our_waker, their_waker) = (count(false), count(false));
    ours.borrow().accept_returned_timers();
    let returned = ours.borrow().registrations.driver().returned_timers().unwrap().clone();
    let deadline = Instant { inner: 1000 };
    let guard = ReactorGuard::new(Some(ours.clone()));
    let mut our_timers: Vec<_> = (0..4).map(|_| register(deadline, &our_waker)).collect();
    drop(guard);
    let guard = ReactorGuard::new(Some(theirs.clone()));
    // More than ours, so that some have a place that no timer of ours has.
    let their_timers: Vec<_> = (0..8).map(|_| register(deadline, &their_waker)).collect();
    drop(guard);
    their_timers.into_iter().for_each(|(id, timer)| returned.push(id, timer));
    let (id, timer) = our_timers.pop().unwrap();
    returned.push(id, timer);
    let old = ours.borrow_mut().deregister_returned();
    assert_eq!(old.len(), 1);
    drop(old);
    assert_eq!(Arc::strong_count(&our_waker), 1 + 3);
    assert_eq!(Arc::strong_count(&their_waker), 1 + 8);
    assert!(our_timers.iter().all(|(_, timer)| ours.borrow().wheel.contains(timer)));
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
        ReactorHandle::new().deregister_timer(id, timer, None);
      }
    }
    let reactor = reactor();
    let _guard = ReactorGuard::new(Some(reactor.clone()));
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
}
