#![cfg_attr(verus_keep_ghost, verus::trusted)]

use crate::reactor::Reactor;
use crate::reactor::enter::with_current_reactor;
use crate::io_resource::{IoResource, Seen};
use crate::types::{Instant, Interest, IoResult, ResourceId, Source, Waker};
use lion_timer_wheel::Timer;
use std::cell::Cell;
use std::sync::Arc;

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
      .expect("ReactorHandle used outside reactor context")
  }

  /// Also works where the resource's reactor is not the current one, or is gone.
  ///
  /// `source` must be what `resource` was registered with, and a resource must be deregistered
  /// only once: the reactor's proofs need that, and else sockets lose events.
  pub fn deregister_io_resource(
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
      None => resource.driver().deregister(resource, source),
    }
  }

  /// Fails on another thread than that of the resource's reactor, which could miss an event there
  /// between the last attempt and this call, and then never wake.
  ///
  /// `seen` is the look that found the resource not ready. Wakes at once if an event came since, as code
  /// that the caller ran may have parked the reactor.
  pub fn set_waker(&self, seen: Seen<'_>, interest: Interest, waker: Waker) -> std::io::Result<()> {
    let resource = seen.resource();
    let mut waker = Some(waker);
    // All wakers are dropped when nothing borrows the reactor: that can run any code.
    let old_wakers = with_current_reactor(|reactor| {
      let ours = Arc::ptr_eq(reactor.registrations.driver(), resource.driver());
      (ours || resource.driver().is_of_this_thread())
        .then(|| reactor.set_waker(resource, interest, waker.take().unwrap()))
    });
    let old_wakers = old_wakers.flatten();
    if old_wakers.is_none() {
      assert!(!resource.driver().is_of_this_thread(), "ReactorHandle used outside reactor context");
      resource.assume_ready(interest);
      return Err(std::io::Error::new(
        std::io::ErrorKind::Unsupported,
        "this Lion socket belongs to a runtime on another thread and cannot wait here. Use it in a task of that \
         runtime, or make it in the runtime that uses it, for example from a std socket with `from_std`",
      ));
    }
    // If a destructor parks the reactor, an event from then finds the new waker.
    drop(old_wakers);
    seen.wake_if_event_since(interest);
    Ok(())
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
      .expect("ReactorHandle used outside reactor context");
    result
  }

  /// A timer of another reactor stays there until its time.
  #[inline]
  pub fn deregister_timer(&self, id: ResourceId, timer: Arc<Timer>) {
    // What this returns is dropped when nothing borrows the reactor: it may hold the last
    // reference to a waker.
    let _old = with_current_reactor(|reactor| {
      if reactor.wheel.owns(&timer) { reactor.deregister_timer(id, timer) } else { None }
    });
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
}
