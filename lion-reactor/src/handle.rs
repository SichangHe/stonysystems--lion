#![cfg_attr(verus_keep_ghost, verus::trusted)]

use crate::reactor::Reactor;
use crate::reactor::enter::with_current_reactor;
use crate::io_resource::IoResource;
use crate::types::{Instant, Interest, IoResult, ResourceId, Source, Waker};
use lion_timer_wheel::{Entry, Timer};
use std::cell::Cell;
use std::sync::{Arc, Mutex};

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
#[derive(Default)]
pub struct ReturnedTimers(Mutex<Vec<(ResourceId, Arc<Timer>)>>);

impl ReturnedTimers {
  pub fn push(&self, id: ResourceId, timer: Arc<Timer>) {
    self.0.lock().unwrap().push((id, timer));
  }
}

thread_local! {
  /// For the current reactor. Only runtimes whose tasks move between threads set it.
  /// Null, or from the `Arc` in a `ReactorGuard`. An `Option<Arc>` here would need a destructor, and
  /// each sleep would check whether that is registered.
  static RETURNED_TIMERS: Cell<*const ReturnedTimers> = const { Cell::new(std::ptr::null()) };
}

#[cold]
fn return_timer(id: ResourceId, timer: Arc<Timer>, home: Option<Arc<ReturnedTimers>>) {
  if let Some(home) = home {
    home.push(id, timer);
  }
}

/// For `ReactorGuard`, which keeps what `returned` points to. Returns the previous one.
pub(crate) fn replace_returned_timers(returned: *const ReturnedTimers) -> *const ReturnedTimers {
  RETURNED_TIMERS.replace(returned)
}

impl Reactor {
  /// Leaves a timer of another reactor alone. Drop the result when nothing borrows the reactor: it
  /// has wakers, and dropping those can run any code.
  #[must_use]
  pub fn deregister_returned(&mut self, returned: &ReturnedTimers) -> Vec<Entry> {
    let timers = std::mem::take(&mut *returned.0.lock().unwrap());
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

  /// Also works where the resource's reactor is not the current one.
  pub fn set_waker(&self, resource: &IoResource, interest: Interest, waker: Waker) {
    // The old wakers are dropped when nothing borrows the reactor: that can run any code.
    let mut waker = Some(waker);
    let old_wakers = with_current_reactor(|reactor| {
      let ours = Arc::ptr_eq(reactor.registrations.driver(), resource.driver());
      ours.then(|| reactor.set_waker(resource, interest, waker.take().unwrap()))
    });
    if let None = old_wakers.flatten() {
      resource.set_waker_elsewhere(interest, waker.take().unwrap());
    }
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
      let mut old_waker = None;
      let timer = match reactor.pending_deregister.take() {
        Some((id, timer)) => {
          debug_assert!(reactor.wheel.owns(&timer));
          match reactor.wheel.get(&timer).map(|entry| entry.deadline) {
            Some(d) if d == deadline.inner => {
              let (result, old_waker) = reactor.renew_timer(id, &timer, deadline, waker);
              return match result {
                IoResult::Ok(id) => (IoResult::Ok((id, timer)), old_waker),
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
        IoResult::Ok(id) => IoResult::Ok((id, timer)),
        IoResult::Err(e) => IoResult::Err(e),
      };
      (result, old_waker)
    })
      .expect(NO_REACTOR);
    result
  }

  /// Where to return a timer that is registered here now.
  #[inline]
  pub fn returned_timers(&self) -> Option<Arc<ReturnedTimers>> {
    let returned = RETURNED_TIMERS.get();
    (!returned.is_null()).then(|| {
      // SAFETY: from an `Arc` that is still in its guard.
      unsafe {
        Arc::increment_strong_count(returned);
        Arc::from_raw(returned)
      }
    })
  }

  /// A timer of another reactor stays there until its time, or until it is in that reactor's
  /// `ReturnedTimers`: `home`.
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
    if let Some(timer) = timer {
      return_timer(id, timer, home);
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
    let returned = Arc::new(ReturnedTimers::default());
    let deadline = Instant { inner: 1000 };
    let guard = ReactorGuard::with_returned_timers(Some(ours.clone()), Some(returned.clone()));
    let mut our_timers: Vec<_> = (0..4).map(|_| register(deadline, &our_waker)).collect();
    drop(guard);
    let guard = ReactorGuard::new(Some(theirs.clone()));
    // More than ours, so that some have a place that no timer of ours has.
    let their_timers: Vec<_> = (0..8).map(|_| register(deadline, &their_waker)).collect();
    drop(guard);
    their_timers.into_iter().for_each(|(id, timer)| returned.push(id, timer));
    let (id, timer) = our_timers.pop().unwrap();
    returned.push(id, timer);
    let old = ours.borrow_mut().deregister_returned(&returned);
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
