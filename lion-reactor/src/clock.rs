#![cfg_attr(verus_keep_ghost, verus::trusted)]
//! The clock of each runtime, which tests can pause and set forward. It never goes back.

use crate::handle::forget_cached_now;
use std::cell::RefCell;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};
use std::time::{Duration, Instant};

/// Until a clock is paused, all of them show the real time, and nobody looks at them.
static WAS_PAUSED: AtomicBool = AtomicBool::new(false);

thread_local! {
  static CURRENT: RefCell<Option<Arc<Clock>>> = const { RefCell::new(None) };
}

pub struct Clock {
  can_pause: bool,
  state: Mutex<State>,
}

struct State {
  /// The time when it was last paused, resumed or set forward.
  base: Instant,
  /// When it was last resumed, in real time. `None` while it is paused.
  running_since: Option<Instant>,
  /// `Busy`s that live.
  n_busy: usize,
}

impl Clock {
  /// Panics if it should start paused but cannot pause.
  pub fn new(can_pause: bool, start_paused: bool) -> Arc<Self> {
    // Ticks count from there: no clock may show an earlier time.
    crate::types::start();
    let now = Instant::now();
    let state = Mutex::new(State { base: now, running_since: Some(now), n_busy: 0 });
    let clock = Clock { can_pause, state };
    if start_paused {
      clock.pause().unwrap_or_else(|e| panic!("{e}"));
    }
    Arc::new(clock)
  }

  fn state(&self) -> MutexGuard<'_, State> {
    self.state.lock().unwrap_or_else(PoisonError::into_inner)
  }

  fn now(&self) -> Instant {
    let state = self.state();
    state.base + state.running_since.map_or(Duration::ZERO, |since| since.elapsed())
  }

  fn pause(&self) -> Result<(), &'static str> {
    if !self.can_pause {
      return Err("time can only be paused in a runtime of one thread");
    }
    let now = self.now();
    let mut state = self.state();
    if state.running_since.is_none() {
      return Err("time is already frozen");
    }
    WAS_PAUSED.store(true, Ordering::Relaxed);
    // At the start of a tick, so that timers end exactly when time is set forward to them.
    state.base = crate::types::Instant::not_before(now).into_std();
    state.running_since = None;
    Ok(())
  }

  fn resume(&self) -> Result<(), &'static str> {
    let mut state = self.state();
    if state.running_since.is_some() {
      return Err("time is not frozen");
    }
    state.running_since = Some(Instant::now());
    Ok(())
  }

  fn advance(&self, duration: Duration) -> Result<(), &'static str> {
    let mut state = self.state();
    if state.running_since.is_some() {
      return Err("time is not frozen");
    }
    state.base = state.base.checked_add(duration).ok_or("time cannot be advanced that far")?;
    Ok(())
  }

  /// While the result lives, a paused clock is not set forward by itself. When the last one goes,
  /// `wake` must end the runtime's park, so that it goes on.
  pub fn busy<F: Fn()>(self: &Arc<Self>, wake: F) -> Busy<F> {
    self.state().n_busy += 1;
    Busy { clock: self.clone(), wake }
  }
}

pub struct Busy<F: Fn()> {
  clock: Arc<Clock>,
  wake: F,
}

impl<F: Fn()> Drop for Busy<F> {
  fn drop(&mut self) {
    let mut state = self.clock.state();
    state.n_busy -= 1;
    let may_go_on = state.n_busy == 0 && state.running_since.is_none();
    drop(state);
    if may_go_on {
      (self.wake)();
    }
  }
}

/// While it lives, its clock is the current one.
pub struct ClockGuard {
  previous: Option<Arc<Clock>>,
}

impl ClockGuard {
  pub fn new(clock: Arc<Clock>) -> Self {
    // Another clock's time may be ahead of this one, and would end sleeps early.
    forget_cached_now();
    ClockGuard { previous: swap(Some(clock)) }
  }
}

impl Drop for ClockGuard {
  fn drop(&mut self) {
    drop(swap(self.previous.take()));
    // Nor put the earlier one back: the reactor may have parked since.
    forget_cached_now();
  }
}

/// Does nothing while the thread ends.
fn swap(clock: Option<Arc<Clock>>) -> Option<Arc<Clock>> {
  CURRENT.try_with(|current| current.replace(clock)).ok().flatten()
}

fn with_current<R>(f: impl FnOnce(&Clock) -> R) -> Option<R> {
  CURRENT.try_with(|current| current.borrow().as_deref().map(f)).ok().flatten()
}

/// The time of the current clock, or the real one.
#[inline]
pub fn now() -> Instant {
  if !WAS_PAUSED.load(Ordering::Relaxed) {
    return Instant::now();
  }
  with_current(Clock::now).unwrap_or_else(Instant::now)
}

#[track_caller]
fn change(f: impl FnOnce(&Clock) -> Result<(), &'static str>) {
  with_current(f).unwrap_or(Err("time cannot be frozen from outside a runtime")).unwrap_or_else(|e| panic!("{e}"))
}

/// Stops the time that timers and `time::Instant` see. When nothing else is left to do, the
/// runtime sets it forward to the next timer, except while closures of `spawn_blocking` run.
///
/// Panics outside a runtime, in one of several threads, or if time is already paused.
#[track_caller]
pub fn pause() {
  change(Clock::pause);
}

/// Panics if time is not paused.
#[track_caller]
pub fn resume() {
  change(Clock::resume);
}

/// Panics if time is not paused.
#[track_caller]
pub fn advance(duration: Duration) {
  change(|clock| clock.advance(duration));
}

/// Whether the current clock is paused and nothing is `Busy`.
pub fn advances_when_idle() -> bool {
  WAS_PAUSED.load(Ordering::Relaxed)
    && with_current(|clock| {
      let state = clock.state();
      state.running_since.is_none() && state.n_busy == 0
    }) == Some(true)
}

/// Does nothing if the clock is not paused or is already there.
pub fn advance_to(time: Instant) {
  with_current(|clock| {
    let mut state = clock.state();
    if state.running_since.is_none() {
      state.base = state.base.max(time);
    }
  });
}
