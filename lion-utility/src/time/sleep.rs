//! A `Future` over a timer of the reactor.

use std::future::Future;
use std::pin::Pin;
use std::task::{Context, Poll};
use crate::time::Instant;
use lion_reactor::{Instant as Tick, IoResult, ReactorHandle, ResourceId, Timer, Waker};
use std::time::Duration;
use std::sync::Arc;

pub struct Sleep {
  deadline: Instant,
  /// The deadline in the reactor's time, rounded up to its ticks of 1 ms.
  tick: Tick,
  /// The timer registered last, with its id.
  timer: Option<(ResourceId, Arc<Timer>)>,
}

impl Sleep {
  pub(crate) fn new(deadline: Instant) -> Self {
    Sleep { deadline, tick: Tick::not_before(deadline.into_std()), timer: None }
  }

  pub fn deadline(&self) -> Instant {
    self.deadline
  }

  pub fn is_elapsed(&self) -> bool {
    Instant::now() >= self.deadline
  }

  #[inline]
  fn release_timer(&mut self) {
    if let Some((rid, timer)) = self.timer.take() {
      if let Some((rid, timer)) = ReactorHandle::new().deregister_timer(rid, timer) {
        lion_executor::give_back_timer(rid, timer);
      }
    }
  }

  pub fn reset(self: Pin<&mut Self>, deadline: Instant) {
    self.get_mut().set_deadline(deadline);
  }

  /// As `reset`. Nothing here is pinned.
  pub(crate) fn set_deadline(&mut self, deadline: Instant) {
    self.release_timer();
    self.deadline = deadline;
    self.tick = Tick::not_before(deadline.into_std());
  }
}

impl std::fmt::Debug for Sleep {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    f.debug_struct("Sleep").field("deadline", &self.deadline).finish_non_exhaustive()
  }
}

/// Sleeps until `duration` has elapsed, and up to about 1 ms more. Zero does not sleep.
///
/// # Panics
///
/// Polling the returned `Sleep` panics if the reactor refuses the timer
/// registration before the deadline: with no
/// wake source, completing early or suspending forever would both be unsound.
/// This matches Tokio's time-driver failure semantics.
pub fn sleep(duration: Duration) -> Sleep {
  let now = Instant::now();
  if duration.is_zero() {
    return Sleep { deadline: now, tick: Tick { inner: 0 }, timer: None };
  }
  Sleep::new(now.checked_add(duration).unwrap_or_else(Instant::far_future))
}

/// Sleeps until `deadline`. Same panic contract as [`sleep`].
pub fn sleep_until(deadline: Instant) -> Sleep {
  Sleep::new(deadline)
}

impl Future for Sleep {
  type Output = ();

  fn poll(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<()> {
    let this = self.get_mut();
    // Park-cycle cached clock (== wheel.elapsed == max logged timestamp):
    // avoids a clock_gettime per poll. Deciding against an older clock can
    // only delay completion by at most one reactor cycle — never early — and
    // `deadline > cached` implies register_timer's `deadline > elapsed`
    // precondition exactly. Falls back to the real clock before first park.
    let now = ReactorHandle::cached_now().unwrap_or_else(Tick::now);

    if now.inner >= this.tick.inner {
      return Poll::Ready(());
    }
    // Each time, as the waker may be another one.
    this.release_timer();
    match ReactorHandle::new().register_timer(this.tick, Waker::from_std(cx.waker().clone())) {
      IoResult::Ok(timer) => this.timer = Some(timer),
      // Nothing would wake it.
      IoResult::Err(_) => panic!("lion: reactor timer registration failed"),
    }
    Poll::Pending
  }
}

impl Drop for Sleep {
  fn drop(&mut self) {
    self.release_timer();
  }
}
