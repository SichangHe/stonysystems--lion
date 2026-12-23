// Thin trusted glue: wraps the verified SleepKernel as a real Future. This whole
// module is the genuine trust boundary (Pin/Waker, the real reactor calls, the
// system clock) — marked `verus::trusted` under Verus (like the reactor's own
// trusted leaves) and plain Rust under cargo. All invariant maintenance lives in
// the kernel (the verified `poll_step` / `drop_step`); this layer only performs
// the real reactor effects and feeds their results back.
#![cfg_attr(verus_keep_ghost, verus::trusted)]

use lion_executor::coop;
use std::future::Future;
use std::pin::Pin;
use std::task::{Context, Poll};
use crate::time::Instant;
use lion_reactor::{Instant as Tick, IoResult, ReactorHandle, ResourceId, ReturnedTimers, Timer, Waker};
use std::time::Duration;
use std::sync::Arc;
use crate::time::sleep::kernel::{SleepKernel, SleepAction};

pub struct Sleep {
  deadline: Instant,
  /// Has the deadline in the reactor's time, rounded up to its ticks of 1 ms.
  kernel: SleepKernel,
  /// The timer registered last, with its id and where another thread returns it.
  timer: Option<(ResourceId, Arc<Timer>, Option<Arc<ReturnedTimers>>)>,
}

impl Sleep {
  pub(crate) fn new(deadline: Instant) -> Self {
    let tick = Tick::not_before(deadline.into_std());
    Sleep { deadline, kernel: SleepKernel::new(tick.inner), timer: None }
  }

  pub fn deadline(&self) -> Instant {
    self.deadline
  }

  pub fn is_elapsed(&self) -> bool {
    Instant::now() >= self.deadline
  }

  #[inline]
  fn release_timer(&mut self) {
    if let Some((rid, timer, home)) = self.timer.take() {
      ReactorHandle::new().deregister_timer(rid, timer, home);
    }
  }

  pub fn reset(self: Pin<&mut Self>, deadline: Instant) {
    self.get_mut().set_deadline(deadline);
  }

  /// As `reset`. Nothing here is pinned.
  pub(crate) fn set_deadline(&mut self, deadline: Instant) {
    self.release_timer();
    self.deadline = deadline;
    self.kernel.reset_step(Tick::not_before(deadline.into_std()).inner);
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
/// registration before the deadline (the kernel's `Fail` decision): with no
/// wake source, completing early or suspending forever would both be unsound.
/// This matches Tokio's time-driver failure semantics.
pub fn sleep(duration: Duration) -> Sleep {
  let now = Instant::now();
  if duration.is_zero() {
    return Sleep { deadline: now, kernel: SleepKernel::new(0), timer: None };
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
    coop::limited(cx, coop::CHEAP, |cx| {
      let this = self.get_mut();
      // Park-cycle cached clock (== wheel.elapsed == max logged timestamp):
      // avoids a clock_gettime per poll. Deciding against an older clock can
      // only delay completion by at most one reactor cycle — never early — and
      // `deadline > cached` implies register_timer's `deadline > elapsed`
      // precondition exactly. Falls back to the real clock before first park.
      let now = ReactorHandle::cached_now().unwrap_or_else(Tick::now);

      // Observe the real clock + register result; the kernel decides Suspend/Complete.
      let reg: Option<u64> = if now.inner >= this.kernel.deadline {
        None
      } else {
        let handle = ReactorHandle::new();
        this.release_timer();
        // NOTE: logically this should be `reactor_waker(cx)`, so that
        // a timer expiry reaches the executor through the ReactorWake queue like every
        // other reactor-owned wakeup — that is what `net::tcp` and `net::udp` do when
        // they register with the reactor. Registering the task's own waker here instead
        // is a deliberate deviation kept from performance tuning of the Sleep path; it
        // is not a design change. The wakeup is unaffected: a `WakeSource::Task` wake
        // lands in the TaskWake queue, which the executor drains at the same points it
        // drains the ReactorWake queue (`next_task` and `park`), so the expiry still
        // wakes the task.
        let waker = Waker::from_std(cx.waker().clone());
        let deadline = Tick { inner: this.kernel.deadline };
        match handle.register_timer(deadline, waker) {
          IoResult::Ok((rid, timer, home)) => {
            this.timer = Some((rid, timer, home));
            Some(rid.0)
          }
          IoResult::Err(_) => None,
        }
      };

      match this.kernel.poll_step(now.inner, reg) {
        SleepAction::Suspend => Poll::Pending,
        SleepAction::Complete => Poll::Ready(()),
        // Deadline not reached but the reactor refused the timer registration:
        // there is no wake source, so neither Pending (lost wakeup) nor Ready
        // (early completion) is sound — matching Tokio's time-driver failure
        // semantics, panic.
        SleepAction::Fail => panic!("lion: reactor timer registration failed"),
      }
    })
  }
}

impl Drop for Sleep {
  fn drop(&mut self) {
    self.release_timer();
    self.kernel.drop_step();
  }
}
