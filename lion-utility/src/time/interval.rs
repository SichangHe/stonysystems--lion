// Trusted combinator: a periodic timer built on the verified Sleep. The verified
// interval_kernel owns the deadline ledger and proves it advances by exactly `period` per
// tick, so ticks do not drift. A tick that comes late may start a new ledger, as the
// `MissedTickBehavior` says. Plain Rust / `verus::trusted`.
#![cfg_attr(verus_keep_ghost, verus::trusted)]

use super::interval_kernel::IntervalKernel;
use super::{Instant, Sleep};
use std::future::Future;
use std::pin::Pin;
use std::task::{ready, Context, Poll};
use std::time::Duration;

/// What to do when a tick comes more than 5 ms late.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum MissedTickBehavior {
  /// Tick at once until all missed ticks are made up for.
  #[default]
  Burst,
  /// The next tick is one period after the late one.
  Delay,
  /// The next tick is at the next multiple of the period after the first tick.
  Skip,
}

const LATE: Duration = Duration::from_millis(5);

#[derive(Debug)]
pub struct Interval {
  sleep: Sleep,
  /// Where the ledger's time, in ns, starts.
  base: Instant,
  ledger: IntervalKernel,
  period: Duration,
  missed_tick_behavior: MissedTickBehavior,
}

fn ns(duration: Duration) -> u64 {
  duration.as_nanos().try_into().unwrap_or(u64::MAX)
}

/// The first tick is at once.
#[track_caller]
pub fn interval(period: Duration) -> Interval {
  interval_at(Instant::now(), period)
}

/// The first tick is at `start`.
#[track_caller]
pub fn interval_at(start: Instant, period: Duration) -> Interval {
  assert!(period > Duration::ZERO, "`period` must be non-zero.");
  Interval {
    sleep: Sleep::new(start),
    base: start,
    ledger: IntervalKernel::new(0, ns(period)),
    period,
    missed_tick_behavior: MissedTickBehavior::default(),
  }
}

impl Interval {
  /// Gives the time that the tick was due. Cancel safe.
  pub async fn tick(&mut self) -> Instant {
    std::future::poll_fn(|cx| self.poll_tick(cx)).await
  }

  pub fn poll_tick(&mut self, cx: &mut Context<'_>) -> Poll<Instant> {
    ready!(Pin::new(&mut self.sleep).poll(cx));
    let due = self.sleep.deadline();
    let now = Instant::now();
    let late = now - due;
    match self.missed_tick_behavior {
      MissedTickBehavior::Delay if late > LATE => self.reset_from(now, self.period),
      MissedTickBehavior::Skip if late > LATE => {
        let since_multiple = late.as_nanos() % self.period.as_nanos();
        // Less than the period, which is less than what the clock cannot express.
        self.reset_from(now, self.period - Duration::from_nanos_u128(since_multiple));
      }
      _ => {
        let next = if self.ledger.deadline.checked_add(self.ledger.period).is_some() {
          self.base.checked_add(Duration::from_nanos(self.ledger.tick_step()))
        } else {
          None
        };
        self.sleep.set_deadline(next.unwrap_or_else(Instant::far_future));
      }
    }
    Poll::Ready(due)
  }

  /// The next tick is one period from now.
  pub fn reset(&mut self) {
    self.reset_after(self.period);
  }

  pub fn reset_immediately(&mut self) {
    self.reset_at(Instant::now());
  }

  pub fn reset_after(&mut self, after: Duration) {
    self.reset_from(Instant::now(), after);
  }

  fn reset_from(&mut self, now: Instant, after: Duration) {
    self.reset_at(now.checked_add(after).unwrap_or_else(Instant::far_future));
  }

  pub fn reset_at(&mut self, deadline: Instant) {
    self.base = deadline;
    self.ledger = IntervalKernel::new(0, ns(self.period));
    self.sleep.set_deadline(deadline);
  }

  pub fn missed_tick_behavior(&self) -> MissedTickBehavior {
    self.missed_tick_behavior
  }

  pub fn set_missed_tick_behavior(&mut self, behavior: MissedTickBehavior) {
    self.missed_tick_behavior = behavior;
  }

  pub fn period(&self) -> Duration {
    self.period
  }
}

impl std::fmt::Debug for IntervalKernel {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    f.debug_struct("IntervalKernel").field("deadline", &self.deadline).finish()
  }
}

#[cfg(test)]
mod tests {
  use super::*;
  use std::task::Waker;

  /// The deadline after n ticks is the first one plus n periods, also if the ticks are late.
  /// All are in the past, so that no `Sleep` needs a reactor.
  #[test]
  fn late_ticks_do_not_move_later_ones() {
    let start = Instant::now();
    std::thread::sleep(Duration::from_millis(10));
    let period = Duration::from_micros(1500);
    let mut interval = interval_at(start, period);
    let mut cx = Context::from_waker(Waker::noop());
    for n in 0..4 {
      assert_eq!(interval.poll_tick(&mut cx), Poll::Ready(start + n * period));
    }
  }
}
