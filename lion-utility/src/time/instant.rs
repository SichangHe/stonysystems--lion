#![cfg_attr(verus_keep_ghost, verus::trusted)]
//! `std::time::Instant` on the runtime's clock, with differences that do not panic, as Tokio's.

use std::fmt;
use std::ops::{Add, AddAssign, Sub, SubAssign};
use std::time::Duration;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Instant(std::time::Instant);

impl Instant {
  pub fn now() -> Self {
    Instant(lion_reactor::clock::now())
  }

  pub fn from_std(instant: std::time::Instant) -> Self {
    Instant(instant)
  }

  pub fn into_std(self) -> std::time::Instant {
    self.0
  }

  /// About 30 years from now, for what the clock cannot express.
  pub(crate) fn far_future() -> Self {
    Self::now() + Duration::from_secs(86400 * 365 * 30)
  }

  /// Zero if `earlier` is later.
  pub fn duration_since(&self, earlier: Instant) -> Duration {
    self.0.saturating_duration_since(earlier.0)
  }

  pub fn checked_duration_since(&self, earlier: Instant) -> Option<Duration> {
    self.0.checked_duration_since(earlier.0)
  }

  pub fn saturating_duration_since(&self, earlier: Instant) -> Duration {
    self.0.saturating_duration_since(earlier.0)
  }

  pub fn elapsed(&self) -> Duration {
    Self::now().duration_since(*self)
  }

  pub fn checked_add(&self, duration: Duration) -> Option<Instant> {
    self.0.checked_add(duration).map(Instant)
  }

  pub fn checked_sub(&self, duration: Duration) -> Option<Instant> {
    self.0.checked_sub(duration).map(Instant)
  }
}

impl From<std::time::Instant> for Instant {
  fn from(instant: std::time::Instant) -> Self {
    Instant(instant)
  }
}

impl From<Instant> for std::time::Instant {
  fn from(instant: Instant) -> Self {
    instant.0
  }
}

impl Add<Duration> for Instant {
  type Output = Instant;

  fn add(self, duration: Duration) -> Instant {
    Instant(self.0 + duration)
  }
}

impl AddAssign<Duration> for Instant {
  fn add_assign(&mut self, duration: Duration) {
    self.0 += duration;
  }
}

impl Sub for Instant {
  type Output = Duration;

  fn sub(self, earlier: Instant) -> Duration {
    self.duration_since(earlier)
  }
}

impl Sub<Duration> for Instant {
  type Output = Instant;

  fn sub(self, duration: Duration) -> Instant {
    Instant(self.0 - duration)
  }
}

impl SubAssign<Duration> for Instant {
  fn sub_assign(&mut self, duration: Duration) {
    self.0 -= duration;
  }
}

impl fmt::Debug for Instant {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    self.0.fmt(f)
  }
}
