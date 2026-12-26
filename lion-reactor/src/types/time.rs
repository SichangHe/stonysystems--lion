use vstd::prelude::*;
use crate::spec::types::{InstantView, DurationView};

verus! {

#[derive(Debug, Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Duration {
  pub inner: u64,
}

#[derive(Debug, Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Instant {
  pub inner: u64,
}

impl View for Duration {
  type V = DurationView;

  open spec fn view(&self) -> DurationView {
    self.inner as int
  }
}

impl DeepView for Duration {
  type V = DurationView;

  open spec fn deep_view(&self) -> DurationView {
    self.inner as int
  }
}

impl View for Instant {
  type V = InstantView;

  open spec fn view(&self) -> InstantView {
    self.inner as int
  }
}

impl DeepView for Instant {
  type V = InstantView;

  open spec fn deep_view(&self) -> InstantView {
    self.inner as int
  }
}

impl Duration {
  pub fn from_millis(millis: u64) -> (r: Self)
    ensures r.inner == millis,
  {
    Duration { inner: millis }
  }

  // Saturating: secs beyond u64::MAX/1000 clamp to u64::MAX ms (same saturating
  // style as Instant::add/sub). Verified — the multiplication cannot overflow.
  pub fn from_secs(secs: u64) -> Self {
    if secs > u64::MAX / 1000 {
      Duration { inner: u64::MAX }
    } else {
      Duration { inner: secs * 1000 }
    }
  }

  pub fn as_millis(&self) -> (r: u64)
    ensures r == self.inner,
  {
    self.inner
  }

  #[verifier::external_body]
  pub fn from_std(std_duration: std::time::Duration) -> Self {
    Duration { inner: whole_millis(std_duration) }
  }
}

impl Instant {
  #[verifier::external_body]
  pub fn now() -> Self {
    Instant { inner: start().elapsed().as_millis() as u64 }
  }

  #[verifier::external_body]
  pub fn elapsed(&self) -> Duration {
    let now = Self::now();
    Duration { inner: now.inner.saturating_sub(self.inner) }
  }
}

impl std::ops::Add<Duration> for Instant {
  type Output = Instant;

  #[verifier::external_body]
  fn add(self, duration: Duration) -> Instant {
    Instant { inner: self.inner.saturating_add(duration.inner) }
  }
}

impl std::ops::Sub<Duration> for Instant {
  type Output = Instant;

  #[verifier::external_body]
  fn sub(self, duration: Duration) -> Instant {
    Instant { inner: self.inner.saturating_sub(duration.inner) }
  }
}

}

/// The largest `u64` for a duration that has more: that is longer than the clock runs.
fn whole_millis(d: std::time::Duration) -> u64 {
  u64::try_from(d.as_millis()).unwrap_or(u64::MAX)
}

/// Where `Instant` counts from.
fn start() -> std::time::Instant {
  static START: std::sync::OnceLock<std::time::Instant> = std::sync::OnceLock::new();
  *START.get_or_init(std::time::Instant::now)
}

impl Instant {
  /// The first tick that is not before `t`: once `now()` gives it, `t` has passed.
  pub fn not_before(t: std::time::Instant) -> Self {
    let since_start = t.saturating_duration_since(start());
    let ms = u64::from(since_start.subsec_nanos().div_ceil(1_000_000));
    Instant { inner: since_start.as_secs().saturating_mul(1000).saturating_add(ms) }
  }
}

impl From<std::time::Duration> for Duration {
  fn from(d: std::time::Duration) -> Self {
    Duration { inner: whole_millis(d) }
  }
}

impl From<Duration> for std::time::Duration {
  fn from(d: Duration) -> Self {
    std::time::Duration::from_millis(d.inner)
  }
}

impl std::ops::Add<std::time::Duration> for Instant {
  type Output = Instant;

  fn add(self, duration: std::time::Duration) -> Instant {
    Instant { inner: self.inner.saturating_add(whole_millis(duration)) }
  }
}

impl std::ops::Sub<std::time::Duration> for Instant {
  type Output = Instant;

  fn sub(self, duration: std::time::Duration) -> Instant {
    Instant { inner: self.inner.saturating_sub(whole_millis(duration)) }
  }
}

impl std::ops::AddAssign<std::time::Duration> for Instant {
  fn add_assign(&mut self, duration: std::time::Duration) {
    self.inner = self.inner.saturating_add(whole_millis(duration));
  }
}

#[cfg(test)]
mod tests {
  use super::{Duration, Instant};

  /// 2^64 ms and a bit more must not become that bit.
  #[test]
  fn a_duration_beyond_the_largest_does_not_wrap_round() {
    let largest = std::time::Duration::from_millis(u64::MAX);
    let ms = std::time::Duration::from_millis(1);
    let start = Instant { inner: 7 };
    for (d, millis) in [
      (5 * ms, 5),
      (largest - ms, u64::MAX - 1),
      (largest, u64::MAX),
      (largest + ms, u64::MAX),
      (largest + 6 * ms, u64::MAX),
      (std::time::Duration::MAX, u64::MAX),
    ] {
      assert_eq!([Duration::from_std(d).inner, Duration::from(d).inner], [millis; 2], "{d:?}");
      let mut later = start;
      later += d;
      assert_eq!([(start + d).inner, later.inner], [millis.saturating_add(7); 2], "{d:?}");
      assert_eq!((start - d).inner, 7u64.saturating_sub(millis), "{d:?}");
    }
  }
}
