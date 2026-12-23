#![cfg_attr(verus_keep_ghost, verus::trusted)]

use lion_reactor::clock;
pub use lion_reactor::clock::{pause, resume};
use std::time::Duration;

/// Sets paused time forward at once, and lets the other tasks run. Does not wait for the timers
/// that it passes: a `sleep` does.
///
/// Panics if time is not paused.
pub async fn advance(duration: Duration) {
  clock::advance(duration);
  crate::yield_now().await;
}
