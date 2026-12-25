use vstd::prelude::*;

verus! {

#[derive(Debug, Clone, Copy)]
pub struct RuntimeConfig {
  pub event_interval: usize,
  /// How many tasks a steal takes at most. 0: this worker never steals.
  pub steal_limit: usize,
  /// A task that comes to a busy worker wakes a sleeping one only if more than so many tasks wait there then, itself included.
  pub wake_limit: usize,
  /// For the tasks of one busy worker, a sleeping one is woken at most once in so many of its ticks. 0: no such limit.
  pub wake_every: u32,
}

impl RuntimeConfig {
  /// How many stolen tasks a worker of a runtime of `n` has space for when it starts, so that nothing grows while the lock of a queue is held.
  /// Less than a higher limit: steals of so many are rare.
  pub fn room_for_loot(&self, n: usize) -> usize {
    if n <= 1 { 0 } else if self.steal_limit < 1024 { self.steal_limit } else { 1024 }
  }
}

} // end verus!

impl Default for RuntimeConfig {
  fn default() -> Self {
  Self {
    event_interval: 128,
    steal_limit: 128,
    wake_limit: from_env("LION_WAKE_LIMIT") as usize,
    wake_every: from_env("LION_WAKE_EVERY"),
  }
  }
}

/// Only for the trial: so that one build serves all measurements. 0 if it is not set.
fn from_env(name: &str) -> u32 {
  std::env::var(name).map_or(0, |n| n.parse().unwrap_or_else(|_| panic!("{name} is no number")))
}
