use std::sync::OnceLock;
use vstd::prelude::*;

verus! {

#[derive(Debug, Clone, Copy)]
pub struct RuntimeConfig {
  pub event_interval: usize,
  /// How many tasks a steal takes at most. 0: this worker never steals.
  pub steal_limit: usize,
  /// A task that comes to a busy worker wakes a sleeping one only if more than so many tasks wait there then, itself included.
  /// `None`: see `default_wake_limit`.
  pub wake_limit: Option<usize>,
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
    wake_limit: None,
  }
  }
}

/// What `RuntimeBuilder::wake_limit` is if neither the program nor `LION_WAKE_LIMIT` sets it.
pub const DEFAULT_WAKE_LIMIT: usize = 1;

/// `LION_WAKE_LIMIT`, read once, or `DEFAULT_WAKE_LIMIT`. Only for workers that steal and have no limit of their own.
pub(crate) fn default_wake_limit() -> usize {
  static LIMIT: OnceLock<usize> = OnceLock::new();
  *LIMIT.get_or_init(|| match std::env::var_os("LION_WAKE_LIMIT") {
    Some(n) => n.to_str().and_then(|n| n.parse().ok()).expect("LION_WAKE_LIMIT must be a number"),
    None => DEFAULT_WAKE_LIMIT,
  })
}
