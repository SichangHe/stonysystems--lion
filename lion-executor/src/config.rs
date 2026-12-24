use vstd::prelude::*;

verus! {

#[derive(Debug, Clone, Copy)]
pub struct RuntimeConfig {
  pub event_interval: usize,
  /// How many tasks a steal takes at most. 0: this worker never steals.
  pub steal_limit: usize,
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
    steal_limit: limit_from_env(),
  }
  }
}

/// Only for measurements: `LION_STEAL_LIMIT`, where 0 switches stealing off. `RuntimeBuilder::steal_limit` and `never_steal` go before it.
fn limit_from_env() -> usize {
  static LIMIT: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
  *LIMIT.get_or_init(|| match std::env::var("LION_STEAL_LIMIT") {
    Ok(n) => n.parse().expect("LION_STEAL_LIMIT is no number"),
    Err(_) => 128,
  })
}
