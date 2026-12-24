use vstd::prelude::*;

verus! {

#[derive(Debug, Clone, Copy)]
pub struct RuntimeConfig {
  pub event_interval: usize,
  /// How many tasks a steal takes at most. 0: this worker never steals.
  pub steal_limit: usize,
}

} // end verus!

impl Default for RuntimeConfig {
  fn default() -> Self {
  Self {
    event_interval: 128,
    steal_limit: 128,
  }
  }
}
