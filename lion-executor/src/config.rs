use vstd::prelude::*;

verus! {

#[derive(Debug, Clone, Copy)]
pub struct RuntimeConfig {
  pub event_interval: usize,
  pub look_interval: usize,
  pub batch: usize,
}

} // end verus!

impl Default for RuntimeConfig {
  fn default() -> Self {
  Self {
    event_interval: 128,
    look_interval: 61,
    batch: 128,
  }
  }
}
