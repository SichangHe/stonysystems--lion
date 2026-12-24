pub mod tick_polls_if_runnable;
pub mod tick_has_park;
pub mod looks_at_global_queue;
pub mod fifo_task_selection;
pub mod valid_task_polling;

use vstd::prelude::*;
use crate::executor::spec::log::Log;
use crate::framework::local_liveness::*;
use crate::framework::action_safety::*;

verus! {

/// The numbers a runtime is built with. The proofs never fix them.
pub ghost struct Numbers {
  /// The worker looks at the global queue before the local one every `every` turns.
  pub every: nat,
  /// How many turns a tick has.
  pub per_tick: nat,
}

impl Numbers {
  /// With `every == 1`, tasks from the global queue could hold up the local ones forever.
  pub open spec fn fair(self) -> bool {
    self.every >= 2 && self.per_tick >= 1
  }
}

pub open spec fn executor_local_liveness_inv(l: Log) -> bool {
  local_liveness_satisfied(tick_polls_if_runnable::tick_polls_if_runnable(), l)
}

pub open spec fn executor_action_safety_inv(l: Log) -> bool {
  action_safety_satisfied(fifo_task_selection::fifo_task_selection(), l) &&
  action_safety_satisfied(valid_task_polling::valid_task_polling(), l) &&
  action_safety_satisfied(tick_has_park::tick_has_park(), l) &&
  action_safety_satisfied(looks_at_global_queue::takes_only_waiting_yields(), l)
}

/// How often the worker looks at the global queue.
pub open spec fn executor_looks_inv(l: Log, c: Numbers) -> bool {
  action_safety_satisfied(looks_at_global_queue::tick_looks_at_global(c.per_tick), l) &&
  action_safety_satisfied(looks_at_global_queue::looks_first_often(c.every), l) &&
  action_safety_satisfied(looks_at_global_queue::looks_first_rarely(c.every), l)
}

pub open spec fn executor_inv(l: Log, c: Numbers) -> bool {
  executor_local_liveness_inv(l) &&
  executor_action_safety_inv(l) &&
  executor_looks_inv(l, c)
}

}
