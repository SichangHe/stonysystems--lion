pub mod tick_polls_if_runnable;
pub mod tick_has_park;
pub mod tick_has_all_turns;
pub mod fifo_task_selection;
pub mod valid_task_polling;

use vstd::prelude::*;
use crate::executor::spec::log::Log;
use crate::framework::local_liveness::*;
use crate::framework::action_safety::*;

verus! {

pub open spec fn executor_local_liveness_inv(l: Log) -> bool {
  local_liveness_satisfied(tick_polls_if_runnable::tick_polls_if_runnable(), l)
}

pub open spec fn executor_action_safety_inv(l: Log) -> bool {
  action_safety_satisfied(fifo_task_selection::fifo_task_selection(), l) &&
  action_safety_satisfied(fifo_task_selection::thieves_take_the_first(), l) &&
  action_safety_satisfied(fifo_task_selection::steals_when_empty(), l) &&
  action_safety_satisfied(valid_task_polling::valid_task_polling(), l) &&
  action_safety_satisfied(tick_has_park::tick_has_park(), l) &&
  action_safety_satisfied(tick_has_all_turns::finds_what_waits(), l)
}

/// `per_tick` is how many turns a tick has. The proofs never fix it.
pub open spec fn executor_inv(l: Log, per_tick: nat) -> bool {
  executor_local_liveness_inv(l) &&
  executor_action_safety_inv(l) &&
  action_safety_satisfied(tick_has_all_turns::tick_has_all_turns(per_tick), l)
}

}
