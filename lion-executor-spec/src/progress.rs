use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use crate::invariants::fifo_task_selection::fifo_task_selection;
#[cfg(verus_keep_ghost)]
use crate::invariants::tick_has_all_turns::{finds_what_waits, tick_has_all_turns};
#[cfg(verus_keep_ghost)]
use crate::invariants::tick_has_park::tick_has_park;
#[cfg(verus_keep_ghost)]
use crate::invariants::tick_polls_if_runnable::tick_polls_if_runnable;
#[cfg(verus_keep_ghost)]
use crate::invariants::valid_task_polling::valid_task_polling;
use crate::log::*;
use lion_framework_spec::action_safety::*;
use lion_framework_spec::local_liveness::*;

verus! {

pub open spec fn executor_local_liveness_inv(l: Log) -> bool {
  local_liveness_satisfied(tick_polls_if_runnable(), l)
}

pub open spec fn executor_action_safety_inv(l: Log) -> bool {
  action_safety_satisfied(fifo_task_selection(), l) &&
  action_safety_satisfied(valid_task_polling(), l) &&
  action_safety_satisfied(tick_has_park(), l) &&
  action_safety_satisfied(finds_what_waits(), l)
}

/// `per_tick` is how many turns a tick has. The proofs never fix it.
pub open spec fn executor_inv(l: Log, per_tick: nat) -> bool {
  executor_local_liveness_inv(l) &&
  executor_action_safety_inv(l) &&
  action_safety_satisfied(tick_has_all_turns(per_tick), l)
}

/// One step of the executor: the log grows by one whole tick, and still follows all rules. So if tasks wait when the
/// tick begins, the log has polls of them until the turns are used up or the queue is empty.
///
/// Paper reference: §4's `step` (lst:liveness-framework). It carries the module invariant, so the framework's
/// `progress_preserves_wf` holds by construction. That each real tick is such a step is the postcondition of `Executor::tick`
/// (lion-executor/src/executor/tick.rs).
pub open spec fn executor_progress(l: Log, l_prime: Log, per_tick: nat) -> bool {
  l_prime.len() > l.len() &&
  l =~= l_prime.subrange(0, l.len() as int) &&
  is_complete_tick_cycle(l_prime, l.len() as int, l_prime.len() as int) &&
  executor_inv(l_prime, per_tick)
}

}
