use vstd::prelude::*;
use crate::composed::spec::types::TaskId;
#[cfg(verus_keep_ghost)]
use crate::stealing::spec::{assumptions::*, steps::keeps_the_rules};
use crate::stealing::spec::state::*;

// THE THEOREM WITH STEALING. NOT PROVEN YET: this is only the statement.
//
// It follows one task, tid, on whatever worker it is. Other workers may steal it, any number of times.

verus! {

/// The run keeps to the rules, the environment behaves, and tid is somewhere in the runtime when the run begins, or was polled before.
pub open spec fn theorem_applies(run: Run, tid: TaskId) -> bool {
  &&& keeps_the_rules(run)
  &&& environment_ok(run, tid)
  &&& is_somewhere(run[0], tid) || was_polled(run[0], tid)
}

/// The longest wait from when tid joins a queue until the end of its poll. In each 2 * `max_tick_time`, at least one task fewer is ahead of
/// it. This is far from what one sees: it counts on a thief who takes only one task, just before each tick ends.
pub open spec fn time_in_queues(limits: Limits) -> nat {
  2 * limits.max_tick_time * (limits.max_local_q + 1)
}

/// From one poll to the next: until the waker is called, until tid is in a queue, and then the wait there.
pub open spec fn time_between_polls(limits: Limits) -> nat {
  limits.max_timer_time + limits.max_io_time + limits.max_wake_time + limits.max_tick_time + time_in_queues(limits)
}

pub open spec fn time_to_finish(limits: Limits) -> nat {
  time_in_queues(limits) + limits.max_polls * time_between_polls(limits)
}

/// THE THEOREM. In every state at least `time_to_finish` after the first one, tid is finished.
/// For any number of workers and any limits.
pub open spec fn every_task_finishes() -> bool {
  forall |run: Run, tid: TaskId, j: int|
    #[trigger] theorem_applies(run, tid) && 0 <= j < run.len()
      && #[trigger] run[j].time >= run[0].time + time_to_finish(run[0].limits)
    ==> is_finished(run[j], tid)
}

}
