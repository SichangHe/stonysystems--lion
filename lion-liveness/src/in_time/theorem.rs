use vstd::prelude::*;
use crate::composed::spec::types::TaskId;
use crate::in_time::state::*;
#[cfg(verus_keep_ghost)]
use crate::in_time::{assumptions::system_and_program_behave, code::code_is_right};
use crate::stealing::spec::state::*;

// THE THEOREM WITH STEALING, IN TIME. Proven in `proof::every_task_finishes`, for the model. What it asks of the code is not all proven of the code yet: see
// `code.rs`.

verus! {

pub open spec fn theorem_applies(run: TimedRun, tid: TaskId, limits: TimeLimits) -> bool {
  &&& run.len() > 0 && time_goes_on(run)
  // When the run begins, tid has an owner, who has it or a worker polled it before.
  &&& has_one_owner(run[0].state, tid)
  &&& is_somewhere(run[0].state, tid) || was_polled(run[0].state, tid)
  &&& code_is_right(run, tid)
  &&& system_and_program_behave(run, tid, limits)
}

/// From when tid joins a queue until the end of its poll. In each two ticks' time, at least one task fewer is ahead of it, whoever steals it meanwhile.
/// Most waits are far shorter.
pub open spec fn time_in_queues(run: TimedRun, limits: TimeLimits) -> nat {
  2 * limits.max_tick_time * (run[0].state.limits.max_local_q + 1)
}

/// From one poll to the next: a source comes, its watcher begins a tick, and in this tick it asks the system and wakes tid. Then the wait in a queue.
pub open spec fn time_between_polls(run: TimedRun, limits: TimeLimits) -> nat {
  limits.max_wait_time + 2 * limits.max_tick_time + time_in_queues(run, limits)
}

pub open spec fn time_to_finish(run: TimedRun, limits: TimeLimits) -> nat {
  time_in_queues(run, limits) + run[0].state.limits.max_polls * time_between_polls(run, limits)
}

/// THE THEOREM. Once `time_to_finish` has passed, tid is finished, on whatever worker. For any number of workers and any limits.
pub open spec fn every_task_finishes() -> bool {
  forall |run: TimedRun, tid: TaskId, limits: TimeLimits, j: int|
    #[trigger] theorem_applies(run, tid, limits) && 0 <= j < run.len()
      && #[trigger] run[j].time >= run[0].time + time_to_finish(run, limits)
    ==> is_finished(run[j].state, tid)
}

}
