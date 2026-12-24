use vstd::prelude::*;
use crate::composed::spec::types::TaskId;
#[cfg(verus_keep_ghost)]
use crate::stealing::spec::{assumptions::*, steps::keeps_the_rules};
use crate::stealing::spec::state::*;

// THE THEOREM WITH STEALING. Proven in `proof::every_task_finishes`.
//
// It follows one task, tid, on whatever worker it is. Other workers may steal it, any number of times. It counts the ticks of its owner.

verus! {

/// The run keeps to the rules, and the environment behaves. When the run begins, tid has an owner, who has it or a worker polled it before.
pub open spec fn theorem_applies(run: Run, tid: TaskId) -> bool {
  &&& keeps_the_rules(run)
  &&& environment_ok(run, tid)
  &&& has_one_owner(run[0], tid)
  &&& is_somewhere(run[0], tid) || was_polled(run[0], tid)
}

/// The longest wait from when tid joins a queue until the end of its poll. Each tick of the owner takes at least one task
/// off that is ahead of tid. If a thief takes tid before the tick is over, the thief polls the first stolen task before it begins its next
/// tick. Most ticks take many more.
pub open spec fn ticks_in_queues(limits: Limits) -> nat {
  limits.max_local_q + 1
}

/// From one poll to the next: until the waker is called, until tid is in a queue, and then the wait there.
pub open spec fn ticks_between_polls(limits: Limits) -> nat {
  limits.max_timer_ticks + limits.max_io_ticks + limits.max_wake_ticks + 1 + ticks_in_queues(limits)
}

pub open spec fn ticks_to_finish(limits: Limits) -> nat {
  ticks_in_queues(limits) + limits.max_polls * ticks_between_polls(limits)
}

/// THE THEOREM. Once the owner of tid has begun `ticks_to_finish` ticks, tid is finished.
/// For any number of workers and any limits.
pub open spec fn every_task_finishes() -> bool {
  forall |run: Run, tid: TaskId, j: int|
    #[trigger] theorem_applies(run, tid) && 0 <= j < run.len()
      && #[trigger] ticks_of_task(run, tid, j) >= ticks_to_finish(run[0].limits)
    ==> is_finished(run[j], tid)
}

}
