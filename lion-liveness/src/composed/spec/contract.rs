use vstd::prelude::*;
use crate::composed::spec::state::*;
use crate::composed::spec::types::*;
use crate::composed::spec::assumptions::*;
#[cfg(verus_keep_ghost)]
use crate::composed::spec::wake_queues::in_run_queue;
#[cfg(verus_keep_ghost)]
use crate::executor::invariants::valid_task_polling::tid_returned_ready_before;
use crate::executor::spec::events::*;
#[allow(unused_imports)]
use crate::executor::spec::global_log::*;
use crate::framework::async_contract::*;

verus! {

/// tid is new: another thread spawned it, and k entries wait before it in the global queue.
pub open spec fn new_in_global_queue(s: ComposedState, tid: TaskId, k: nat) -> bool {
  let queue = global_queue(s.global_log);
  k < queue.len() && queue[k as int] == Joined { id: tid, how: How::Spawned }
}

/// tid is in the local queue and has not finished, for example because the worker's own thread
/// spawned it.
pub open spec fn waits_in_local_queue(s: ComposedState, tid: TaskId) -> bool {
  in_run_queue(s.executor_log, tid) &&
  !tid_returned_ready_before(s.executor_log, s.executor_log.len() as int, tid)
}

pub open spec fn end_to_end_response(s: ComposedState, tid: TaskId) -> bool {
  task_polled_to_ready(s.executor_log, tid)
}

/// The task is there: the theorem holds from here on. Whatever k is, if tid is in the local queue.
pub open spec fn end_to_end_arrival(s: ComposedState, tid: TaskId, k: nat) -> bool {
  new_in_global_queue(s, tid, k) || waits_in_local_queue(s, tid)
}

}
