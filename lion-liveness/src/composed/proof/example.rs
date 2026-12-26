use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use crate::composed::spec::{alignment::*, assumptions::*, theorem::*};
use crate::composed::spec::runtime::*;
use crate::composed::spec::types::TaskId;
use crate::composed::spec::wakes::*;
#[cfg(verus_keep_ghost)]
use crate::executor::invariants::fifo_task_selection::*;
use crate::executor::spec::events::*;
use crate::reactor::spec::types::ResourceIdView;

// The theorem has a state to start from. For runs from there see `example_run` and
// `example_run_with_a_socket`.

verus! {

/// Two workers. A thread has just spawned one task on each, and both tasks have the same number. The first worker is
/// in the middle of a tick, and hangs there for all we know.
pub open spec fn two_workers(tid: TaskId, limits: Limits) -> RuntimeState {
  let one_task = WorkerLogs {
    queue: seq![QueueEvent::Joined(Joined { id: tid, how: How::Spawned })],
    worker: seq![],
    reactor: seq![],
    tasks: Map::empty(),
    events: Map::empty(),
  };
  RuntimeState {
    workers: seq![
      WorkerLogs { worker: seq![ExecutorEvent::Inbound(InboundCall::Tick { result: None })], ..one_task },
      one_task,
    ],
    limits,
  }
}

#[verifier::rlimit(50)]
pub proof fn theorem_has_a_start(tid: TaskId, limits: Limits)
  requires
    limits.per_tick >= 1 && limits.max_local_q >= 1 && limits.max_polls >= 1,
  ensures
    theorem_applies(two_workers(tid, limits), 1, tid),
{
  let s = two_workers(tid, limits);
  let l = s.workers[1];
  let e = QueueEvent::Joined(Joined { id: tid, how: How::Spawned });
  assert(l.queue[0] == e);
  assert(copied(l.worker) =~= seq![]);
  assert(l.queue =~= copied(l.worker).push(e));
  crate::composed::proof::queue_place::one_task_is_new(l, Joined { id: tid, how: How::Spawned });
  assert(waiting(l) =~= seq![tid]);
  assert(waiting(l)[0] == tid);
  assert(owns(s, 1, tid));
  assert(crate::reactor::invariants::reactor_inv(l.reactor));
}

}
