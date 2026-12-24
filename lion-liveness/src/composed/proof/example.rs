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
    others: Map::empty(),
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
    theorem_applies(two_workers(tid, limits), 1, tid, 0),
{
  let s = two_workers(tid, limits);
  let l = s.workers[1];
  let e = QueueEvent::Joined(Joined { id: tid, how: How::Spawned });
  assert(l.queue[0] == e);
  assert(l.queue.drop_last() =~= seq![]);
  assert(joined_ids(l.queue) =~= seq![tid]) by { reveal_with_fuel(joined_ids, 2); }
  assert(waiting(l) =~= seq![tid]);
  assert(owns(s, 1, tid));
  assert(copied(l.worker) =~= seq![]);
  let all = s.view_with_others(1);
  assert(all.task_logs =~= Map::empty());
  assert(crate::reactor::invariants::reactor_inv(l.reactor));
  assert(action_mediation_state(all)) by {
    monotonic_alignment_holds_empty(all);
    reveal(succ_deregister_by_owner);
    reveal(succ_deregister_io_by_owner);
    reveal(deregister_matches_own_registration);
    reveal(deregister_io_matches_own_registration);
  }
}

}
