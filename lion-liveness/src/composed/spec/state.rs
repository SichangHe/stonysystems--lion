use vstd::prelude::*;
use crate::executor::spec::log::Log as ExecutorLog;
use crate::reactor::spec::log::Log as ReactorLog;
use crate::utilities::spec::log::Log as TaskLog;
use crate::composed::spec::runtime::Limits;
use crate::composed::spec::types::TaskId;

verus! {

/// What one worker has to do with: its own log, the log of the reactor it uses, and the logs of some
/// tasks. See `RuntimeState::view`.
pub ghost struct WorkerView {
  pub executor_log: ExecutorLog,
  pub reactor_log: ReactorLog,
  pub task_logs: Map<TaskId, TaskLog>,
  pub events: Map<(TaskId, int), int>,
  pub limits: Limits,
}

pub open spec fn is_task_log_prefix(l: TaskLog, l_prime: TaskLog) -> bool {
  l.len() <= l_prime.len() &&
  forall |i: int| 0 <= i < l.len() ==> l[i] == #[trigger] l_prime[i]
}

pub open spec fn task_logs_grow(a: Map<TaskId, TaskLog>, b: Map<TaskId, TaskLog>) -> bool {
  forall |tid: TaskId| #[trigger] a.contains_key(tid) ==>
    b.contains_key(tid) && is_task_log_prefix(a[tid], b[tid])
}

pub open spec fn events_grow(a: Map<(TaskId, int), int>, b: Map<(TaskId, int), int>) -> bool {
  forall |k: (TaskId, int)| #[trigger] a.contains_key(k) ==> b.contains_key(k) && b[k] == a[k]
}

}
