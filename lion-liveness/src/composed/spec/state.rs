use vstd::prelude::*;
use crate::executor::spec::log::Log as ExecutorLog;
use crate::reactor::spec::log::Log as ReactorLog;
use crate::utilities::spec::log::Log as TaskLog;
use crate::composed::spec::types::TaskId;
#[allow(unused_imports)]
use crate::executor::invariants::Numbers;
use crate::executor::spec::global_log::GlobalLog;

verus! {

pub struct ComposedState {
  pub executor_log: ExecutorLog,
  pub reactor_log: ReactorLog,
  pub task_logs: Map<TaskId, TaskLog>,
  /// What went into the global queue and what the worker took out.
  pub global_log: GlobalLog,
  // The rest is the same all along a run.
  /// What the runtime was built with.
  pub numbers: Numbers,
  /// The local queue never holds more entries: see `queue_length_bounded`.
  pub max_local_q: nat,
  /// At most so many entries wait in the global queue before a task that was woken or yielded:
  /// see `global_queue_bounded`.
  pub max_global_q: nat,
}

/// The state before anything ran, of a runtime with these numbers.
pub open spec fn empty_composed_state(numbers: Numbers, max_local_q: nat, max_global_q: nat) -> ComposedState {
  ComposedState {
    executor_log: Seq::empty(),
    reactor_log: Seq::empty(),
    task_logs: Map::empty(),
    global_log: Seq::empty(),
    numbers,
    max_local_q,
    max_global_q,
  }
}

pub open spec fn is_extension_of(s: ComposedState, s_prime: ComposedState) -> bool {
  crate::executor::spec::log::is_prefix_of(s.executor_log, s_prime.executor_log) &&
  crate::reactor::spec::log::is_prefix_of(s.reactor_log, s_prime.reactor_log) &&
  s.global_log.is_prefix_of(s_prime.global_log) &&
  s.numbers == s_prime.numbers &&
  s.max_local_q == s_prime.max_local_q &&
  s.max_global_q == s_prime.max_global_q &&
  forall |tid: TaskId|
    s.task_logs.contains_key(tid) ==> (
      s_prime.task_logs.contains_key(tid) &&
      is_task_log_prefix(s.task_logs[tid], s_prime.task_logs[tid])
    )
}

pub open spec fn is_task_log_prefix(
  l: crate::utilities::spec::log::Log,
  l_prime: crate::utilities::spec::log::Log
) -> bool {
  l.len() <= l_prime.len() &&
  forall |i: int| 0 <= i < l.len() ==> l[i] == #[trigger] l_prime[i]
}

}
