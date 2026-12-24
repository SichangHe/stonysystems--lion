use vstd::prelude::*;
use crate::composed::spec::state::*;
use crate::composed::spec::types::*;
use crate::executor::spec::log as executor_log;
use crate::reactor::spec::{events as re, log as rl};
use crate::utilities::spec::log as task_log;

verus! {

/// The reactor called the waker that it got at r for a socket. It must be this very waker: two tasks may use one socket, one to
/// read and one to write. If the waker stands for all tasks that wait for the socket, its call counts for each of them.
pub open spec fn socket_waker_called(l: rl::Log, r: int) -> bool {
  exists |w: int| #![trigger l[w]]
    r < w < l.len() && rl::is_wake_task_at(l, w) && re::get_wake_task_source_rid(l[w]) == re::get_set_waker_rid(l[r])
      && re::get_wake_task_waker(l[w]) == re::get_set_waker_waker(l[r])
}

/// The same for the timer that was set at r.
pub open spec fn timer_waker_called(l: rl::Log, r: int) -> bool {
  exists |w: int| #![trigger l[w]]
    r < w < l.len() && rl::is_wake_task_at(l, w) && re::get_wake_task_source_rid(l[w]) == re::get_register_timer_rid(l[r])
      && re::get_wake_task_waker(l[w]) == re::get_register_timer_waker(l[r])
}

/// The reactor called the waker of tid for a timer or socket that tid waits for since its last poll.
pub open spec fn reactor_called_waker(s: WorkerView, tid: TaskId) -> bool {
  let l = s.task_logs[tid];
  let last = l.len() - 1;
  s.task_logs.contains_key(tid) && {
    ||| exists |t: int| #[trigger] task_log::waits_for_timer(l, t, last)
          && timer_waker_called(s.reactor_log, s.events[(tid, t)])
    ||| exists |t: int, reading: bool| #[trigger] task_log::waits_for_socket(l, t, reading, last)
          && socket_waker_called(s.reactor_log, s.events[(tid, t)])
  }
}

/// In its last poll the task asked for a wake by another task or thread, and for nothing else that could wake it.
pub open spec fn waits_only_for_task_wake(l: task_log::Log) -> bool {
  let last = l.len() - 1;
  &&& task_log::has_pass_waker_in_current_poll(l, last)
  &&& !task_log::has_active_timer_with_waker(l, last)
  &&& !task_log::has_active_io_with_waker(l, last)
  &&& !task_log::has_defer_in_current_poll(l, last)
}

/// The reactor called the waker of tid, or tid yielded in its last poll.
pub open spec fn waker_was_called(s: WorkerView, tid: TaskId) -> bool {
  &&& executor_log::last_poll_is_pending(s.executor_log, tid)
  &&& s.task_logs.contains_key(tid)
  &&& reactor_called_waker(s, tid)
        || task_log::has_defer_in_current_poll(s.task_logs[tid], s.task_logs[tid].len() - 1)
}

}
