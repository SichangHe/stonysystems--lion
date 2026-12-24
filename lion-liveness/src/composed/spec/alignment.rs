use vstd::prelude::*;
use crate::composed::spec::state::*;
use crate::composed::spec::types::*;
use crate::executor::spec::log as executor_log;
use crate::reactor::spec::events as re;
use crate::utilities::spec::events as ue;
use crate::utilities::spec::log as task_log;

// How the log of our task fits to the logs of its worker and of the reactor. All of it is ASSUMED: no proof joins the logs of
// the crates. It speaks of one task only. What other tasks and futures do is in the reactor's log, but nothing here says who
// did it, nor that they keep to any rule.

verus! {

pub open spec fn is_reactor_operation(e: ue::UtilityEvent) -> bool {
  ue::is_register_timer(e) || ue::is_deregister_timer(e) || ue::is_register_io(e) || ue::is_deregister_io(e)
    || ue::is_succ_set_waker(e)
}

/// The reactor's event r says the same as the task's operation e.
pub open spec fn is_event_of(r: re::ReactorEvent, e: ue::UtilityEvent) -> bool {
  match e {
    ue::UtilityEvent::Outbound(ue::OutboundCall::RegisterTimer { resource_id, .. }) =>
      re::is_succ_register_timer(r) && re::get_register_timer_rid(r) == resource_id,
    ue::UtilityEvent::Outbound(ue::OutboundCall::DeregisterTimer { resource_id, .. }) =>
      re::is_deregister_timer(r) && re::get_deregister_timer_rid(r) == resource_id,
    ue::UtilityEvent::Outbound(ue::OutboundCall::RegisterIo { resource_id, .. }) =>
      re::is_succ_io_syscall_register(r) && re::get_io_syscall_register_rid(r) == resource_id,
    ue::UtilityEvent::Outbound(ue::OutboundCall::DeregisterIo { resource_id }) =>
      re::is_io_syscall_deregister(r) && re::get_io_syscall_deregister_rid(r) == resource_id,
    ue::UtilityEvent::Outbound(ue::OutboundCall::SetWaker { resource_id, interest, result }) => {
      &&& result == Some(()) && re::is_succ_set_waker(r) && re::get_set_waker_rid(r) == resource_id
      &&& re::get_set_waker_interest(r) == (task_log::covers(interest, true), task_log::covers(interest, false))
    },
    _ => false,
  }
}

/// Each operation of tid on a timer or socket has its event in the log of this worker's reactor. Not true if tid uses a timer
/// or socket that belongs to the reactor of another worker.
pub open spec fn operations_have_events(s: WorkerView, tid: TaskId) -> bool {
  forall |i: int| 0 <= i < s.task_logs[tid].len() && is_reactor_operation(#[trigger] s.task_logs[tid][i]) ==> {
    &&& s.events.contains_key((tid, i))
    &&& 0 <= s.events[(tid, i)] < s.reactor_log.len()
    &&& is_event_of(s.reactor_log[s.events[(tid, i)]], s.task_logs[tid][i])
  }
}

/// What tid did in this step is new in the reactor's log, too, and in the same order.
pub open spec fn new_operations_have_new_events(s: WorkerView, s2: WorkerView, tid: TaskId) -> bool {
  let old_len = if s.task_logs.contains_key(tid) { s.task_logs[tid].len() as int } else { 0 };
  &&& forall |i: int| old_len <= i < s2.task_logs[tid].len() && is_reactor_operation(#[trigger] s2.task_logs[tid][i])
        ==> s.reactor_log.len() <= s2.events[(tid, i)]
  &&& forall |i: int, j: int| old_len <= i < j < s2.task_logs[tid].len()
        && is_reactor_operation(#[trigger] s2.task_logs[tid][i]) && is_reactor_operation(#[trigger] s2.task_logs[tid][j])
        ==> s2.events[(tid, i)] < s2.events[(tid, j)]
}

pub open spec fn task_log_ends_with_pending(l: task_log::Log) -> bool {
  l.len() > 0 && ue::is_poll_end_pending(l.last())
}

/// The log of tid and that of its worker tell the same about its last poll.
pub open spec fn last_poll_fits(s: WorkerView, tid: TaskId) -> bool {
  &&& executor_log::has_poll_for_id(s.executor_log, tid) ==> s.task_logs.contains_key(tid)
  &&& executor_log::last_poll_is_pending(s.executor_log, tid) ==> task_log_ends_with_pending(s.task_logs[tid])
}

/// In this step tid did something if, and only if, the worker polled it.
pub open spec fn grows_when_polled(s: WorkerView, s2: WorkerView, tid: TaskId) -> bool {
  let old_len = if s.task_logs.contains_key(tid) { s.task_logs[tid].len() } else { 0 };
  s2.task_logs.contains_key(tid) ==>
    (old_len < s2.task_logs[tid].len()
      <==> executor_log::has_poll_task_for_id_after(s2.executor_log, tid, s.executor_log.len() as int))
}

}
