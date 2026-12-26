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

/// The reactor's event r says the same as the task's operation e.
/// The log of one reactor does not say whose it is, so this compares only the numbers. The theorem with stealing
/// also asks for the right worker (`waits_have_events`).
pub open spec fn is_event_of(r: re::ReactorEvent, e: ue::UtilityEvent) -> bool {
  match e {
    ue::UtilityEvent::Outbound(ue::OutboundCall::RegisterTimer { resource_id, .. }) =>
      re::is_succ_register_timer(r) && re::get_register_timer_rid(r) == resource_id.number,
    ue::UtilityEvent::Outbound(ue::OutboundCall::DeregisterTimer { resource_id, .. }) =>
      re::is_deregister_timer(r) && re::get_deregister_timer_rid(r) == resource_id.number,
    ue::UtilityEvent::Outbound(ue::OutboundCall::RegisterIo { resource_id, .. }) =>
      re::is_succ_io_syscall_register(r) && re::get_io_syscall_register_rid(r) == resource_id.number,
    ue::UtilityEvent::Outbound(ue::OutboundCall::DeregisterIo { resource_id }) =>
      re::is_io_syscall_deregister(r) && re::get_io_syscall_deregister_rid(r) == resource_id.number,
    ue::UtilityEvent::Outbound(ue::OutboundCall::SetWaker { resource_id, interest, result }) => {
      &&& result == Some(()) && re::is_succ_set_waker(r) && re::get_set_waker_rid(r) == resource_id.number
      &&& re::get_set_waker_interest(r) == (task_log::covers(interest, true), task_log::covers(interest, false))
    },
    _ => false,
  }
}

/// It waits for a timer or a socket since operation t of its log.
pub open spec fn waits_since(l: task_log::Log, t: int) -> bool {
  let last = l.len() - 1;
  ||| task_log::waits_for_timer(l, t, last)
  ||| task_log::waits_for_socket(l, t, true, last)
  ||| task_log::waits_for_socket(l, t, false, last)
}

/// While tid waits for a timer or a socket, the wait has its event in the log of this worker's reactor. So the socket belongs to
/// this worker. Only waits count: if tid only reads, writes or drops something, nothing is asked.
///
/// A socket belongs to the worker whose task first waits for it, and never moves. If somebody outside
/// of the workers waits first, a worker in turn gets it. NOT COVERED: a task that waits for a socket of another worker. For example, a task waited for it and then
/// passed it through a channel.
pub open spec fn waits_have_events(s: WorkerView, tid: TaskId) -> bool {
  let l = s.task_logs[tid];
  forall |t: int| task_log_ends_with_pending(l) && #[trigger] waits_since(l, t) ==> {
    &&& s.events.contains_key((tid, t))
    &&& 0 <= s.events[(tid, t)] < s.reactor_log.len()
    &&& is_event_of(s.reactor_log[s.events[(tid, t)]], l[t])
  }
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
