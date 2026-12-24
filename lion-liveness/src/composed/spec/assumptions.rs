use vstd::prelude::*;
use crate::composed::spec::state::*;
use crate::composed::spec::types::*;
use crate::composed::spec::wakes::*;
use crate::executor::spec::log as executor_log;
#[cfg(verus_keep_ghost)]
use crate::reactor::contracts::bounded_io_wakeup::count_poll_events_in_range;
#[cfg(verus_keep_ghost)]
use crate::reactor::invariants::wake_on_expired::timer_not_deregistered_through;
#[cfg(verus_keep_ghost)]
use crate::reactor::proof::timer_liveness::deadline_comes_within;
use crate::reactor::spec::{events as re, log as rl};
use crate::utilities::spec::log as task_log;

verus! {

pub open spec fn count_polls_for_tid(l: executor_log::Log, tid: TaskId) -> nat
  decreases l.len()
{
  if l.len() == 0 {
    0
  } else if executor_log::is_poll_task_for_id_at(l, (l.len() - 1) as int, tid) {
    1 + count_polls_for_tid(l.subrange(0, l.len() - 1), tid)
  } else {
    count_polls_for_tid(l.subrange(0, l.len() - 1), tid)
  }
}

pub open spec fn task_polled_to_ready(l: executor_log::Log, tid: TaskId) -> bool {
  exists |i: int|
    #![trigger l[i]]
    0 <= i < l.len() &&
    executor_log::is_poll_ready_for_id_at(l, i, tid)
}

/// tid is finished after so many polls.
pub open spec fn finishes_within(s: WorkerView, tid: TaskId, max_polls: nat) -> bool {
  count_polls_for_tid(s.executor_log, tid) >= max_polls ==> task_polled_to_ready(s.executor_log, tid)
}

/// While tid waits for a timer, nobody takes the timer away, and its time comes within `max_timer_rounds`. Once the timer
/// has woken tid, nothing is asked any more: its number may go to another timer.
pub open spec fn timers_behave(s: WorkerView, tid: TaskId) -> bool {
  let l = s.reactor_log;
  let log = s.task_logs[tid];
  s.task_logs.contains_key(tid) && executor_log::last_poll_is_pending(s.executor_log, tid) ==>
    forall |t: int| #[trigger] task_log::waits_for_timer(log, t, log.len() - 1) ==> {
      let r = s.events[(tid, t)];
      ||| timer_waker_called(l, r)
      ||| timer_not_deregistered_through(l, r, l.len() as int) && deadline_comes_within(l, r, s.limits.max_timer_rounds)
    }
}

/// Since r, nobody has dropped the socket, nor replaced the waker for this direction by a different one. Whoever it is:
/// another task, the future of `block_on`, or code outside of any task. The same waker may be set again: a socket may give
/// the reactor one waker that stands for all tasks that wait for it, and then many tasks can read from one socket.
///
/// NOT COVERED: a task whose waker is set without an entry in the reactor's log. In lion-utility these are the wakers in the list
/// of a socket (`Waiters`), such as those of tasks on other workers. They have a place of their own, so they replace no waker here.
pub open spec fn waker_stays(l: rl::Log, r: int, reading: bool) -> bool {
  let rid = re::get_set_waker_rid(l[r]);
  forall |j: int| #![trigger l[j]] r < j < l.len() ==>
    !(rl::io_syscall_deregistered_at(l, j) && re::get_io_syscall_deregister_rid(l[j]) == rid)
      && !(rl::is_succ_set_waker_at(l, j) && re::get_set_waker_rid(l[j]) == rid && is_for(l[j], reading)
        && re::get_set_waker_waker(l[j]) != re::get_set_waker_waker(l[r]))
}

/// The waker is for reading, or for writing.
pub open spec fn is_for(e: re::ReactorEvent, reading: bool) -> bool {
  if reading { re::get_set_waker_interest(e).0 } else { re::get_set_waker_interest(e).1 }
}

/// Since r, the system has said that the socket can be read, or written.
pub open spec fn got_ready_since(l: rl::Log, r: int, reading: bool) -> bool {
  exists |i: int| #![trigger l[i]]
    r < i < l.len() && rl::is_io_event_ready_at(l, i) && re::get_io_event(l[i]).resource_id == re::get_set_waker_rid(l[r])
      && if reading { re::get_io_event(l[i]).readable } else { re::get_io_event(l[i]).writable }
}

/// While tid waits for a socket, its waker for that direction stays, and the socket gets ready after the reactor asked
/// `max_io_rounds` times. Once the socket has woken tid, nothing is asked any more. Of sockets that tid does not wait for,
/// nothing is asked at all. One task may read while another one writes.
pub open spec fn sockets_behave(s: WorkerView, tid: TaskId) -> bool {
  let l = s.reactor_log;
  let log = s.task_logs[tid];
  s.task_logs.contains_key(tid) && executor_log::last_poll_is_pending(s.executor_log, tid) ==>
    forall |t: int, reading: bool| #[trigger] task_log::waits_for_socket(log, t, reading, log.len() - 1) ==> {
      let r = s.events[(tid, t)];
      ||| socket_waker_called(l, r)
      ||| waker_stays(l, r, reading)
            && (count_poll_events_in_range(l, r, l.len() as int) >= s.limits.max_io_rounds ==> got_ready_since(l, r, reading))
    }
}

/// What is assumed of tid itself, and of its timers and sockets. Nothing of those of other tasks: a
/// connection that stays idle for hours does not matter to tid.
pub open spec fn timers_sockets_and_task_behave(s: WorkerView, tid: TaskId) -> bool {
  &&& timers_behave(s, tid)
  &&& sockets_behave(s, tid)
  &&& finishes_within(s, tid, s.limits.max_polls)
}

}
