use vstd::prelude::*;
use crate::composed::spec::types::TaskId;
use crate::in_time::sockets::*;
use crate::reactor::spec::log::Log as ReactorLog;
use crate::stealing::spec::state::*;
#[cfg(verus_keep_ghost)]
use crate::reactor::invariants::wake_on_expired::timer_not_deregistered_through;
#[cfg(verus_keep_ghost)]
use crate::reactor::spec::{events as re, log as rl};
#[cfg(verus_keep_ghost)]
use crate::stealing::spec::assumptions::saw_its_time;
#[cfg(verus_keep_ghost)]
use crate::utilities::spec::events::get_resource_id;
use crate::utilities::spec::events::UID;
use crate::utilities::spec::log as task_log;

// A run of a runtime with stealing, with the time. And what tid can be woken by.

verus! {

pub ghost struct TimeLimits {
  /// Each worker begins a tick in any stretch of time as long as this.
  pub max_tick_time: nat,
  /// While a task is idle, something that it waits for comes within this time.
  pub max_wait_time: nat,
}

/// The runtime at one moment. `state` has the logs of all workers and tasks, and the limits of queues and polls.
pub ghost struct Moment {
  pub state: RuntimeState,
  pub time: nat,
  /// What happened to sockets until now: see `sockets.rs`.
  pub sockets: Seq<SocketEvent>,
  /// The tasks whose wakers were called, in this order, by whomever.
  pub calls: Seq<TaskId>,
  /// The channels for one value on which nobody has to wait any more: a value was sent, or one side is gone.
  pub settled: Set<UID>,
}

pub type TimedRun = Seq<Moment>;

/// The run without the time.
pub open spec fn states(run: TimedRun) -> Run {
  run.map_values(|m: Moment| m.state)
}

/// Time goes on in steps of at most one unit. This leaves out no real run: while much time passes, nothing else happens in many moments.
/// A log of the clock of the system is something else: see `asked_the_system`.
pub open spec fn time_goes_on(run: TimedRun) -> bool {
  forall |i: int| #![trigger run[i]] 0 <= i < run.len() - 1 ==> run[i].time <= run[i + 1].time <= run[i].time + 1
}

// === What tid waits for ===

/// The worker whose reactor watches the timer or socket of operation t of tid. It need not own tid.
pub open spec fn watcher(m: Moment, tid: TaskId, t: int) -> WorkerId {
  get_resource_id(m.state.tasks[tid][t])->0.worker
}

pub open spec fn log_of_watcher(m: Moment, tid: TaskId, t: int) -> ReactorLog {
  m.state.workers[watcher(m, tid, t)].reactor
}

pub open spec fn waits_for_timer(m: Moment, tid: TaskId, t: int) -> bool {
  task_log::waits_for_timer(m.state.tasks[tid], t, m.state.tasks[tid].len() - 1)
}

/// Operation t has put a waker in place, and it is still there.
pub open spec fn waits_for_socket(m: Moment, tid: TaskId, t: int, reading: bool) -> bool {
  asked_for_socket(m, tid, t, reading) && exists |k: int| #[trigger] is_wait(m, k, tid, t, reading) && !is_over(m, k)
}

/// The log of tid says that operation t asked for the socket in its last poll.
pub open spec fn asked_for_socket(m: Moment, tid: TaskId, t: int, reading: bool) -> bool {
  task_log::waits_for_socket(m.state.tasks[tid], t, reading, m.state.tasks[tid].len() - 1)
}

/// The reactor saw that the time of the timer has come, and nobody has taken the timer away.
pub open spec fn timer_came(m: Moment, tid: TaskId, t: int) -> bool {
  let (l, r) = (log_of_watcher(m, tid, t), m.state.events[(tid, t)].1);
  waits_for_timer(m, tid, t) && timer_not_deregistered_through(l, r, l.len() as int) && saw_its_time(l, r)
}

/// The system has told the reactor that the socket can be read, or written, and this is not used up. Nobody has dropped the socket.
pub open spec fn socket_came(m: Moment, tid: TaskId, t: int, reading: bool) -> bool {
  let l = log_of_watcher(m, tid, t);
  asked_for_socket(m, tid, t, reading) && exists |k: int, i: int| #[trigger] is_wait(m, k, tid, t, reading) && !is_over(m, k)
    && #[trigger] tells_of(l, i, get_resource_id(m.state.tasks[tid][t])->0.number, reading) && !is_used_up(m, k, i)
}

/// Event i says that the socket with this number can be read, or written. It is still the same socket.
pub open spec fn tells_of(l: ReactorLog, i: int, number: nat, reading: bool) -> bool {
  &&& rl::is_io_event_ready_at(l, i) && re::get_io_event(l[i]).resource_id == number
  &&& if reading { re::get_io_event(l[i]).readable } else { re::get_io_event(l[i]).writable }
  &&& forall |j: int| #![trigger l[j]] i < j < l.len() ==>
        !(rl::io_syscall_deregistered_at(l, j) && re::get_io_syscall_deregister_rid(l[j]) == number)
          && !(rl::io_syscall_registered_at(l, j) && re::get_io_syscall_register_rid(l[j]) == number)
}

/// The timer or socket of operation t has come. It does not matter which worker watches it, nor whether tid waits for others, too.
pub open spec fn source_came(m: Moment, tid: TaskId, t: int) -> bool {
  timer_came(m, tid, t) || socket_came(m, tid, t, true) || socket_came(m, tid, t, false)
}

// === Calls of wakers ===

/// The step to moment i is a call of the waker of tid.
pub open spec fn is_called_at(run: TimedRun, i: int, tid: TaskId) -> bool {
  0 < i < run.len() && run[i].calls != run[i - 1].calls && run[i].calls.last() == tid
}

/// Some worker polls tid at this moment.
pub open spec fn is_polled_now(s: RuntimeState, tid: TaskId) -> bool {
  exists |w: WorkerId| #[trigger] s.has_worker(w) && has_in_hand(s.workers[w], tid)
}

/// The waker of tid was called during its last poll before moment i.
pub open spec fn was_called_in_last_poll(run: TimedRun, tid: TaskId, i: int) -> bool {
  exists |h: int| h <= i && #[trigger] is_called_at(run, h, tid) && is_polled_now(run[h].state, tid)
    && n_polls(run[i].state, tid) <= n_polls(run[h].state, tid) + 1
}

/// Between moments i and j, the reactor of w read the clock and asked the system for events.
pub open spec fn asked_the_system(run: TimedRun, w: WorkerId, i: int, j: int) -> bool {
  let (l, l2) = (run[i].state.workers[w].reactor, run[j].state.workers[w].reactor);
  &&& exists |k: int| l.len() <= k < l2.len() && #[trigger] rl::is_get_current_time_at(l2, k)
  &&& exists |k: int| l.len() <= k < l2.len() && #[trigger] rl::is_poll_events_at(l2, k)
}

}
