use vstd::prelude::*;
use crate::composed::spec::types::TaskId;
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
use crate::utilities::spec::events::RID;
use crate::utilities::spec::log as task_log;

// A run of a runtime with stealing, with the time. And what tid can be woken by.

verus! {

pub ghost struct TimeLimits {
  /// Each worker begins a tick in any stretch of time as long as this.
  pub max_tick_time: nat,
  /// While a task is idle, something that it waits for comes within this time.
  pub max_wait_time: nat,
}

/// What happens to sockets, in the order in which it happens, for all workers and threads. No log of the code has this yet.
pub ghost enum SocketEvent {
  /// Somebody looks at what Lion knows of a socket, before asking the system to read or write. Its reactor had logged `seen` entries then.
  Looks { socket: RID, seen: int },
  /// The system was asked after the look at entry `look`, and has no more to read, or takes no more, until its next event. It said "not now", or gave or
  /// took less than it could have. Only then may Lion clear what it knows.
  NoMore { look: int, reading: bool },
  /// A waker is put in place. `who`: operation t of this task did it, and the waker wakes this task. `None`: somebody else, as the future of `block_on`.
  /// `by_poll_method`: by a `poll_*` method, of which Lion keeps only the last waker for a socket and direction.
  Waits { who: Option<TaskId>, t: int, socket: RID, reading: bool, by_poll_method: bool },
  /// After the wait at entry `wait`, Lion looks once more whether the socket is ready. If so, it calls the waker itself.
  LooksAgain { wait: int },
  /// The wait at entry `wait` is over before any wake: its future was dropped, as in `select!`, or has its result.
  Ends { wait: int },
}

/// The runtime at one moment. `state` has the logs of all workers and tasks, and the limits of queues and polls.
pub ghost struct Moment {
  pub state: RuntimeState,
  pub time: nat,
  pub sockets: Seq<SocketEvent>,
  /// The tasks whose wakers were called, in this order, by whomever.
  pub calls: Seq<TaskId>,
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

/// Entry k of `sockets`: operation t of tid puts its waker in place.
pub open spec fn is_wait(m: Moment, k: int, tid: TaskId, t: int, reading: bool) -> bool {
  0 <= k < m.sockets.len()
    && (m.sockets[k] matches SocketEvent::Waits { who, t: t2, reading: r, .. } && who == Some(tid) && t2 == t && r == reading)
}

/// The wait at entry k has ended, or was by a `poll_*` method, and somebody else has called one for the same socket and direction since. As in Tokio,
/// only the last one is woken.
pub open spec fn is_over(m: Moment, k: int) -> bool {
  let wait = m.sockets[k];
  exists |n: int| k < n < m.sockets.len() && match #[trigger] m.sockets[n] {
    SocketEvent::Ends { wait: k2 } => k2 == k,
    SocketEvent::Waits { who, socket, reading, by_poll_method, .. } => by_poll_method && wait->by_poll_method && who != wait->who
      && socket == wait->Waits_socket && reading == wait->Waits_reading,
    _ => false,
  }
}

/// The reactor saw that the time of the timer has come, and nobody has taken the timer away.
pub open spec fn timer_came(m: Moment, tid: TaskId, t: int) -> bool {
  let (l, r) = (log_of_watcher(m, tid, t), m.state.events[(tid, t)].1);
  waits_for_timer(m, tid, t) && timer_not_deregistered_through(l, r, l.len() as int) && saw_its_time(l, r)
}

/// The wait at entry k need not be woken for event i of the reactor's log: before Lion looked again for this wait, somebody had looked after that event,
/// and the system had no more. It does not matter who.
pub open spec fn is_used_up(m: Moment, k: int, i: int) -> bool {
  let wait = m.sockets[k];
  exists |n: int, again: int| 0 <= n < again && #[trigger] is_second_look(m, again, k)
    && (#[trigger] m.sockets[n] matches SocketEvent::NoMore { look, reading } && reading == wait->Waits_reading
      && (m.sockets[look] matches SocketEvent::Looks { socket, seen } && socket == wait->Waits_socket && i < seen))
}

pub open spec fn is_second_look(m: Moment, again: int, k: int) -> bool {
  k < again < m.sockets.len() && m.sockets[again] == (SocketEvent::LooksAgain { wait: k })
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

// === The notes about sockets ===

/// Entry k fits the logs.
pub open spec fn note_fits(m: Moment, k: int) -> bool {
  match m.sockets[k] {
    SocketEvent::Looks { socket, seen } => m.state.has_worker(socket.worker) && 0 <= seen <= m.state.workers[socket.worker].reactor.len(),
    SocketEvent::NoMore { look, .. } => 0 <= look < k && m.sockets[look] is Looks,
    SocketEvent::Waits { who, t, socket, reading, .. } => who matches Some(tid) ==> {
      &&& m.state.tasks.contains_key(tid) && 0 <= t < m.state.tasks[tid].len()
      &&& task_log::sets_waker(m.state.tasks[tid][t], socket, reading)
    },
    SocketEvent::LooksAgain { wait } => 0 <= wait < k && m.sockets[wait] is Waits,
    SocketEvent::Ends { wait } => 0 <= wait < k && m.sockets[wait] is Waits,
  }
}

/// Each new entry is added at the moment at which it happens. So a look has the length that the reactor's log has right then. And what a task does, it
/// does before it is idle: nothing is noted later to excuse a lost wake.
pub open spec fn notes_what_happens(m: Moment, m2: Moment) -> bool {
  &&& m.sockets.is_prefix_of(m2.sockets)
  &&& forall |k: int| m.sockets.len() <= k < m2.sockets.len() ==> match #[trigger] m2.sockets[k] {
    SocketEvent::Looks { socket, seen } => seen == m.state.workers[socket.worker].reactor.len(),
    SocketEvent::NoMore { .. } => true,
    SocketEvent::Waits { who, .. } => is_busy(m, who),
    SocketEvent::LooksAgain { wait } => is_busy(m, m2.sockets[wait]->who),
    SocketEvent::Ends { wait } => is_busy(m, m2.sockets[wait]->who),
  }
}

pub open spec fn is_busy(m: Moment, who: Option<TaskId>) -> bool {
  who matches Some(tid) ==> !is_idle(m.state, tid)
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
