use vstd::prelude::*;
use crate::composed::spec::types::TaskId;
use crate::in_time::state::Moment;
use crate::stealing::spec::state::*;
use crate::utilities::spec::events::RID;
#[cfg(verus_keep_ghost)]
use crate::utilities::spec::log as task_log;

// The notes about sockets. In short: an event that comes for a waiting task, and that nobody has used up before, wakes it by the watcher's
// next tick. These notes say who waits, and what is used up.
//
// An example. Task 7 reads from socket S in its operation 4. The log of the reactor of S has 20 entries.
//   0  Looks { socket: S, seen: 20 }                         Task 7 looks at what Lion knows of S, and asks the system.
//   1  NoMore { look: 0, reading: true }                     The system says "not now".
//   2  Waits { who: Some(7), t: 4, socket: S, reading: true, by_poll_method: false }     Its waker is in place.
//   3  LooksAgain { wait: 2 }                                Nothing came meanwhile, so Lion calls no waker. The poll ends, and task 7 is idle.
//   Then the reactor logs entry 20: S can be read.           Task 7 must wake: entry 20 is not among the 20 that the look at 0 had seen.
// Had entry 20 come between notes 0 and 3, Lion would have found it with note 3, and called the waker itself. But if another task had looked
// after that entry and got "not now", before note 3, then it would be used up. Task 7 may sleep on then, until the next event.

verus! {

/// What happens to sockets, in the order in which it happens, for all workers and threads. No log of the code has this yet.
pub ghost enum SocketEvent {
  /// Somebody looks at what Lion knows of a socket, before asking the system to read or write. Its reactor had logged `seen` entries then.
  Looks { socket: RID, seen: int },
  /// The system was asked after the look at entry `look`, and has no more to read, or takes no more, until its next event. It said "not now", or gave or
  /// took less than it could have. Only then may Lion clear what it knows. With `try_io` and `async_io` it is a closure of the user that
  /// says so.
  NoMore { look: int, reading: bool },
  /// A waker is put in place. `who`: operation t of this task did it, and the waker wakes this task. `None`: somebody else, as the future of `block_on`.
  /// `by_poll_method`: by a `poll_*` method, of which Lion keeps only the last waker for a socket and direction.
  Waits { who: Option<TaskId>, t: int, socket: RID, reading: bool, by_poll_method: bool },
  /// After the wait at entry `wait`, Lion looks once more whether the socket is ready. If so, it calls the waker itself.
  LooksAgain { wait: int },
  /// The wait at entry `wait` is over before any wake: its future was dropped, as in `select!`, or has its result.
  Ends { wait: int },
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

// === The notes are right ===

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

}
