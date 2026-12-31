use vstd::prelude::*;
use crate::composed::spec::types::TaskId;
use crate::in_time::{sockets::*, state::*};
use crate::stealing::spec::state::*;
#[cfg(verus_keep_ghost)]
use crate::composed::spec::alignment::{is_event_of, task_log_ends_with_pending};
#[cfg(verus_keep_ghost)]
use crate::in_time::assumptions::yielded;
#[cfg(verus_keep_ghost)]
use crate::stealing::spec::{assumptions::idle_tasks_do_nothing, steps::keeps_the_rules};
use crate::reactor::spec::events::{OutboundCall, ReactorEvent};

// WHAT LION'S OWN CODE MUST DO. Not assumptions about the world: each of these must be proven of the code before the theorem speaks of it.
// Each says how far that is. "TO PROVE" means that only reading and tests show it today.

verus! {

/// The reactor of each worker reads the clock and asks the system for events in each tick.
///
/// PROVEN in lion-executor: each whole tick has a park in the worker's log. PROVEN in lion-reactor: each park in the reactor's log reads the clock and
/// asks the system once. TO PROVE: that these are the same parks.
pub open spec fn each_tick_asks_the_system(run: TimedRun) -> bool {
  forall |w: WorkerId, i: int, j: int| 0 < i < j < run.len() && run[0].state.has_worker(w)
    && #[trigger] begins_at(states(run), w, i) && #[trigger] begins_at(states(run), w, j)
    ==> asked_the_system(run, w, i - 1, j - 1)
}

/// Lion asks the system for no sleep longer than this, in milliseconds.
pub open spec fn longest_sleep() -> int { 100 }

/// PROVEN in lion-reactor: a park asks for no longer sleep than its caller did. TO PROVE: a worker asks for no more than `longest_sleep`. The code has it
/// in one place.
pub open spec fn sleeps_are_limited(run: TimedRun) -> bool {
  forall |i: int, w: WorkerId, k: int| 0 <= i < run.len() && #[trigger] run[i].state.has_worker(w) && 0 <= k < run[i].state.workers[w].reactor.len()
    ==> (#[trigger] run[i].state.workers[w].reactor[k] matches ReactorEvent::Outbound(OutboundCall::PollEvents { timeout, .. })
      ==> (timeout matches Some(d) && d <= longest_sleep()))
}

/// THE FORWARDING. When the watcher of a source of tid begins a tick, and that source has come before, tid is not idle any more. The watcher may be
/// another worker than the owner of tid.
///
/// Its steps: the reactor calls each waker of the socket, or the one of the timer. A waker of the list of the socket calls each task in the list. A called
/// waker puts its task into the queue of its owner. And no event between "not now" and the entry in the list is missed: Lion looks again after that.
///
/// PROVEN in lion-reactor: the first step, for a timer, and for the one waker of a socket that the reactor's log names. PROVEN in lion-executor: a wake
/// of a live idle task puts it into the queue of its owner, wherever the waker is called. TO PROVE: the rest, which is all of the list (`Waiters` in
/// lion-utility).
///
/// TO CHANGE in lion-reactor: it logs an event only after it has marked the socket as ready and called the waker of the list. It must log it before. Else a
/// task on another worker may use up the event before it is in the log, and wait, and then this asks for a wake that rightly never comes.
/// And see TCB_and_limitations.md on `poll_registered`.
pub open spec fn sources_wake(run: TimedRun, tid: TaskId) -> bool {
  forall |i: int, t: int| #[trigger] is_idle_from(states(run), tid, i, i + 1) && #[trigger] source_came(run[i], tid, t)
    ==> !begins_at(states(run), watcher(run[i], tid, t), i + 1)
}

/// Whoever calls the waker of a task, the task is not idle right after. If it is polled just then, it is not idle any more when its owner begins its next
/// tick: Lion must not forget the call when the poll ends. A call is noted when it takes effect, before it returns, and at most one at a time.
///
/// PROVEN in lion-executor: a wake of a live idle task puts it into the queue of its owner, and one of a task that is polled marks it. TO PROVE: that the
/// logs show this, and that each call is noted.
pub open spec fn calls_wake(run: TimedRun, tid: TaskId) -> bool {
  &&& forall |i: int| 0 <= i < run.len() - 1 ==> {
    ||| (#[trigger] run[i + 1]).calls == run[i].calls
    ||| {
      &&& run[i + 1].calls.len() == run[i].calls.len() + 1 && run[i + 1].calls.drop_last() == run[i].calls
      &&& run[i + 1].calls.last() == tid ==> !is_idle(run[i + 1].state, tid)
    }
  }
  &&& forall |i: int, j: int, m: int| #[trigger] is_idle_from(states(run), tid, i, j) && was_called_in_last_poll(run, tid, i) && i < m <= j
        ==> !#[trigger] owner_begins(states(run), tid, m)
}

/// A task that yielded is not idle any more when its owner begins its next tick. TO PROVE as a whole: the wake is as above, and the task calls it in
/// its poll or in the same tick.
pub open spec fn yields_wake(run: TimedRun, tid: TaskId) -> bool {
  forall |i: int, j: int, m: int| #[trigger] is_idle_from(states(run), tid, i, j) && yielded(run[i], tid) && i < m <= j
    ==> !#[trigger] owner_begins(states(run), tid, m)
}

/// The logs fit together while tid is idle.
///
/// TO PROVE. The logs are in three crates.
pub open spec fn logs_fit(m: Moment, tid: TaskId) -> bool {
  let l = m.state.tasks[tid];
  is_idle(m.state, tid) ==> {
    &&& m.state.tasks.contains_key(tid) && task_log_ends_with_pending(l)
    &&& forall |t: int| #[trigger] waits_for_timer(m, tid, t) ==> {
      let (w, r) = m.state.events[(tid, t)];
      &&& m.state.events.contains_key((tid, t)) && w == watcher(m, tid, t) && m.state.has_worker(w)
      &&& 0 <= r < m.state.workers[w].reactor.len() && is_event_of(m.state.workers[w].reactor[r], l[t])
    }
    // Whatever tid asked for in its last poll has its note, and Lion has looked again after it.
    &&& forall |t: int, reading: bool| #[trigger] asked_for_socket(m, tid, t, reading) ==> {
      &&& m.state.has_worker(watcher(m, tid, t))
      &&& exists |k: int, again: int| #[trigger] is_wait(m, k, tid, t, reading) && #[trigger] is_second_look(m, again, k)
    }
  }
}

/// The notes about sockets are made when it happens, and stay. So Lion cannot say later that it had seen an event.
///
/// TO PROVE, with such a log in the code. lion-reactor PROVES a part: whoever clears what Lion knows of a socket shows that the system was asked after
/// that look, and had no more.
/// TRUSTED THEN, unless a proof links them to the code that is named here. A wrong one can hide a lost wake: `sources_wake` then asks for none.
/// - `NoMore`: that there is no more. Only the system knows, or the user's closure says it (`try_io`, `async_io`). After a short read or write it is what
///   the system's documentation says, not its answer. A wrong one: an event counts as used up, though it is not.
/// - `Waits`: that the waker wakes the task that `who` names, or none if `who` is `None`, as for the future of `block_on`. A wrong one: nothing is
///   asked for the task that really waits.
/// - `by_poll_method`: that the wait is one of a `poll_*` method (the key `POLLER` in lion-utility). A wrong `true`: the wait counts as over once
///   another task calls such a method.
/// - `LooksAgain`: that Lion really looked, and called the waker if the socket was ready (`wake_if_event_since` in lion-reactor). A wrong one: what
///   somebody used up before it, but after the real look or without any, needs no wake.
/// - `Ends`: that the wait is over (`Drop for Waiter` and `Waiters::done` in lion-utility). The rules ask only that the task is not idle then. A wrong one:
///   nothing is asked for that wait. Then the theorem's assumption about sources fails instead, and the program gets the blame for Lion's fault.
pub open spec fn notes_are_right(run: TimedRun) -> bool {
  &&& forall |i: int, k: int| 0 <= i < run.len() && 0 <= k < run[i].sockets.len() ==> #[trigger] note_fits(run[i], k)
  &&& forall |i: int| 0 <= i < run.len() - 1 ==> notes_what_happens(run[i], #[trigger] run[i + 1])
}

pub open spec fn code_is_right(run: TimedRun, tid: TaskId) -> bool {
  // As in the theorem that counts ticks. TCB_and_limitations.md says which of its steps are proven of the code. It includes that no worker ends.
  &&& keeps_the_rules(states(run))
  &&& each_tick_asks_the_system(run)
  &&& sleeps_are_limited(run)
  &&& sources_wake(run, tid) && calls_wake(run, tid) && yields_wake(run, tid)
  &&& forall |i: int| 0 <= i < run.len() ==> logs_fit(#[trigger] run[i], tid)
  &&& notes_are_right(run)
  &&& idle_tasks_do_nothing(states(run), tid)
}

}
