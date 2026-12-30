use vstd::prelude::*;
use crate::composed::spec::alignment::*;
use crate::composed::spec::assumptions::*;
use crate::composed::spec::runtime::*;
use crate::composed::spec::state::*;
use crate::composed::spec::types::TaskId;
use crate::composed::spec::wakes::*;
#[cfg(verus_keep_ghost)]
use crate::executor::executor_progress;
#[cfg(verus_keep_ghost)]
use crate::executor::invariants::executor_inv;
#[cfg(verus_keep_ghost)]
use crate::executor::invariants::valid_task_polling::tid_returned_ready_before;
#[cfg(verus_keep_ghost)]
use crate::executor::proof::local_wait::local_wait;
use crate::executor::spec::events::*;
use crate::executor::spec::log::*;
#[cfg(verus_keep_ghost)]
use crate::framework::module_spec::env_progress_n;
#[cfg(verus_keep_ghost)]
use crate::reactor::{invariants::reactor_inv, reactor_progress};
#[cfg(verus_keep_ghost)]
use crate::utilities::invariants::wakeup_guarantee::utilities_inv;

// The theorem follows one task and counts only the ticks of the worker w that owns it. It is only for a task that nobody steals: see
// `stays_with_its_worker`.

verus! {

// === What holds of the runtime ===

/// What holds of worker w. Asks nothing of the other workers: they may sleep, hang, or
/// be in the middle of a tick.
pub open spec fn runtime_ok(s: RuntimeState, w: WorkerId) -> bool {
  let l = s.workers[w];
  &&& s.has_worker(w)
  &&& s.limits.per_tick >= 1
  // PROVEN in lion-executor.
  &&& copy_is_right(l)
  &&& executor_inv(l.worker, s.limits.per_tick)
  &&& news_ok(l) && no_look_in(l.queue)
  // PROVEN of the functions of the reactor. That the handles call only those is trusted.
  &&& reactor_inv(l.reactor)
}

/// ASSUMED: what our task did fits to the logs of its worker and its reactor. Of other tasks and futures nothing is asked, so
/// none of them can break the theorem for tid by the way it uses its own timers and sockets.
pub open spec fn task_logs_fit(s: RuntimeState, w: WorkerId, tid: TaskId) -> bool {
  let v = s.view(w);
  &&& last_poll_fits(v, tid)
  &&& v.task_logs.contains_key(tid) ==> {
    &&& waits_have_events(v, tid)
    // ASSUMED: a poll that ends Pending has asked for a wake. For Lion's own timers and sockets only tests check it.
    &&& utilities_inv(v.task_logs[tid])
  }
}

/// Nothing is ever removed from a log, and the numbers stay.
pub open spec fn logs_grow(s: RuntimeState, s2: RuntimeState) -> bool {
  &&& s2.workers.len() == s.workers.len() && s2.limits == s.limits
  &&& forall |v: WorkerId| 0 <= v < s.workers.len() ==> worker_logs_grow(s.workers[v], #[trigger] s2.workers[v])
}

pub open spec fn worker_logs_grow(l: WorkerLogs, l2: WorkerLogs) -> bool {
  &&& l.queue.is_prefix_of(l2.queue)
  &&& l.worker.is_prefix_of(l2.worker)
  &&& l.reactor.is_prefix_of(l2.reactor)
  &&& task_logs_grow(l.tasks, l2.tasks)
  &&& events_grow(l.events, l2.events)
}

/// ASSUMED: if the logs of the reactor and of the task show that the task's waker was called, then the task is in its queue one tick
/// later at most, or was polled meanwhile. The reactor calls it within a tick of the owner, and the call ends when the task
/// is in the queue. If it was called during the poll, the owner puts the task there when it ends the poll.
pub open spec fn called_wakers_wake(s: RuntimeState, s2: RuntimeState, w: WorkerId, tid: TaskId) -> bool {
  owns(s, w, tid) && waker_was_called(s.view(w), tid) ==> {
    ||| waiting(s.workers[w]).contains(tid)
    ||| waiting(s2.workers[w]).contains(tid)
    ||| has_poll_task_for_id_after(s2.workers[w].worker, tid, s.workers[w].worker.len() as int)
  }
}

/// One step: worker w does one tick. Meanwhile all other threads do as much as they like, or nothing. tid is the task that
/// the theorem follows.
pub open spec fn one_tick_of(s: RuntimeState, s2: RuntimeState, w: WorkerId, tid: TaskId) -> bool {
  &&& logs_grow(s, s2)
  &&& runtime_ok(s2, w)
  &&& task_logs_fit(s2, w, tid)
  &&& executor_progress(s.workers[w].worker, s2.workers[w].worker, s.limits.per_tick)
  // PROVEN in lion-executor (`Executor::tick`): the worker looks at its queue in every tick, so it copies all that was
  // there before.
  &&& s.workers[w].queue.is_prefix_of(copied(s2.workers[w].worker))
  // ASSUMED, as in the theorem for one worker: w's reactor does one round. The code calls it once in each tick, but no
  // proof links the logs of the two crates.
  &&& reactor_progress(s.workers[w].reactor, s2.workers[w].reactor)
  &&& grows_when_polled(s.view(w), s2.view(w), tid)
  &&& called_wakers_wake(s, s2, w, tid)
}

// === What is assumed of threads and the system, at every state of the run ===

/// ASSUMED, as in the theorem for one worker: if tid waits only for another task or thread, then somebody
/// wakes it, and it is in the queue in time. Counted in ticks of the owner, from its last poll. A thread that waits for
/// the lock of the queue counts as one that has not woken it yet.
pub open spec fn somebody_wakes_in_time(s: RuntimeState, w: WorkerId, tid: TaskId) -> bool {
  let l = s.workers[w].worker;
  s.workers[w].tasks.contains_key(tid)
    && last_poll_is_pending(l, tid)
    && waits_only_for_task_wake(s.workers[w].tasks[tid])
    && count_tick_ends_after(l, last_poll_idx_for_id(l, tid)) >= s.limits.max_wake_ticks
  ==> waiting(s.workers[w]).contains(tid)
}

/// ASSUMED: thieves may take other tasks out of w's queue, but not tid. A runtime with several workers steals of itself, and nothing in it
/// keeps tid from that. So this is sure to hold only if the runtime has one worker, or if stealing is switched off (`never_steal`). Else it
/// holds for a task that nobody happens to steal. For a task that may be stolen there is `crate::stealing`.
pub open spec fn stays_with_its_worker(s: RuntimeState, w: WorkerId, tid: TaskId) -> bool {
  nobody_steals(s.workers[w].queue, tid)
}

pub open spec fn environment_ok(s: RuntimeState, w: WorkerId, tid: TaskId) -> bool {
  &&& stays_with_its_worker(s, w, tid)
  &&& somebody_wakes_in_time(s, w, tid)
  // ASSUMED of the program: the code has no such limit. If other threads spawn tasks faster than w polls them, the queue grows
  // without end, so it exceeds any limit at some time. From then on no task of w is covered.
  &&& waiting(s.workers[w]).len() <= s.limits.max_local_q
  &&& timers_sockets_and_task_behave(s.view(w), tid)
}

// === The theorem ===

/// THE FIRST START. tid is in w's queue, and has not finished.
pub open spec fn has_arrived(s: RuntimeState, w: WorkerId, tid: TaskId) -> bool {
  let l = s.workers[w];
  &&& owns(s, w, tid)
  &&& waiting(l).contains(tid)
  &&& !tid_returned_ready_before(l.worker, l.worker.len() as int, tid)
}

/// THE SECOND START. w has polled tid before. It does not matter where tid is now: in the queue, or waiting for something. A worker with
/// little to do often polls a task in the same tick in which it was spawned or woken. Such a task may never be in the queue between
/// two ticks, so the first start alone would leave it out.
pub open spec fn was_polled_before(s: RuntimeState, w: WorkerId, tid: TaskId) -> bool {
  owns(s, w, tid) && has_poll_for_id(s.workers[w].worker, tid)
}

/// The states are those between two ticks of w. One of the two starts holds from the end of the tick on in which tid joins the queue as
/// a new task (`a_spawned_task_has_a_start`, proven).
pub open spec fn theorem_applies(s: RuntimeState, w: WorkerId, tid: TaskId) -> bool {
  &&& runtime_ok(s, w)
  &&& task_logs_fit(s, w, tid)
  &&& environment_ok(s, w, tid)
  &&& has_arrived(s, w, tid) || was_polled_before(s, w, tid)
}

/// The worker may copy the `Joined` only at the end of the first tick. If it was stealing when tid joined, the stolen tasks go before tid.
/// This happens once at most: from then on the worker sees tid in its queue, and it steals only if the queue is empty. After that
/// tid has fewer than `max_local_q` others before it, like any task in the queue.
pub open spec fn ticks_to_first_poll(limits: Limits) -> nat {
  1 + local_wait(limits.max_local_q, limits.per_tick)
}

/// From one poll to the next: until the waker is called (a timer, a socket, or somebody else), which puts the task into the queue,
/// and then the wait there. The proof needs only 2 of the 4 ticks at the end: one until the called waker has put the task into
/// the queue, and one until the worker sees it there. The other 2 are slack.
pub open spec fn ticks_between_polls(limits: Limits) -> nat {
  limits.max_timer_rounds + limits.max_io_rounds + limits.max_wake_ticks
    + local_wait(limits.max_local_q, limits.per_tick) + 4
}

pub open spec fn ticks_to_finish(limits: Limits) -> nat {
  ticks_to_first_poll(limits) + limits.max_polls * ticks_between_polls(limits)
}

/// Worker w does n ticks, and the environment behaves all along.
pub open spec fn runs(s: RuntimeState, s2: RuntimeState, w: WorkerId, tid: TaskId, n: nat) -> bool {
  env_progress_n(
    |a: RuntimeState, b: RuntimeState| one_tick_of(a, b, w, tid), s, s2, n,
    |a: RuntimeState, t: TaskId| environment_ok(a, w, t), tid)
}

/// THE THEOREM. Proven in `proof::every_task_finishes`. Once a task is in the queue of its owner, or was polled before, it is
/// finished after so many ticks of the owner.
/// For any number of workers and any limits.
pub open spec fn every_task_finishes() -> bool {
  forall |s: RuntimeState, s2: RuntimeState, w: WorkerId, tid: TaskId|
    #[trigger] theorem_applies(s, w, tid) && #[trigger] runs(s, s2, w, tid, ticks_to_finish(s.limits))
    ==> task_polled_to_ready(s2.workers[w].worker, tid)
}

}
