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
use crate::framework::{action_safety::action_safety_satisfied, module_spec::env_progress_n};
#[cfg(verus_keep_ghost)]
use crate::reactor::{invariants::reactor_inv, reactor_progress};
#[cfg(verus_keep_ghost)]
use crate::utilities::invariants::{resource_ownership::resource_ownership, wakeup_guarantee::utilities_inv};

// The theorem follows one task and counts only the ticks of the worker w that owns it.

verus! {

// === What holds of the runtime ===

/// What holds of worker w, and how its logs fit together. Asks nothing of the other workers: they may sleep, hang, or
/// be in the middle of a tick.
pub open spec fn runtime_ok(s: RuntimeState, w: Wid) -> bool {
  let l = s.workers[w];
  &&& s.has_worker(w)
  &&& s.limits.per_tick >= 1
  &&& wakes_go_to_owner(s, w)
  &&& forall |tid: TaskId| #[trigger] l.tasks.contains_key(tid) ==> owns(s, w, tid)
  &&& forall |tid: TaskId| #[trigger] l.others.contains_key(tid) ==> !owns(s, w, tid)
  // PROVEN in lion-executor.
  &&& copy_is_right(l)
  &&& executor_inv(l.worker, s.limits.per_tick)
  // PROVEN of the functions of the reactor. That the handles call only those is trusted.
  &&& reactor_inv(l.reactor)
  // ASSUMED, as in the theorem for one worker: each timer and socket operation in the log of a task or other future has its
  // event in the reactor's log, and the other way around, and the polls fit to the worker's log. Not true if a task of w drops
  // a sleep or socket that a task of another worker made.
  &&& action_mediation_state(s.view_with_others(w))
  &&& observation_consistency_state(s.view(w))
  &&& forall |tid: TaskId| #[trigger] l.tasks.contains_key(tid) ==> utilities_inv(l.tasks[tid])
  // A future that is no task keeps the rule on timers and sockets too: it uses only its own. Else it could set its waker for
  // a socket of tid again and again, and tid would never hear of it.
  &&& forall |tid: TaskId| #[trigger] l.others.contains_key(tid)
        ==> action_safety_satisfied(resource_ownership(), l.others[tid])
}

/// Nothing is ever removed from a log, and the numbers stay.
pub open spec fn logs_grow(s: RuntimeState, s2: RuntimeState) -> bool {
  &&& s2.workers.len() == s.workers.len() && s2.limits == s.limits
  &&& forall |v: Wid| 0 <= v < s.workers.len() ==> worker_logs_grow(s.workers[v], #[trigger] s2.workers[v])
}

pub open spec fn worker_logs_grow(l: WorkerLogs, l2: WorkerLogs) -> bool {
  &&& l.queue.is_prefix_of(l2.queue)
  &&& l.worker.is_prefix_of(l2.worker)
  &&& l.reactor.is_prefix_of(l2.reactor)
  &&& task_logs_grow(l.tasks, l2.tasks)
  &&& task_logs_grow(l.others, l2.others)
}

/// ASSUMED: if the logs of the reactor and of the task show that the task's waker was called, then the
/// log of its queue shows the wake too, one tick later at most, or the task was polled meanwhile. The
/// `Waking` may be that of another thread which was faster and is held up now.
pub open spec fn called_wakers_wake(s: RuntimeState, s2: RuntimeState, w: Wid) -> bool {
  forall |tid: TaskId| #[trigger] owns(s, w, tid) && waker_was_called(s.view(w), tid) ==> {
    ||| is_woken(s, w, tid)
    ||| is_woken(s2, w, tid)
    ||| has_poll_task_for_id_after(s2.workers[w].worker, tid, s.workers[w].worker.len() as int)
  }
}

/// One step: worker w does one tick. Meanwhile all other threads do as much as they like, or nothing.
pub open spec fn one_tick_of(s: RuntimeState, s2: RuntimeState, w: Wid) -> bool {
  &&& logs_grow(s, s2)
  &&& runtime_ok(s2, w)
  &&& executor_progress(s.workers[w].worker, s2.workers[w].worker, s.limits.per_tick)
  // PROVEN in lion-executor (`Executor::tick`): the worker looks at its queue in every tick, so it copies all that was
  // there before.
  &&& s.workers[w].queue.is_prefix_of(copied(s2.workers[w].worker))
  // ASSUMED, as in the theorem for one worker: w's reactor does one round. The code calls it once in each tick, but no
  // proof links the logs of the two crates.
  &&& reactor_progress(s.workers[w].reactor, s2.workers[w].reactor)
  &&& action_mediation_step(s.view_with_others(w), s2.view_with_others(w))
  &&& observation_consistency_step(s.view(w), s2.view(w))
  &&& called_wakers_wake(s, s2, w)
}

// === What is assumed of threads and the system, at every state of the run ===

/// ASSUMED: whoever won the wake of tid puts it into the queue in time. Counted in ticks of the owner, from the place where
/// its own log names the `Waking`. It does not matter which thread won, nor how long it takes in seconds.
pub open spec fn woken_task_joins_in_time(s: RuntimeState, w: Wid, tid: TaskId) -> bool {
  let l = s.workers[w].worker;
  forall |i: int| #[trigger] is_waking_at(l, i, tid) && count_tick_ends_after(l, i) >= s.limits.max_wake_ticks
    ==> !on_its_way_since(s.workers[w].queue, copied(l.take(i)).len() as int, tid)
}

/// ASSUMED, as in the theorem for one worker: if tid waits only for another task or thread, then somebody
/// wakes it, and it is in the queue in time. Counted in ticks of the owner, from its last poll.
pub open spec fn somebody_wakes_in_time(s: RuntimeState, w: Wid, tid: TaskId) -> bool {
  let l = s.workers[w].worker;
  s.workers[w].tasks.contains_key(tid)
    && last_poll_is_pending(l, tid)
    && waits_only_for_task_wake(s.workers[w].tasks[tid])
    && count_tick_ends_after(l, last_poll_idx_for_id(l, tid)) >= s.limits.max_wake_ticks
  ==> waiting(s.workers[w]).contains(tid)
}

pub open spec fn environment_ok(s: RuntimeState, w: Wid, tid: TaskId) -> bool {
  &&& woken_task_joins_in_time(s, w, tid)
  &&& somebody_wakes_in_time(s, w, tid)
  &&& waiting(s.workers[w]).len() <= s.limits.max_local_q
  &&& timers_sockets_and_task_behave(s.view(w), tid)
}

// === The theorem ===

/// tid is in w's queue with k tasks before it, and has not finished.
pub open spec fn has_arrived(s: RuntimeState, w: Wid, tid: TaskId, k: nat) -> bool {
  let l = s.workers[w];
  &&& owns(s, w, tid)
  &&& k < waiting(l).len() && waiting(l)[k as int] == tid
  &&& !tid_returned_ready_before(l.worker, l.worker.len() as int, tid)
}

pub open spec fn theorem_applies(s: RuntimeState, w: Wid, tid: TaskId, k: nat) -> bool {
  &&& runtime_ok(s, w)
  &&& environment_ok(s, w, tid)
  &&& has_arrived(s, w, tid, k)
}

/// The worker may copy the `Joined` only at the end of the first tick.
pub open spec fn ticks_to_first_poll(limits: Limits, k: nat) -> nat {
  1 + local_wait(k, limits.per_tick)
}

/// From one poll to the next: until the waker is called (a timer, a socket, or somebody else), until the
/// thread that won puts the task into the queue, and then the wait there.
pub open spec fn ticks_between_polls(limits: Limits) -> nat {
  limits.max_timer_rounds + limits.max_io_rounds + 2 * limits.max_wake_ticks
    + local_wait(limits.max_local_q, limits.per_tick) + 4
}

pub open spec fn ticks_to_finish(limits: Limits, k: nat) -> nat {
  ticks_to_first_poll(limits, k) + limits.max_polls * ticks_between_polls(limits)
}

/// Worker w does n ticks, and the environment behaves all along.
pub open spec fn runs(s: RuntimeState, s2: RuntimeState, w: Wid, tid: TaskId, n: nat) -> bool {
  env_progress_n(
    |a: RuntimeState, b: RuntimeState| one_tick_of(a, b, w), s, s2, n,
    |a: RuntimeState, t: TaskId| environment_ok(a, w, t), tid)
}

/// THE THEOREM, NOT PROVEN YET. Once a task is in the queue of its owner, it is finished after so many ticks of the owner.
/// For any number of workers and any limits.
pub open spec fn every_task_finishes() -> bool {
  forall |s: RuntimeState, s2: RuntimeState, w: Wid, tid: TaskId, k: nat|
    #[trigger] theorem_applies(s, w, tid, k) && #[trigger] runs(s, s2, w, tid, ticks_to_finish(s.limits, k))
    ==> task_polled_to_ready(s2.workers[w].worker, tid)
}

}
