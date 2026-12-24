use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use crate::composed::spec::wakes::{socket_waker_called, timer_waker_called};
#[cfg(verus_keep_ghost)]
use crate::executor::proof::local_wait::local_wait;
#[cfg(verus_keep_ghost)]
use crate::framework::module_spec::env_progress_n;
use crate::stealing::spec::assumptions::*;
use crate::stealing::spec::events::*;
use crate::stealing::spec::rules::*;
use crate::stealing::spec::state::*;
use crate::utilities::spec::log as task_log;

// The theorem follows one task. At each moment it counts the ticks of the worker on which the task depends just then.
//
// It needs no rule about who wakes a sleeping worker, neither here nor in its proof. A worker with a task in its queue goes on with
// its ticks, as a sleep in a tick ends after a while by itself. That limit on the sleep must stay. If such a rule fails, a task
// is stolen later or not at all, and its own worker polls it. Only if that worker hangs does the task need a thief, and the
// theorem does not promise one.

verus! {

/// Our task depends on w now, so w must go on with its ticks. In a queue, in the hands of a thief, and during a poll, that is
/// one worker. An idle task depends on the workers whose reactors have what it waits for, or, if it waits only for
/// another task or thread, on its owner, whose ticks are then only the clock.
pub open spec fn depends_on(s: RuntimeState, tid: TaskId, w: Wid) -> bool {
  ||| in_queue_of(s, w, tid)
  ||| in_hands_of(s, w, tid)
  ||| exists |turn: nat| #[trigger] is_with(s, w, tid, turn)
        && !(poll_has_ended(s.workers[w].worker, tid, turn) && waits_for_a_reactor(s, tid))
  ||| s.has_worker(w) && waits_for_reactor_of(s, w, tid)
        && exists |v: Wid, turn: nat, i: int| is_idle(s, v, tid, turn, i)
}

/// Between s and s2 some worker took the task out of a queue: to poll it, or as a thief.
pub open spec fn was_taken_or_stolen(s: RuntimeState, s2: RuntimeState, tid: TaskId) -> bool {
  exists |w: Wid, i: int| s.has_worker(w) && s.workers[w].queue.len() <= i < s2.workers[w].queue.len()
    && match #[trigger] s2.workers[w].queue[i] {
      QueueEvent::StolenBy { entry, .. } => entry.task == tid,
      QueueEvent::Taken(entry) => entry.task == tid,
      _ => false,
    }
}

/// ASSUMED: if the waker of our idle task was called, then the task is in its owner's queue one step later at most, or was there. The
/// reactor calls it within a tick, and the call ends when the task is in the queue.
pub open spec fn called_waker_wakes(s: RuntimeState, s2: RuntimeState, tid: TaskId) -> bool {
  forall |w: Wid, turn: nat, i: int| #[trigger] is_idle(s, w, tid, turn, i) && waker_was_called(s, tid)
    ==> was_woken(s2.workers[w].queue, tid, turn)
}

/// The reactor that has the timer or socket called the waker, or the task yielded.
pub open spec fn waker_was_called(s: RuntimeState, tid: TaskId) -> bool {
  let l = s.tasks[tid];
  let last = l.len() - 1;
  ||| task_log::has_defer_in_current_poll(l, last)
  ||| exists |t: int| #[trigger] task_log::waits_for_timer(l, t, last)
        && timer_waker_called(s.workers[s.events[(tid, t)].0].reactor, s.events[(tid, t)].1)
  ||| exists |t: int, reading: bool| #[trigger] task_log::waits_for_socket(l, t, reading, last)
        && socket_waker_called(s.workers[s.events[(tid, t)].0].reactor, s.events[(tid, t)].1)
}

/// What each step of the run keeps to. Meanwhile all threads do as much as they like.
pub open spec fn step_ok(s: RuntimeState, s2: RuntimeState, tid: TaskId) -> bool {
  &&& logs_grow(s, s2)
  &&& runtime_ok(s2)
  &&& task_logs_fit(s2, tid)
  &&& forall |w: Wid| s.has_worker(w) && #[trigger] did_a_tick(s, s2, w) ==> tick_did_its_work(s, s2, w)
  // Only a poll writes into the log of our task.
  &&& (exists |w: Wid, turn: nat, i: int| is_idle(s, w, tid, turn, i)) && !was_taken_or_stolen(s, s2, tid)
        ==> s2.tasks[tid] == s.tasks[tid]
  &&& called_waker_wakes(s, s2, tid)
}

/// One step of the count: each worker on which our task depends does a whole tick, or the task is taken or stolen before. So
/// if a worker hangs, the task gets on as soon as another one steals it.
pub open spec fn one_step(s: RuntimeState, s2: RuntimeState, tid: TaskId) -> bool {
  &&& step_ok(s, s2, tid)
  &&& is_finished(s, tid) || was_taken_or_stolen(s, s2, tid)
        || forall |w: Wid| #[trigger] depends_on(s, tid, w) ==> did_a_tick(s, s2, w)
}

// === The theorem ===

pub open spec fn theorem_applies(s: RuntimeState, w: Wid, tid: TaskId, k: nat) -> bool {
  &&& runtime_ok(s)
  &&& task_logs_fit(s, tid)
  &&& environment_ok(s, tid)
  &&& waits_at(s, w, tid, k as int)
}

/// The worker may see the `Joined` only at the end of the first tick.
pub open spec fn steps_in_queue(limits: Limits, k: nat) -> nat {
  1 + local_wait(k + limits.max_put_before, limits.per_tick)
}

/// Each steal may cost a whole wait in the thief's queue, and before it a step in the thief's hands.
pub open spec fn steps_for_steals(limits: Limits) -> nat {
  limits.max_steals * (1 + steps_in_queue(limits, limits.max_queue))
}

/// From one poll to the next: the poll ends, the waker is called (a timer, a socket, or somebody else), which puts the task into the
/// queue, and then the wait there.
pub open spec fn steps_between_polls(limits: Limits) -> nat {
  limits.max_timer_rounds + limits.max_io_rounds + limits.max_wake_ticks + 3
    + steps_in_queue(limits, limits.max_queue) + steps_for_steals(limits)
}

pub open spec fn steps_to_finish(limits: Limits, k: nat) -> nat {
  // The last tick ends the last poll.
  steps_in_queue(limits, k) + steps_for_steals(limits) + limits.max_polls * steps_between_polls(limits) + 1
}

pub open spec fn runs(s: RuntimeState, s2: RuntimeState, tid: TaskId, n: nat) -> bool {
  env_progress_n(|a: RuntimeState, b: RuntimeState| one_step(a, b, tid), s, s2, n, |a: RuntimeState, t: TaskId| environment_ok(a, t), tid)
}

/// THE THEOREM, NOT PROVEN YET. Once a task is in the queue of some worker, it is finished after so many steps, whoever steals
/// it. For any number of workers and any limits.
pub open spec fn every_task_finishes() -> bool {
  forall |s: RuntimeState, s2: RuntimeState, w: Wid, tid: TaskId, k: nat|
    #[trigger] theorem_applies(s, w, tid, k) && #[trigger] runs(s, s2, tid, steps_to_finish(s.limits, k)) ==> is_finished(s2, tid)
}

}
