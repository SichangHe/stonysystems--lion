use vstd::prelude::*;
use crate::composed::spec::types::TaskId;
use crate::in_time::state::*;
#[cfg(verus_keep_ghost)]
use crate::in_time::{assumptions::ticks_are_limited, code::code_is_right};
use crate::stealing::spec::state::*;
#[cfg(verus_keep_ghost)]
use crate::stealing::spec::assumptions::queues_are_limited;
#[cfg(verus_keep_ghost)]
use crate::utilities::invariants::wakeup_guarantee::utilities_inv;
use crate::utilities::spec::{events::*, log::{Log as TaskLog, *}};

// How the program of a user takes part in the theorem: what each of its tasks promises, and what channels promise.

verus! {

pub open spec fn sent(c: UID) -> UtilityEvent {
  UtilityEvent::Outbound(OutboundCall::Sent { uid: c })
}

/// The task did its part at channel c: it sent, or nobody was there any more to get it.
pub open spec fn settles(e: UtilityEvent, c: UID) -> bool {
  e == sent(c) || e == UtilityEvent::Outbound(OutboundCall::ReceiverGone { uid: c })
}

pub open spec fn has_settled(entries: Seq<UtilityEvent>, c: UID) -> bool {
  exists |k: int| 0 <= k < entries.len() && settles(#[trigger] entries[k], c)
}

pub open spec fn received(c: UID) -> UtilityEvent {
  UtilityEvent::Outbound(OutboundCall::Received { uid: c })
}

pub open spec fn waits_for_channel(c: UID) -> UtilityEvent {
  UtilityEvent::Outbound(OutboundCall::PassWaker { uid: c })
}

// === What a task promises ===
//
// The user writes it. Verus checks `at_finish` where the task is spawned, and `may_wait_for` at each receive. That this holds of the logs of a run
// is ASSUMED: that the log of the task in the run is the one that its code wrote to. And Verus lets a task await a future that writes no log.

/// What the program put into the log, itself or by a channel. Not here: when polls begin and end, and what they wait for.
pub open spec fn is_entry(e: UtilityEvent) -> bool {
  match e {
    UtilityEvent::NonRuntime(_) => true,
    UtilityEvent::Outbound(OutboundCall::Sent { .. }) => true,
    UtilityEvent::Outbound(OutboundCall::ReceiverGone { .. }) => true,
    UtilityEvent::Outbound(OutboundCall::Received { .. }) => true,
    _ => false,
  }
}

pub open spec fn entries_of(l: TaskLog) -> Seq<UtilityEvent> {
  l.filter(|e| is_entry(e))
}

pub ghost struct Promise {
  /// The only things that the task ever waits for.
  pub may_wait_for: Set<UID>,
  /// What its entries say once it is finished.
  pub at_finish: spec_fn(Seq<UtilityEvent>) -> bool,
}

/// The task asked to be woken.
pub open spec fn is_wait(e: UtilityEvent) -> bool {
  is_register_timer(e) || is_succ_set_waker(e) || is_defer(e) || is_pass_waker(e)
}

pub open spec fn waits_only_for(l: TaskLog, channels: Set<UID>) -> bool {
  forall |k: int| 0 <= k < l.len() && is_wait(#[trigger] l[k]) ==> is_pass_waker(l[k]) && channels.contains(get_pass_waker_uid(l[k]))
}

pub open spec fn is_poll_end_ready(e: UtilityEvent) -> bool {
  is_poll_end(e) && !is_poll_end_pending(e)
}

pub open spec fn keeps_promise(l: TaskLog, p: Promise) -> bool {
  &&& waits_only_for(l, p.may_wait_for)
  &&& forall |k: int| 0 <= k < l.len() && is_poll_end_ready(#[trigger] l[k]) ==> (p.at_finish)(entries_of(l))
}

// === What the runtime promises of the log of a task ===

pub open spec fn n_poll_ends(l: TaskLog) -> nat
  decreases l.len(),
{
  if l.len() == 0 { 0 } else { n_poll_ends(l.drop_last()) + if is_poll_end(l.last()) { 1nat } else { 0 } }
}

/// The task's log and the workers' logs tell of the same polls, and each poll that ends Pending has asked for a wake.
pub open spec fn polls_fit(s: RuntimeState, tid: TaskId) -> bool {
  let l = s.tasks[tid];
  &&& s.tasks.contains_key(tid) && utilities_inv(l)
  &&& forall |k: int| 0 <= k < l.len() ==> (#[trigger] is_poll_begin(l[k]) <==> k == 0 || is_poll_end(l[k - 1]))
  &&& forall |k: int| 0 <= k < l.len() && is_poll_end_ready(#[trigger] l[k]) ==> k == l.len() - 1
  &&& n_polls(s, tid) == n_poll_ends(l)
  &&& is_finished(s, tid) <==> l.len() > 0 && is_poll_end_ready(l.last())
}

// === What a channel for one value promises ===

/// In the step after moment i, tid logged its entry k.
pub open spec fn logs_at(run: TimedRun, tid: TaskId, i: int, k: int) -> bool {
  &&& 0 <= i < run.len() - 1
  &&& run[i].state.tasks[tid].len() <= k < run[i + 1].state.tasks[tid].len()
}

/// 1. Once a task has logged that it did its part, the channel is settled. It stays so.
pub open spec fn sends_settle(run: TimedRun, tid: TaskId, c: UID) -> bool {
  &&& forall |i: int| 0 <= i < run.len() && run[i].state.tasks.contains_key(tid) && #[trigger] has_settled(run[i].state.tasks[tid], c) ==> run[i].settled.contains(c)
  &&& forall |i: int| 0 <= i < run.len() - 1 && #[trigger] run[i].settled.contains(c) ==> run[i + 1].settled.contains(c)
}

/// 2. A task waits only at a channel that is not settled.
pub open spec fn nobody_waits_in_vain(run: TimedRun, tid: TaskId, c: UID) -> bool {
  forall |i: int, k: int| #[trigger] logs_at(run, tid, i, k) && run[i + 1].state.tasks[tid][k] == waits_for_channel(c)
    ==> !run[i].settled.contains(c)
}

/// 3. When the poll ends in which a task sent, the receiver does not wait for this channel any more.
///
/// FALSE if a poll begins to receive, gives that up, and then waits for something else, as a timeout does. The layer has nothing of this kind.
pub open spec fn sends_wake(run: TimedRun, sender: TaskId, receiver: TaskId, c: UID) -> bool {
  forall |i: int, k: int, end: int| 0 <= i < run.len() && run[i].state.tasks.contains_key(sender) && 0 <= k < end < run[i].state.tasks[sender].len()
    && settles(#[trigger] run[i].state.tasks[sender][k], c) && is_poll_end(#[trigger] run[i].state.tasks[sender][end])
    ==> !waits_now_for(run[i].state, receiver, c)
}

pub open spec fn waits_now_for(s: RuntimeState, tid: TaskId, c: UID) -> bool {
  let l = s.tasks[tid];
  is_idle(s, tid) && exists |t: int| #[trigger] in_current_poll_cycle(l, t, l.len() - 1) && l[t] == waits_for_channel(c)
}

/// 4. No false wake: a task that has never waited for anything but this channel is polled again only once it is settled.
pub open spec fn wakes_have_a_cause(run: TimedRun, tid: TaskId, c: UID) -> bool {
  forall |i: int, k: int| #[trigger] logs_at(run, tid, i, k) && k > 0 && is_poll_begin(run[i + 1].state.tasks[tid][k])
    && waits_only_for(run[i + 1].state.tasks[tid].take(k), set![c])
    ==> run[i].settled.contains(c)
}

pub open spec fn channel_keeps_its_promises(run: TimedRun, sender: TaskId, receiver: TaskId, c: UID) -> bool {
  sends_settle(run, sender, c) && nobody_waits_in_vain(run, receiver, c) && sends_wake(run, sender, receiver, c)
    && wakes_have_a_cause(run, receiver, c)
}

// === A task of a program, in a run ===

/// The run begins when tid is spawned. This is all that the theorem needs of tid, but for what it waits for and how many polls it takes. These two follow from the program.
pub open spec fn runs_from_the_start(run: TimedRun, tid: TaskId, limits: TimeLimits, promise: Promise) -> bool {
  &&& run.len() > 0 && time_goes_on(run) && code_is_right(run, tid)
  &&& has_one_owner(run[0].state, tid) && is_somewhere(run[0].state, tid) && run[0].state.tasks[tid].len() == 0
  &&& ticks_are_limited(run, limits)
  &&& forall |i: int| 0 <= i < run.len() ==> {
    &&& queues_are_limited(#[trigger] states(run)[i], tid) && polls_fit(states(run)[i], tid)
    &&& keeps_promise(states(run)[i].tasks[tid], promise)
  }
}

/// The run from moment s on.
pub open spec fn later(run: TimedRun, s: int) -> TimedRun {
  run.skip(s)
}

}
