use vstd::prelude::*;
use crate::types::{TID, TaskView, PollResult, WorkerId};

verus! {

/// Why a task joins the queue.
pub enum How {
  /// It is new, so no earlier event names it.
  Spawned,
  /// It was woken, or it yielded: that is a wake by the task itself.
  Woken,
}

/// A task that joins the queue.
pub struct Joined {
  pub id: TID,
  pub how: How,
}

pub open spec fn ids(joined: Seq<Joined>) -> Seq<TID> {
  joined.map_values(|j: Joined| j.id)
}

// Inbound: external calls into Executor (has Begin/End phases)
// Following the paper's design: result=None means Begin, Some means End
pub enum InboundCall {
  Tick { result: Option<()> },  // None=Begin, Some=End
}

// Outbound: operations initiated by Executor (no phases, atomic)
pub enum OutboundCall {
  /// The task was the first in the queue.
  PollTask {
    task_id: TID,
    task: Option<TaskView>,
    result: PollResult<()>,
    /// Queue entries this poll used up; see `fifo_queue_at`.
    consumed: nat,
  },
  Park,
}

/// What happens to the worker's queue, besides that the worker takes the first task for a poll.
/// Any thread lets tasks join, and any other worker may steal. The worker sees that when it next locks the queue, and its log names
/// it from then on.
pub enum QueueEvent {
  /// A task got its place at the back. One that was woken was idle until this step, or its poll ended in it.
  Joined(Joined),
  /// Another worker stole these tasks: the first ones of the queue, in order. PLANNED: no code does this yet. The thief will log it
  /// in the log of this queue, in the hold of the lock in which it takes them.
  StolenBy { ids: Seq<TID>, thief: WorkerId },
  /// The worker of this queue stole tasks from another one. `first` goes straight to its poll and never joins this queue. `rest`, which
  /// may be empty, goes before all that is in this queue, in order. PLANNED, too: it will log this in the hold of the lock of
  /// its own queue.
  StolenFrom { first: TID, rest: Seq<TID>, victim: WorkerId },
  /// The worker looked, and nothing was there.
  FoundEmpty,
}

pub enum ExecutorEvent {
  Inbound(InboundCall),
  Outbound(OutboundCall),
  Queue(QueueEvent),
}

// === Inbound predicates ===

pub open spec fn is_tick_begin(e: ExecutorEvent) -> bool {
  matches!(e, ExecutorEvent::Inbound(InboundCall::Tick { result: None }))
}

pub open spec fn is_tick_end(e: ExecutorEvent) -> bool {
  matches!(e, ExecutorEvent::Inbound(InboundCall::Tick { result: Some(_) }))
}

// === Outbound predicates ===

pub open spec fn is_poll_task(e: ExecutorEvent) -> bool {
  matches!(e, ExecutorEvent::Outbound(OutboundCall::PollTask { .. }))
}

pub open spec fn is_park(e: ExecutorEvent) -> bool {
  matches!(e, ExecutorEvent::Outbound(OutboundCall::Park { .. }))
}

/// Something that any thread may have done to the queue.
pub open spec fn is_news(e: ExecutorEvent) -> bool {
  e matches ExecutorEvent::Queue(q) && !(q is FoundEmpty)
}

pub open spec fn is_found_empty(e: ExecutorEvent) -> bool {
  e == ExecutorEvent::Queue(QueueEvent::FoundEmpty)
}

/// Another worker stole from this queue.
pub open spec fn is_stolen(e: ExecutorEvent) -> bool {
  e matches ExecutorEvent::Queue(q) && q is StolenBy
}

/// The worker of this queue stole from another one.
pub open spec fn is_theft(e: ExecutorEvent) -> bool {
  e matches ExecutorEvent::Queue(q) && q is StolenFrom
}

pub open spec fn is_steal(q: QueueEvent) -> bool {
  q is StolenBy || q is StolenFrom
}

/// Another worker stole tid from this queue.
pub open spec fn loses(e: ExecutorEvent, tid: TID) -> bool {
  e matches ExecutorEvent::Queue(QueueEvent::StolenBy { ids, .. }) && ids.contains(tid)
}

/// tid came to this worker by a steal.
pub open spec fn brings(e: ExecutorEvent, tid: TID) -> bool {
  e matches ExecutorEvent::Queue(QueueEvent::StolenFrom { first, rest, .. }) && (first == tid || rest.contains(tid))
}

/// tid gets a place in the queue.
pub open spec fn joins(e: ExecutorEvent, tid: TID) -> bool {
  e matches ExecutorEvent::Queue(QueueEvent::Joined(j)) && j.id == tid
}

// === Accessors ===

pub open spec fn get_poll_task_id(e: ExecutorEvent) -> TID {
  match e {
    ExecutorEvent::Outbound(OutboundCall::PollTask { task_id, .. }) => task_id,
    _ => arbitrary(),
  }
}

pub open spec fn get_poll_result(e: ExecutorEvent) -> PollResult<()> {
  match e {
    ExecutorEvent::Outbound(OutboundCall::PollTask { result, .. }) => result,
    _ => arbitrary(),
  }
}

pub open spec fn get_poll_consumed(e: ExecutorEvent) -> nat {
  match e {
    ExecutorEvent::Outbound(OutboundCall::PollTask { consumed, .. }) => consumed,
    _ => arbitrary(),
  }
}

pub open spec fn get_poll_task(e: ExecutorEvent) -> Option<TaskView> {
  match e {
    ExecutorEvent::Outbound(OutboundCall::PollTask { task, .. }) => task,
    _ => arbitrary(),
  }
}

/// tid joins the queue as a new task.
pub open spec fn spawns(e: ExecutorEvent, tid: TID) -> bool {
  e == ExecutorEvent::Queue(QueueEvent::Joined(Joined { id: tid, how: How::Spawned }))
}

}
