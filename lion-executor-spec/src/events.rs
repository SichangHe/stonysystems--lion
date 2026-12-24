use vstd::prelude::*;
use crate::types::{TID, TaskView, PollResult};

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
/// Any thread does the first two, in this order, and any other worker the third. The worker sees them when it next locks the
/// queue, and its log names them from then on.
pub enum QueueEvent {
  /// A thread won the wake of this task: it was idle, and nobody else will put it into the queue.
  /// This comes in the same step as the win. The task joins in a later one, and the system may
  /// hold the thread up in between. If a wake or a yield came during a poll, the worker wins it
  /// in the step that ends the poll.
  Waking(TID),
  /// A task got its place at the back.
  Joined(Joined),
  /// Another worker took the first task out of the queue. PLANNED: no code does this yet. The thief will log it in the queue's log,
  /// in the hold of the lock in which it takes the task, one event for each task.
  Stolen(TID),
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

pub open spec fn is_stolen(e: ExecutorEvent) -> bool {
  e matches ExecutorEvent::Queue(q) && q is Stolen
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
