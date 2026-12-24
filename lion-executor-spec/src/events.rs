use vstd::prelude::*;
use crate::types::{TID, TaskView, PollResult};

verus! {

/// Why a task joins a queue.
pub enum How {
  /// It is new, so no earlier event names it.
  Spawned,
  /// It was woken.
  Woken,
  /// It yielded: it wants to run again after others.
  Yielded,
}

/// A task that joins a queue.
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
#[allow(inconsistent_fields)]
pub enum OutboundCall {
  PollTask {
    task_id: TID,
    task: Option<TaskView>,
    result: PollResult<()>,
    /// Queue entries this poll used up; see `fifo_queue_at`.
    consumed: nat,
    /// The tasks that joined the local queue during the turn, in order: spawned or woken by
    /// the poll, or queued again after it.
    joined: Seq<Joined>,
    /// The task yielded in this turn, and went into the global queue.
    yielded: bool,
  },
  Park {
    /// The tasks that joined the local queue during the park, which the reactor woke.
    joined: Seq<Joined>,
  },
  /// `joined` joined the local queue since the last event, outside of a turn and of a park:
  /// spawned or woken on this thread by code that runs between two ticks.
  Wakes {
    joined: Seq<Joined>,
  },
  /// The worker looked at the global queue and took its oldest entry, or found none. The
  /// global queue has a log of its own: see `global_log`.
  TakeGlobal {
    entry: Option<Joined>,
    /// It was the turn to look there before the local queue. The task then joins the local queue
    /// at the front, and this turn polls it. Otherwise the local queue was empty or the worker is
    /// about to sleep, and the task joins at the back.
    first: bool,
  },
}

pub enum ExecutorEvent {
  Inbound(InboundCall),
  Outbound(OutboundCall),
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

pub open spec fn is_take_global(e: ExecutorEvent) -> bool {
  matches!(e, ExecutorEvent::Outbound(OutboundCall::TakeGlobal { .. }))
}

/// The worker looked at the global queue before the local one.
pub open spec fn is_look_first(e: ExecutorEvent) -> bool {
  matches!(e, ExecutorEvent::Outbound(OutboundCall::TakeGlobal { first: true, .. }))
}

pub open spec fn is_wakes(e: ExecutorEvent) -> bool {
  matches!(e, ExecutorEvent::Outbound(OutboundCall::Wakes { .. }))
}

// === Accessors ===

/// The tasks that joined the local queue in this event.
pub open spec fn get_joined(e: ExecutorEvent) -> Seq<Joined> {
  match e {
    ExecutorEvent::Outbound(OutboundCall::PollTask { joined, .. }) => joined,
    ExecutorEvent::Outbound(OutboundCall::Park { joined }) => joined,
    ExecutorEvent::Outbound(OutboundCall::Wakes { joined }) => joined,
    ExecutorEvent::Outbound(OutboundCall::TakeGlobal { entry: Some(entry), .. }) => seq![entry],
    _ => Seq::empty(),
  }
}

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

pub open spec fn get_poll_yielded(e: ExecutorEvent) -> bool {
  match e {
    ExecutorEvent::Outbound(OutboundCall::PollTask { yielded, .. }) => yielded,
    _ => arbitrary(),
  }
}

pub open spec fn get_global_entry(e: ExecutorEvent) -> Option<Joined> {
  match e {
    ExecutorEvent::Outbound(OutboundCall::TakeGlobal { entry, .. }) => entry,
    _ => arbitrary(),
  }
}

/// The event names tid as a new task that joined the local queue.
pub open spec fn spawns(e: ExecutorEvent, tid: TID) -> bool {
  get_joined(e).contains(Joined { id: tid, how: How::Spawned })
}

}
