use vstd::prelude::*;

// What happens to a queue, and what its worker does. Each event that names a task also says how often the task was polled
// before, and how often it was stolen since. That puts the events of one task in order, in whatever logs they are. So
// no log of the whole runtime is needed.

verus! {

/// Which worker.
pub type Wid = int;

/// Given at the spawn, unique in the runtime. Exists only in the proof.
pub type TaskId = nat;

/// A place that a task has in a queue. No two places are the same, also not in two queues.
pub ghost struct Entry {
  pub task: TaskId,
  /// How many polls of the task began before.
  pub turn: nat,
  /// How often it was stolen since the last one began.
  pub hop: nat,
}

pub ghost enum How {
  Spawned,
  /// By any thread. Also if the task yielded, or was woken during its poll: then its worker puts it here when it ends the poll.
  Woken,
  StolenFrom(Wid),
}

/// The log of a queue. All of it is written under the lock of the queue. A thread that waits for the lock is in no log.
pub ghost enum QueueEvent {
  /// The task got a place with `ahead` others before it.
  Joined { entry: Entry, how: How, ahead: nat },
  /// Another worker took the entry out, from wherever it was.
  StolenBy { entry: Entry, thief: Wid },
  /// The queue's own worker took the first entry out, to poll it. From here on the worker owns the task.
  Taken(Entry),
}

/// The worker's own log.
pub ghost enum WorkerEvent {
  TickBegin,
  TickEnd,
  /// The worker saw this in the log of its queue.
  Saw(QueueEvent),
  /// It looked for a task, and its queue was empty.
  FoundEmpty,
  /// Poll number `turn` of the task ended, counted from 1. Logged when the worker ends it under the lock of its queue, not before:
  /// if the task was woken during the poll, it is in the queue again by then.
  Polled { task: TaskId, turn: nat, ready: bool },
}

pub type QueueLog = Seq<QueueEvent>;
pub type WorkerLog = Seq<WorkerEvent>;

/// Who is in the queue now, front first.
pub open spec fn waiting(q: QueueLog) -> Seq<Entry>
  decreases q.len(),
{
  if q.len() == 0 {
    Seq::empty()
  } else {
    let before = waiting(q.drop_last());
    match q.last() {
      QueueEvent::Joined { entry, ahead, .. } => before.insert(ahead as int, entry),
      QueueEvent::StolenBy { entry, .. } => before.remove_value(entry),
      QueueEvent::Taken(entry) => before.remove_value(entry),
    }
  }
}

/// How often another task was put before this entry while it waited.
pub open spec fn n_put_before(q: QueueLog, entry: Entry) -> nat
  decreases q.len(),
{
  if q.len() == 0 {
    0
  } else {
    let (old, before) = (q.drop_last(), waiting(q.drop_last()));
    n_put_before(old, entry) + if before.contains(entry) && (q.last() matches QueueEvent::Joined { ahead, .. }
      && ahead <= before.index_of(entry)) { 1nat } else { 0 }
  }
}

/// What the worker saw of its queue's log.
pub open spec fn seen(l: WorkerLog) -> QueueLog
  decreases l.len(),
{
  if l.len() == 0 {
    Seq::empty()
  } else {
    let before = seen(l.drop_last());
    if let WorkerEvent::Saw(e) = l.last() { before.push(e) } else { before }
  }
}

/// How many tasks the worker took out of its queue, by its log from `start` to before `end`.
pub open spec fn n_taken(l: WorkerLog, start: int, end: int) -> nat
  decreases end - start,
{
  if start >= end {
    0
  } else {
    n_taken(l, start, end - 1) + if l[end - 1] matches WorkerEvent::Saw(QueueEvent::Taken(_)) { 1nat } else { 0 }
  }
}

pub open spec fn n_tick_ends(l: WorkerLog, start: int, end: int) -> nat
  decreases end - start,
{
  if start >= end {
    0
  } else {
    n_tick_ends(l, start, end - 1) + if l[end - 1] is TickEnd { 1nat } else { 0 }
  }
}

/// How many ticks ended after event i.
pub open spec fn ticks_since(l: WorkerLog, i: int) -> nat {
  n_tick_ends(l, i + 1, l.len() as int)
}

/// The events from b to e are a whole tick.
pub open spec fn is_tick(l: WorkerLog, b: int, e: int) -> bool {
  &&& 0 <= b < e < l.len() && l[b] is TickBegin && l[e] is TickEnd
  &&& forall |i: int| b < i < e ==> !(#[trigger] l[i] is TickBegin) && !(l[i] is TickEnd)
}

}
