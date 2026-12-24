use vstd::prelude::*;
use crate::events::*;
use crate::log::Log;
use crate::types::*;
#[cfg(verus_keep_ghost)]
use crate::invariants::looks_at_global_queue::yields_waiting;

// The log of the global queue, through which other threads hand tasks to the worker. Any
// thread writes the first two; only the worker writes the other two. `Log` stays the worker's own.

verus! {

pub enum GlobalEvent {
  /// A thread other than the worker won the wake of this task: it was idle, and nobody else will
  /// put it into a queue. This comes in the same step as the win. The task joins in a later one,
  /// and the system may hold the thread up in between.
  Waking(TID),
  /// A thread put in a new task or a wake.
  Joined(Joined),
  /// The worker took this entry out.
  Taken(Joined),
  /// The worker looked, and nothing was there.
  FoundEmpty,
}

pub type GlobalLog = Seq<GlobalEvent>;

/// What waits in the global queue after the first i events, oldest first.
pub open spec fn global_queue_at(g: GlobalLog, i: int) -> Seq<Joined>
  decreases i
{
  if i <= 0 {
    Seq::empty()
  } else {
    let prev = global_queue_at(g, i - 1);
    match g[i - 1] {
      GlobalEvent::Joined(entry) => prev.push(entry),
      GlobalEvent::Taken(_) => prev.drop_first(),
      GlobalEvent::Waking(_) | GlobalEvent::FoundEmpty => prev,
    }
  }
}

pub open spec fn global_queue(g: GlobalLog) -> Seq<Joined> {
  global_queue_at(g, g.len() as int)
}

/// TRUSTED of the channel: the worker gets the oldest entry, and finds nothing only if there
/// is nothing.
pub open spec fn first_in_first_out(g: GlobalLog) -> bool {
  forall |i: int| #![trigger g[i]] 0 <= i < g.len() ==> match g[i] {
    GlobalEvent::Waking(_) | GlobalEvent::Joined(_) => true,
    GlobalEvent::Taken(entry) =>
      global_queue_at(g, i).len() > 0 && global_queue_at(g, i)[0] == entry,
    GlobalEvent::FoundEmpty => global_queue_at(g, i).len() == 0,
  }
}

/// What the worker's looks found, by the global log. None: nothing.
pub open spec fn looks_in_global_log(g: GlobalLog) -> Seq<Option<Joined>>
  decreases g.len()
{
  if g.len() == 0 {
    Seq::empty()
  } else {
    let prev = looks_in_global_log(g.drop_last());
    match g.last() {
      GlobalEvent::Waking(_) | GlobalEvent::Joined(_) => prev,
      GlobalEvent::Taken(entry) => prev.push(Some(entry)),
      GlobalEvent::FoundEmpty => prev.push(None),
    }
  }
}

/// What the worker's looks found, by its own log.
pub open spec fn looks_in_log(l: Log) -> Seq<Option<Joined>>
  decreases l.len()
{
  if l.len() == 0 {
    Seq::empty()
  } else {
    let prev = looks_in_log(l.drop_last());
    if is_take_global(l.last()) { prev.push(get_global_entry(l.last())) } else { prev }
  }
}

/// Ties the two logs together: the worker writes each look into both.
pub open spec fn logs_agree(l: Log, g: GlobalLog) -> bool {
  looks_in_log(l) == looks_in_global_log(g)
}

/// Every yield that waits by the worker's log has an entry in the global queue.
pub open spec fn yields_are_queued(l: Log, g: GlobalLog) -> bool {
  forall |tid: TID| #[trigger] yields_waiting(l, tid)
    <= global_queue(g).to_multiset().count(Joined { id: tid, how: How::Yielded })
}

/// tid is on its way into the global queue: a thread won its wake and has not put it there yet.
pub open spec fn on_its_way(g: GlobalLog, tid: TID) -> bool {
  exists |w: int| 0 <= w < g.len() && #[trigger] g[w] == GlobalEvent::Waking(tid) && !joins_after(g, w, tid)
}

/// tid joins, as woken, after event w.
pub open spec fn joins_after(g: GlobalLog, w: int, tid: TID) -> bool {
  exists |j: int| w < j < g.len() && #[trigger] g[j] == GlobalEvent::Joined(Joined { id: tid, how: How::Woken })
}

/// Exactly k entries wait before an entry of tid.
pub open spec fn waits_in_global_queue_at(g: GlobalLog, tid: TID, k: nat) -> bool {
  k < global_queue(g).len() && global_queue(g)[k as int].id == tid
}

pub proof fn global_queue_prefix(a: GlobalLog, b: GlobalLog, i: int)
  requires
    0 <= i <= a.len() <= b.len(),
    a =~= b.take(a.len() as int),
  ensures
    global_queue_at(a, i) == global_queue_at(b, i),
  decreases i,
{
  if i > 0 {
    global_queue_prefix(a, b, i - 1);
    assert(a[i - 1] == b.take(a.len() as int)[i - 1]);
  }
}

proof fn looks_grow(g: GlobalLog, g2: GlobalLog)
  requires
    g.is_prefix_of(g2),
  ensures
    looks_in_global_log(g).is_prefix_of(looks_in_global_log(g2)),
  decreases g2.len(),
{
  if g.len() == g2.len() {
    assert(g =~= g2);
  } else {
    assert(g.is_prefix_of(g2.drop_last()));
    looks_grow(g, g2.drop_last());
  }
}

/// The bound of one wait in the global queue: whatever joins meanwhile, the entry with k others
/// ahead of it is what the look number k + 1 finds.
pub proof fn out_after_its_place_in_line(g: GlobalLog, g2: GlobalLog, k: nat)
  requires
    g.is_prefix_of(g2),
    first_in_first_out(g2),
    k < global_queue(g).len(),
    looks_in_global_log(g2).len() > looks_in_global_log(g).len() + k,
  ensures
    looks_in_global_log(g2)[looks_in_global_log(g).len() as int + k] == Some(global_queue(g)[k as int]),
  decreases g2.len() - g.len(),
{
  if g.len() == g2.len() {
    assert(g =~= g2);
  } else {
    let n = g.len() as int;
    let g1 = g2.take(n + 1);
    assert(g1.drop_last() =~= g);
    assert(g1.last() == g2[n]);
    assert(g =~= g2.take(n));
    global_queue_prefix(g, g2, n);
    global_queue_prefix(g, g1, n);
    assert(g1.is_prefix_of(g2));
    match g2[n] {
      GlobalEvent::Joined(entry) => {
        assert(global_queue(g1) == global_queue(g).push(entry));
        out_after_its_place_in_line(g1, g2, k);
      },
      GlobalEvent::Taken(entry) => {
        if k == 0 {
          looks_grow(g1, g2);
          let at = looks_in_global_log(g).len() as int;
          assert(looks_in_global_log(g1)[at] == Some(entry));
          assert(looks_in_global_log(g2)[at] == looks_in_global_log(g1)[at]);
        } else {
          assert(global_queue(g1) == global_queue(g).drop_first());
          out_after_its_place_in_line(g1, g2, (k - 1) as nat);
        }
      },
      GlobalEvent::Waking(_) => {
        assert(global_queue(g1) == global_queue(g));
        out_after_its_place_in_line(g1, g2, k);
      },
      GlobalEvent::FoundEmpty => { },
    }
  }
}

/// The same for the worker's log, which agrees with the global one: the worker takes the entry
/// with its look number k + 1.
pub proof fn taken_after_its_place_in_line(l: Log, l2: Log, g: GlobalLog, g2: GlobalLog, k: nat)
  requires
    logs_agree(l, g),
    logs_agree(l2, g2),
    g.is_prefix_of(g2),
    first_in_first_out(g2),
    k < global_queue(g).len(),
    looks_in_log(l2).len() > looks_in_log(l).len() + k,
  ensures
    looks_in_log(l2)[looks_in_log(l).len() as int + k] == Some(global_queue(g)[k as int]),
{
  out_after_its_place_in_line(g, g2, k);
}

}
