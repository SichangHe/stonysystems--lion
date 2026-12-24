use vstd::prelude::*;
use crate::composed::proof::queue_wait::*;
use crate::composed::spec::runtime::*;
use crate::composed::spec::theorem::*;
use crate::composed::spec::types::TaskId;
use crate::executor::proof::progress::*;
use crate::executor::spec::log::*;
use crate::framework::module_spec::*;

// PART 1 OF THE PROOF: what holds of one tick holds over many.
//
// The theorem speaks of a run of n ticks. Here a run is cut into single ticks, or into two shorter runs. After each of them
// all that the theorem assumes still holds, and the logs have only grown.
//
// Five names for "n ticks", from the whole runtime down to one log:
//   `runs`            what the theorem says: a run of the whole runtime, in the words of the framework.
//   `ticks`           the same, one tick after the other. Parts 1 to 4 use this.
//   `queue_ticks`     only the logs of one worker and its queue. For the wait in the queue (`queue_wait.rs`).
//   `progress_n`      only the worker's own log. For the lemmas on the executor alone.
//   `rounds_without`  only the reactor and our task, while the task is not polled. For the wait for a waker (`reactor_wakes.rs`).
// Each part of the proof needs only some of the logs. The smaller ones can be read, and proven, without the rest.
//
// And three for "all is well": `runtime_ok` is what holds of the worker at any time. `state_ok` is that and all that is assumed of
// the task and the environment. `queue_ok` is the little that the wait in the queue needs of it.

verus! {

/// One tick of worker w, and the environment behaves after it.
pub open spec fn good_tick(s: RuntimeState, s2: RuntimeState, w: WorkerId, tid: TaskId) -> bool {
  one_tick_of(s, s2, w, tid) && environment_ok(s2, w, tid)
}

/// n such ticks, one after the other.
pub open spec fn ticks(s: RuntimeState, s2: RuntimeState, w: WorkerId, tid: TaskId, n: nat) -> bool
  decreases n,
{
  if n == 0 {
    s2 == s
  } else {
    exists |mid: RuntimeState| #[trigger] good_tick(s, mid, w, tid) && ticks(mid, s2, w, tid, (n - 1) as nat)
  }
}

/// All that the theorem assumes of a state, but where the task is.
pub open spec fn state_ok(s: RuntimeState, w: WorkerId, tid: TaskId) -> bool {
  &&& runtime_ok(s, w)
  &&& task_logs_fit(s, w, tid)
  &&& environment_ok(s, w, tid)
  &&& owns(s, w, tid)
}

// === A run is many ticks ===

proof fn states_in_a_row_are_ticks(row: Seq<RuntimeState>, w: WorkerId, tid: TaskId)
  requires
    row.len() >= 1,
    forall |i: int| 0 <= i < row.len() - 1 ==> one_tick_of(#[trigger] row[i], row[i + 1], w, tid),
    forall |i: int| 0 <= i < row.len() ==> environment_ok(#[trigger] row[i], w, tid),
  ensures
    ticks(row.first(), row.last(), w, tid, (row.len() - 1) as nat),
  decreases row.len(),
{
  if row.len() > 1 {
    let rest = row.skip(1);
    assert forall |i: int| 0 <= i < rest.len() - 1 implies one_tick_of(#[trigger] rest[i], rest[i + 1], w, tid) by {
      assert(rest[i] == row[i + 1] && rest[i + 1] == row[i + 2]);
    }
    states_in_a_row_are_ticks(rest, w, tid);
    assert(one_tick_of(row[0], row[1], w, tid));
    assert(good_tick(row.first(), rest.first(), w, tid));
  }
}

/// What it says: the run of the theorem is n good ticks. Why: the framework gives the run as a row of states, each one tick
/// after the one before.
pub proof fn a_run_is_ticks(s: RuntimeState, s2: RuntimeState, w: WorkerId, tid: TaskId, n: nat)
  requires
    runs(s, s2, w, tid, n),
  ensures
    ticks(s, s2, w, tid, n),
{
  let step = |a: RuntimeState, b: RuntimeState| one_tick_of(a, b, w, tid);
  let env = |a: RuntimeState, t: TaskId| environment_ok(a, w, t);
  let row = choose |row: Seq<RuntimeState>|
    #![trigger row.len()]
    row.len() == n + 1 && row.first() == s && row.last() == s2 && is_valid_trace(step, row)
    && env_holds_along(step, row, env, tid);
  assert forall |i: int| 0 <= i < row.len() - 1 implies one_tick_of(#[trigger] row[i], row[i + 1], w, tid) by {
    assert(step(row[i], row[i + 1]));
  }
  assert forall |i: int| 0 <= i < row.len() implies environment_ok(#[trigger] row[i], w, tid) by {
    assert(env(row[i], tid));
  }
  states_in_a_row_are_ticks(row, w, tid);
}

/// What it says: a + b ticks are a ticks and then b. `mid` is the state in between.
pub proof fn cut_ticks(s: RuntimeState, s2: RuntimeState, w: WorkerId, tid: TaskId, a: nat, b: nat) -> (mid: RuntimeState)
  requires
    ticks(s, s2, w, tid, a + b),
  ensures
    ticks(s, mid, w, tid, a),
    ticks(mid, s2, w, tid, b),
  decreases a,
{
  if a == 0 {
    s
  } else {
    let next = choose |next: RuntimeState| #[trigger] good_tick(s, next, w, tid)
      && ticks(next, s2, w, tid, (a + b - 1) as nat);
    assert((a + b - 1) as nat == (a - 1) as nat + b);
    cut_ticks(next, s2, w, tid, (a - 1) as nat, b)
  }
}

// === What stays ===

/// What it says: after a tick all assumptions still hold, and w still owns the task. Why: the statement assumes
/// most of it after each tick. The owner stays, since nothing is ever removed from the log of the queue.
proof fn a_tick_keeps_all(s: RuntimeState, s2: RuntimeState, w: WorkerId, tid: TaskId)
  requires
    state_ok(s, w, tid),
    good_tick(s, s2, w, tid),
  ensures
    state_ok(s2, w, tid),
    s2.limits == s.limits,
    s.workers[w].worker.is_prefix_of(s2.workers[w].worker),
{
  let (l, l2) = (s.workers[w], s2.workers[w]);
  assert(worker_logs_grow(l, l2));
  let new = crate::executor::spec::events::QueueEvent::Joined(
    crate::executor::spec::events::Joined { id: tid, how: crate::executor::spec::events::How::Spawned });
  let i = l.queue.index_of(new);
  assert(l2.queue[i] == l.queue[i]);
}

/// What it says: the same after n ticks, and the worker's log shows n ends of ticks since then. Why: tick by tick.
pub proof fn ticks_keep_all(s: RuntimeState, s2: RuntimeState, w: WorkerId, tid: TaskId, n: nat)
  requires
    state_ok(s, w, tid),
    ticks(s, s2, w, tid, n),
  ensures
    state_ok(s2, w, tid),
    s2.limits == s.limits,
    s.workers[w].worker.is_prefix_of(s2.workers[w].worker),
    count_tick_ends_after(s2.workers[w].worker, s.workers[w].worker.len() as int) >= n,
  decreases n,
{
  if n > 0 {
    let mid = choose |mid: RuntimeState| #[trigger] good_tick(s, mid, w, tid) && ticks(mid, s2, w, tid, (n - 1) as nat);
    a_tick_keeps_all(s, mid, w, tid);
    ticks_keep_all(mid, s2, w, tid, (n - 1) as nat);
    let (l, m, l2) = (s.workers[w].worker, mid.workers[w].worker, s2.workers[w].worker);
    single_progress_has_tick_end(l, m, s.limits.per_tick);
    count_tick_ends_prefix_equals(m, l2, l.len() as int, m.len() as int);
    count_tick_ends_additivity_range(l2, l.len() as int, m.len() as int, l2.len() as int);
  }
}

/// What it says: n ticks of the theorem are n ticks of the worker's queue, so the lemmas on the wait in the queue apply.
pub proof fn ticks_are_queue_ticks(s: RuntimeState, s2: RuntimeState, w: WorkerId, tid: TaskId, n: nat)
  requires
    state_ok(s, w, tid),
    ticks(s, s2, w, tid, n),
  ensures
    queue_ok(s.workers[w], s.limits),
    queue_ticks(s.workers[w], s2.workers[w], s.limits, n),
  decreases n,
{
  if n > 0 {
    let mid = choose |mid: RuntimeState| #[trigger] good_tick(s, mid, w, tid) && ticks(mid, s2, w, tid, (n - 1) as nat);
    a_tick_keeps_all(s, mid, w, tid);
    tick_is_a_queue_tick(s, mid, w, tid);
    ticks_are_queue_ticks(mid, s2, w, tid, (n - 1) as nat);
  }
}

}
