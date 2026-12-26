use vstd::prelude::*;
use crate::composed::spec::runtime::copied;
use crate::composed::spec::types::TaskId;
use crate::executor::invariants::fifo_task_selection::*;
use crate::executor::spec::events::*;
use crate::executor::spec::log::*;
use crate::stealing::spec::{state::*, steps::*};
use lion_executor_spec::fifo_queue::queue_after;

// PART 1 OF THE PROOF: what one step does to a queue, and to the place of our task.
//
// While our task waits, no step adds to the tasks ahead of it, once its worker can steal nothing more.

verus! {

// === What one step does to a queue ===

/// What it says: it does not matter whether the first new event counts as new or as seen. Why: the events come one after the other.
proof fn after_all_from_the_front(q: Seq<TaskId>, events: Seq<QueueEvent>)
  requires
    events.len() > 0,
  ensures
    after_all(q, events) == after_all(queue_after(q, events[0]), events.skip(1)),
  decreases events.len(),
{
  if events.len() == 1 {
    assert(events.drop_last() =~= Seq::empty());
    assert(events.skip(1) =~= Seq::empty());
    reveal_with_fuel(after_all, 2);
  } else {
    after_all_from_the_front(q, events.drop_last());
    assert(events.skip(1).drop_last() =~= events.drop_last().skip(1));
    assert(events.skip(1).last() == events.last());
  }
}

/// What it says: the queue that the worker's log shows, after one more event. Why: by definition, and what came before does not change.
pub proof fn one_more_event(l: Log, e: ExecutorEvent)
  ensures
    ({
      let (q, q2) = (fifo_queue_at(l, l.len() as int), fifo_queue_at(l.push(e), l.push(e).len() as int));
      if is_poll_task(e) {
        q2 == drop_n(q, get_poll_consumed(e))
      } else if let ExecutorEvent::Queue(n) = e {
        q2 == queue_after(q, n)
      } else {
        q2 == q
      }
    }),
    copied(l.push(e)) == if is_news(e) { copied(l).push(e->Queue_0) } else { copied(l) },
{
  assert(l =~= l.push(e).subrange(0, l.len() as int));
  fifo_queue_prefix_preserved(l, l.push(e), l.len() as int);
  assert(l.push(e).drop_last() =~= l);
}

/// The queue of worker v after the step.
pub open spec fn queue_after_step(s: RuntimeState, step: Step, v: WorkerId) -> Seq<TaskId> {
  let q = waiting(s.workers[v]);
  match step {
    Step::Joins { w, task } => if w == v { q.push(task.id) } else { q },
    Step::Steals { victim, n, .. } => if victim == v { q.skip(n as int) } else { q },
    Step::PutsDown { thief, .. } => if thief == v { s.workers[v].carries.skip(1) + q } else { q },
    Step::Takes { w, n } => if w == v { q.skip(n as int) } else { q },
    _ => q,
  }
}

/// What it says: a step changes a queue only as its name says. A look or a log entry alone changes none.
pub proof fn what_a_step_does(s: RuntimeState, s2: RuntimeState, step: Step, v: WorkerId, per_tick: nat)
  requires
    does(s, s2, step),
    s.has_worker(v),
    worker_ok(s.workers[v], per_tick),
  ensures
    waiting(s2.workers[v]) == queue_after_step(s, step, v),
{
  let (a, b) = (s.workers[v], s2.workers[v]);
  let q = drop_n(fifo_queue_at(a.log, a.log.len() as int), a.taken);
  let seen = copied(a.log).len() as int;
  let news = a.queue.skip(seen);
  match step {
    Step::Joins { w, task } => {
      if w == v {
        assert(b.queue.skip(seen) =~= news.push(QueueEvent::Joined(task)));
        assert(news.push(QueueEvent::Joined(task)).drop_last() =~= news);
      }
    },
    Step::Steals { thief, victim, n } => {
      if victim == v {
        let e = QueueEvent::StolenBy { ids: waiting(a).take(n as int), thief };
        assert(b.queue.skip(seen) =~= news.push(e));
        assert(news.push(e).drop_last() =~= news);
        assert(drop_n(waiting(a), n) =~= waiting(a).skip(n as int));
      }
    },
    Step::PutsDown { thief, victim } => {
      if thief == v {
        let e = QueueEvent::StolenFrom { first: a.carries[0], rest: a.carries.skip(1), victim };
        one_more_event(a.log, ExecutorEvent::Queue(e));
        nothing_is_new(a);
        nothing_is_new(b);
        assert(drop_n(fifo_queue_at(b.log, b.log.len() as int), 0) =~= fifo_queue_at(b.log, b.log.len() as int));
      }
    },
    Step::Takes { w, n } => {
      if w == v {
        nothing_is_new(a);
        nothing_is_new(b);
        assert(drop_n(waiting(a), n) =~= waiting(a).skip(n as int));
      }
    },
    Step::Copies { w } => {
      if w == v {
        let e = a.queue[seen];
        one_more_event(a.log, ExecutorEvent::Queue(e));
        after_all_from_the_front(q, news);
        assert(b.queue.skip(seen + 1) =~= news.skip(1));
        assert(q =~= fifo_queue_at(a.log, a.log.len() as int));
        assert(drop_n(queue_after(q, e), 0) =~= queue_after(q, e));
      }
    },
    Step::Logs { w, e } => {
      if w == v {
        one_more_event(a.log, e);
        let q2 = fifo_queue_at(b.log, b.log.len() as int);
        assert(drop_n(q2, 0) =~= q2);
        assert(q =~= q2);
      }
    },
    Step::Other => {},
  }
}

/// What it says: if the worker has seen all, the queue is what its log shows, without what it has taken.
pub proof fn nothing_is_new(w: Worker)
  requires
    has_seen_all(w),
  ensures
    waiting(w) == drop_n(fifo_queue_at(w.log, w.log.len() as int), w.taken),
    w.taken == 0 ==> waiting(w) == fifo_queue_at(w.log, w.log.len() as int),
{
  assert(w.queue.skip(copied(w.log).len() as int) =~= Seq::empty());
  let q = fifo_queue_at(w.log, w.log.len() as int);
  assert(drop_n(q, 0) =~= q);
}

// === The owner of our task ===

/// What it says: a step changes the owner only if a thief takes tid. Why: by definition, event by event.
pub proof fn who_owns_it(s: RuntimeState, s2: RuntimeState, step: Step, tid: TaskId, v: WorkerId)
  requires
    does(s, s2, step),
    s.has_worker(v),
  ensures
    owns(s2.workers[v], tid) == match step {
      Step::Joins { w, task } => owns(s.workers[v], tid) || w == v && task.id == tid && task.how is Spawned,
      Step::Steals { thief, victim, n } => {
        let taken = waiting(s.workers[victim]).take(n as int).contains(tid);
        if taken && v == thief { true } else if taken && v == victim { false } else { owns(s.workers[v], tid) }
      },
      _ => owns(s.workers[v], tid),
    },
{
  let (a, b) = (s.workers[v], s2.workers[v]);
  if b.queue != a.queue { assert(b.queue.drop_last() =~= a.queue); }
  match step {
    Step::PutsDown { thief, .. } => {
      if thief == v {
        let c = a.carries;
        if c.contains(tid) {
          let k = c.index_of(tid);
          if k > 0 { assert(c.skip(1)[k - 1] == tid); }
        }
        if c.skip(1).contains(tid) { assert(c[c.skip(1).index_of(tid) + 1] == tid); }
        assert(c[0] == tid ==> c.contains(tid));
      }
    },
    _ => {},
  }
}

/// What it says: tid still has one owner after a step. Why: only a new task gets one, and only a steal gives it to another.
pub proof fn still_one_owner(s: RuntimeState, s2: RuntimeState, step: Step, tid: TaskId)
  requires
    does(s, s2, step),
    s2.workers.len() == s.workers.len(),
    has_one_owner(s, tid),
  ensures
    has_one_owner(s2, tid),
{
  let w = choose |w: WorkerId| #[trigger] s.has_worker(w) && owns(s.workers[w], tid);
  assert forall |v: WorkerId| #[trigger] s2.has_worker(v) implies s.has_worker(v)
    && (owns(s2.workers[v], tid) ==> v == w || step is Steals && step->Steals_thief == v) by {
    assert(s.has_worker(v));
    who_owns_it(s, s2, step, tid, v);
  }
  who_owns_it(s, s2, step, tid, w);
  assert(s2.has_worker(w));
  if let Step::Steals { thief, victim, n } = step {
    assert(s2.has_worker(thief));
    who_owns_it(s, s2, step, tid, thief);
    if waiting(s.workers[victim]).take(n as int).contains(tid) {
      assert(may_be_stolen(s.workers[victim], tid));
      assert(s.has_worker(victim) && victim == w);
    }
  }
}

// === The place of our task ===

/// tid waits in its owner w's queue with n others ahead of it, and w puts no stolen tasks before it.
pub open spec fn waits_at(s: RuntimeState, tid: TaskId, w: WorkerId, n: int) -> bool {
  &&& owns(s.workers[w], tid)
  &&& s.has_worker(w) && 0 <= n < waiting(s.workers[w]).len() && waiting(s.workers[w])[n] == tid
  &&& s.workers[w].carries.len() == 0 && !may_steal(s.workers[w].log)
}

/// w has stolen tid and carries it, with n others ahead of it.
pub open spec fn is_carried(s: RuntimeState, tid: TaskId, w: WorkerId, n: int) -> bool {
  s.has_worker(w) && 0 <= n < s.workers[w].carries.len() && s.workers[w].carries[n] == tid
}

pub open spec fn is_polled_by(s: RuntimeState, tid: TaskId, w: WorkerId) -> bool {
  s.has_worker(w) && owns(s.workers[w], tid) && has_in_hand(s.workers[w], tid)
}

/// What it says: tid waits at w. After one step it still waits there and not one more is ahead of it, or a thief took it, with no more ahead of
/// it, or w polls it. If w took something out of its queue for a poll, one fewer is ahead of it.
/// Why: others join behind it or steal from the front. And w steals nothing, as it would have to find its queue empty first.
pub proof fn a_step_while_it_waits(s: RuntimeState, s2: RuntimeState, step: Step, tid: TaskId, w: WorkerId, n: int, per_tick: nat)
  -> (r: (WorkerId, int))
  requires
    does(s, s2, step),
    s2.workers.len() == s.workers.len(),
    worker_ok(s.workers[w], per_tick),
    waits_at(s, tid, w, n),
  ensures
    r.1 <= n,
    ({
      ||| r.0 == w && waits_at(s2, tid, w, r.1) && (s2.workers[w].taken > s.workers[w].taken ==> r.1 < n)
      ||| is_carried(s2, tid, r.0, r.1)
      ||| is_polled_by(s2, tid, w)
    }),
{
  what_a_step_does(s, s2, step, w, per_tick);
  who_owns_it(s, s2, step, tid, w);
  let (a, b) = (s.workers[w], s2.workers[w]);
  let q = waiting(a);
  assert(b.log == a.log || b.log.drop_last() =~= a.log && !is_found_empty(b.log.last())) by {
    if step is Logs && step->Logs_w == w { assert(waiting(a).len() > 0); }
  }
  if may_steal(b.log) {
    let p = choose |p: int| #[trigger] is_found_empty_at(b.log, p)
      && forall |k: int| p < k < b.log.len() ==> !is_tick_begin(#[trigger] b.log[k]) && !is_theft(b.log[k]);
    assert(is_found_empty_at(a.log, p));
    assert forall |k: int| p < k < a.log.len() implies !is_tick_begin(#[trigger] a.log[k]) && !is_theft(a.log[k]) by {
      assert(b.log[k] == a.log[k]);
    }
    assert(may_steal(a.log));
  }
  match step {
    Step::Steals { thief, victim, n: k } => {
      if victim == w {
        let ids = q.take(k as int);
        if n < k {
          assert(s.has_worker(thief) && s2.workers[thief].carries[n] == tid);
          (thief, n)
        } else if ids.contains(tid) {
          (thief, ids.index_of(tid))
        } else {
          assert(waiting(b)[n - k] == tid);
          (w, n - k)
        }
      } else {
        (w, n)
      }
    },
    Step::Takes { w: v, n: k } => {
      if v == w {
        if n < k {
          nothing_is_new(a);
          assert(fifo_queue_at(b.log, b.log.len() as int)[n] == tid);
          (w, n)
        } else {
          assert(waiting(b)[n - k] == tid);
          (w, n - k)
        }
      } else {
        (w, n)
      }
    },
    _ => (w, n),
  }
}

/// What it says: the same without a word on how many are ahead of tid: it stays in the queue, or a thief took it, or w polls it.
pub proof fn a_step_in_the_queue(s: RuntimeState, s2: RuntimeState, step: Step, tid: TaskId, w: WorkerId, n: int, per_tick: nat)
  -> (r: (WorkerId, int))
  requires
    does(s, s2, step),
    s2.workers.len() == s.workers.len(),
    s.has_worker(w),
    worker_ok(s.workers[w], per_tick),
    0 <= n < waiting(s.workers[w]).len(),
    waiting(s.workers[w])[n] == tid,
    owns(s.workers[w], tid),
  ensures
    owns(s2.workers[w], tid) && waiting(s2.workers[w]).contains(tid) || is_carried(s2, tid, r.0, r.1) || is_polled_by(s2, tid, w),
{
  what_a_step_does(s, s2, step, w, per_tick);
  who_owns_it(s, s2, step, tid, w);
  let (a, b) = (s.workers[w], s2.workers[w]);
  let q2 = waiting(b);
  match step {
    Step::Steals { thief, victim, n: k } => {
      let ids = waiting(a).take(k as int);
      if victim == w {
        if n < k { assert(ids[n] == tid); } else { assert(q2[n - k] == tid); }
      } else {
        assert(q2[n] == tid);
      }
      (thief, ids.index_of(tid))
    },
    Step::Takes { w: v, n: k } => {
      if v == w {
        if n < k {
          nothing_is_new(a);
          assert(fifo_queue_at(b.log, b.log.len() as int)[n] == tid);
        } else {
          assert(q2[n - k] == tid);
        }
      } else {
        assert(q2[n] == tid);
      }
      (w, n)
    },
    Step::PutsDown { thief, .. } => {
      if thief == w {
        assert(q2[a.carries.len() - 1 + n] == tid);
      } else {
        assert(q2[n] == tid);
      }
      (w, n)
    },
    _ => {
      assert(q2[n] == tid);
      (w, n)
    },
  }
}

/// What it says: w carries tid. After one step it still does, or it polls tid, or tid waits at w with one fewer ahead of it. Why: the
/// thief polls the first at once, so that one is not ahead of tid any more. The others go before all in its queue.
pub proof fn a_step_while_carried(s: RuntimeState, s2: RuntimeState, step: Step, tid: TaskId, w: WorkerId, n: int, per_tick: nat)
  requires
    does(s, s2, step),
    s2.workers.len() == s.workers.len(),
    worker_ok(s.workers[w], per_tick),
    is_carried(s, tid, w, n),
  ensures
    ({
      ||| is_carried(s2, tid, w, n)
      ||| n == 0 && is_polled_by(s2, tid, w)
      ||| n >= 1 && waits_at(s2, tid, w, n - 1)
    }),
{
  what_a_step_does(s, s2, step, w, per_tick);
  who_owns_it(s, s2, step, tid, w);
  let (a, b) = (s.workers[w], s2.workers[w]);
  if step is PutsDown && step->PutsDown_thief == w {
    assert(is_theft(b.log.last()));
    assert(!may_steal(b.log)) by {
      if may_steal(b.log) {
        let p = choose |p: int| #[trigger] is_found_empty_at(b.log, p)
          && forall |k: int| p < k < b.log.len() ==> !is_tick_begin(#[trigger] b.log[k]) && !is_theft(b.log[k]);
        assert(p < b.log.len() - 1);
        assert(!is_theft(b.log[b.log.len() - 1]));
      }
    }
    if n >= 1 { assert(waiting(b)[n - 1] == a.carries.skip(1)[n - 1]); }
  }
}

}
