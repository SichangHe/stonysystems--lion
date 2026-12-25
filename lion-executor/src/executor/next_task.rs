use crate::types::{Ended, PollResult, Seen, TaskView, Turn, TID};
#[cfg(verus_keep_ghost)]
use crate::types::queue_state::joined_of;
use crate::spec::log::*;
use crate::spec::fifo_queue::*;
use crate::proof::log_steps::*;
use super::Executor;
use super::inv::*;
use vstd::prelude::*;
use vstd::tokens::ValueToken;

verus! {

/// The first task leaves the queue.
proof fn inv_after_pop(pre: Executor, post: Executor, turn: Turn)
  requires
    pre.inv(),
    ({
      let queue = pre.seen@.value().queue;
      &&& queue.len() > 0 && queue[0].id == turn.id()
      &&& post.seen@.value() == (Seen {
        log: pre.seen@.value().log, queue: queue.drop_first(), polling: Some(turn.header()),
      })
    }),
    post == (Executor { seen: post.seen, ..pre }),
    post.seen@.instance_id() == pre.seen@.instance_id(),
    turn.wf(),
  ensures
    post.is_open(turn),
{
  let (q0, q) = (pre.seen@.value().queue, post.seen@.value().queue);
  let queue = pre.queue();
  assert(ids(joined_of(q0)).len() == q0.len());
  assert(queue[0] == turn.id());
  assert forall |i: int| 0 <= i < q.len() implies #[trigger] q[i] == q0[i + 1] by { }
  assert(ids(joined_of(q)) =~= drop_n(queue, 1));
  assert forall |id| #[trigger] post.live(id) <==> spawned(post.log@, id) && !finished(post.log@, id) by {
    assert(pre.live(id) <==> spawned(pre.log@, id) && !finished(pre.log@, id));
  }
  assert forall |id| #[trigger] spawned(post.log@, id) <==> post.ids@@.contains(id) by {
    assert(spawned(pre.log@, id) <==> pre.ids@@.contains(id));
  }
  assert forall |i: int| 0 <= i < q.len() implies (#[trigger] q[i]).id != turn.id() by {
    assert(q0[0].id != q0[i + 1].id);
  }
  assert forall |i: int, j: int| 0 <= i < j < q.len() implies (#[trigger] q[i]).id != (#[trigger] q[j]).id by {
    assert(q0[i + 1].id != q0[j + 1].id);
  }
}

/// The log entry of a poll.
pub open spec fn poll_event(id: TID, result: PollResult<()>) -> ExecutorEvent {
  ExecutorEvent::Outbound(OutboundCall::PollTask { task_id: id, task: Some(TaskView { id }), result, consumed: 1 })
}

/// The log once `ended` is in it.
pub open spec fn with_ended(l: Log, ended: Option<Ended>) -> Log {
  match ended {
    Some(ended) => l.push(poll_event(ended.turn.id(), ended.result)),
    None => l,
  }
}

/// The poll of `turn` is ended and logged.
proof fn inv_after_poll(pre: Executor, post: Executor, turn: Turn, result: PollResult<()>)
  requires
    pre.is_open(turn),
    post == (Executor { seen: post.seen, ids: post.ids, log: post.log, ..pre }),
    post.seen@.instance_id() == pre.seen@.instance_id(),
    post.seen@.value() == (Seen { polling: None, ..pre.seen@.value() }),
    post.ids@.id() == pre.ids@.id() && post.ids@@ == pre.ids@@,
    result == PollResult::<()>::Ready(()) && post.ids@.live() == pre.ids@.live().remove(turn.id())
      || result == PollResult::<()>::Pending && post.ids@.live() == pre.ids@.live(),
    post.log@ == pre.log@.push(poll_event(turn.id(), result)),
  ensures
    post.inv(),
{
  let e = poll_event(turn.id(), result);
  assert forall |x: TID| #[trigger] post.live(x) <==> pre.live(x) && !finishes(e, x) by { }
  after_push(pre.log@, e);
  steps_ok_after_push(pre.log@, e);
}

impl Executor {
  /// Ends the poll of the last turn, if there was one, and takes the task for the next, both in one hold of the lock. That
  /// is the first task in the queue, if there is one, and only if the tick still `wants_next`. If the last poll panicked,
  /// continues the panic instead.
  pub fn next_task(&mut self, ended: Option<Ended>, wants_next: bool) -> (ret: Option<Turn>)
    requires
      match ended {
        Some(ended) => ended.wf() && old(self).is_open(ended.turn),
        None => old(self).inv(),
      },
    ensures
      final(self).event_interval == old(self).event_interval,
      final(self).wake_ctx.ids() == old(self).wake_ctx.ids(),
      ended is None && wants_next && old(self).queue().len() > 0 ==> ret is Some,
      ({
        let l = with_ended(old(self).log@, ended);
        match ret {
          Some(turn) => wants_next && final(self).is_open(turn) && turn.pollable()
            && grows_by(l, final(self).log@, is_prep()),
          None => final(self).inv() && if wants_next {
            &&& final(self).log@.len() > l.len()
            &&& grows_by(l, final(self).log@.drop_last(), is_prep())
            &&& is_found_empty(final(self).log@.last())
          } else {
            final(self).log@ == l
          },
        }
      }),
  {
    let mut locked = self.wake_ctx.queue().lock();
    let mut finished_turn = None;
    let mut panic = None;
    if let Some(Ended { turn, result, panic: payload, polled, finished }) = ended {
      let is_finished = match result { PollResult::Ready(()) => true, _ => false };
      let ghost turn0 = turn;
      // First a task that was woken during the poll joins the queue, whose own log says so. Then the executor's log gets
      // the poll. Only the look below copies that the task joined, so the log names it after the poll: Verus refuses
      // another order. What no proof shows is that the poll is logged during this hold, not later.
      finished_turn = locked.end_poll(
        turn, is_finished, polled, finished, Tracked(self.seen.borrow_mut()), Tracked(self.ids.borrow_mut()));
      self.log = Ghost(self.log@.push(poll_event(turn0.id(), result)));
      panic = payload;
      proof { inv_after_poll(*old(self), *self, turn0, result); }
    }
    let ghost pre = *self;
    let ghost mut mid = *self;
    let mut next = None;
    // After a panic no poll may be open, as whoever catches it may use the runtime.
    if wants_next && panic.is_none() {
      locked.look(Tracked(self.seen.borrow_mut()), Tracked(self.ids.borrow_mut()));
      self.log = Ghost(with_news(self.log@, self.seen@.value().news(pre.seen@.value())));
      proof {
        inv_after_look(pre, *self);
        mid = *self;
      }
      next = locked.pop_front(Tracked(self.seen.borrow_mut()));
    }
    locked.unlock();
    if let Some(turn) = finished_turn {
      turn.retire();
    }
    if let Some(payload) = panic {
      self.continue_panic(payload);
    }
    if !wants_next {
      return None;
    }
    proof { assert(ids(joined_of(mid.seen@.value().queue)).len() == mid.seen@.value().queue.len()); }
    let Some(turn) = next else {
      let ghost pre = *self;
      self.found_empty_action();
      proof {
        inv_after_quiet_event(pre, *self, self.log@.last());
        assert(self.log@.drop_last() =~= mid.log@);
      }
      return None;
    };
    proof { inv_after_pop(mid, *self, turn); }
    Some(turn)
  }
}

} // end verus!
