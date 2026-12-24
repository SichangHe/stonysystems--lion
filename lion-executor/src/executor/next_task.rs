use crate::types::{Ended, PollResult, Seen, TaskView, Turn, TID};
#[cfg(verus_keep_ghost)]
use crate::types::queues::lemma_first_removed;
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
      &&& queue.len() > 0 && queue[0] == turn.id()
      &&& post.seen@.value() == (Seen {
        queue: queue.drop_first(), polling: Some(turn.header()), ..pre.seen@.value()
      })
    }),
    post == (Executor { seen: post.seen, ..pre }),
    post.seen@.instance_id() == pre.seen@.instance_id(),
    turn.wf(),
  ensures
    post.is_open(turn),
{
  let q = pre.queue();
  assert(q.drop_first() =~= drop_n(q, 1));
  lemma_first_removed(q);
}

/// The log entry of a poll. `l`: the log before it.
pub open spec fn poll_event(l: Log, id: TID, result: PollResult<()>) -> ExecutorEvent {
  ExecutorEvent::Outbound(OutboundCall::PollTask { task_id: id, task: Some(TaskView { id }), result, consumed: next_uses(l) })
}

/// The log once `ended` is in it.
pub open spec fn with_ended(l: Log, ended: Option<Ended>) -> Log {
  match ended {
    Some(ended) => l.push(poll_event(l, ended.turn.id(), ended.result)),
    None => l,
  }
}

/// The poll of `turn` is ended and logged.
proof fn inv_after_poll(pre: Executor, post: Executor, turn: Turn, result: PollResult<()>)
  requires
    pre.is_open(turn),
    post == (Executor { seen: post.seen, ids: post.ids, log: post.log, ..pre }),
    post.seen@.instance_id() == pre.seen@.instance_id(),
    ({
      let live = pre.seen@.value().live;
      let live2 = if result == PollResult::<()>::Ready(()) { live.remove(turn.id()) } else { live };
      post.seen@.value() == (Seen { polling: None, live: live2, ..pre.seen@.value() })
    }),
    post.ids@.id() == pre.ids@.id() && post.ids@@ == pre.ids@@,
    ({
      let done = pre.ids@.finished();
      post.ids@.finished() == if result == PollResult::<()>::Ready(()) { done.insert(turn.id()) } else { done }
    }),
    result == PollResult::<()>::Ready(()) || result == PollResult::<()>::Pending,
    post.log@ == pre.log@.push(poll_event(pre.log@, turn.id(), result)),
  ensures
    post.inv(),
{
  let e = poll_event(pre.log@, turn.id(), result);
  after_push(pre.log@, e);
  live_was_spawned(pre.log@, turn.id());
  assert(thief_ok(pre.log@, e)) by { reveal(thief_ok); }
  assert(!pre.ids@.finished().contains(turn.id()));
  steps_ok_after_push(pre.log@, e);
}

impl Executor {
  /// Ends the poll of the last turn, if there was one, and takes the task for the next, both in one hold of the lock. That
  /// is the first task in the queue, if there is one, and only if the tick still `wants_next`. If the last poll panicked,
  /// continues the panic instead.
  #[verifier::spinoff_prover]
  pub fn next_task(&mut self, ended: Option<Ended>, wants_next: bool) -> (ret: Option<Turn>)
    requires
      match ended {
        Some(ended) => ended.wf() && old(self).is_open(ended.turn),
        None => old(self).inv(),
      },
    ensures
      final(self).event_interval == old(self).event_interval,
      final(self).wake_ctx.ids() == old(self).wake_ctx.ids(),
      ended is None && wants_next && old(self).queue().len() > 0 ==> ret is Some
        || stolen_between(final(self).log@, old(self).log@.len() as int, final(self).log@.len() as int),
      ({
        let l = with_ended(old(self).log@, ended);
        match ret {
          Some(turn) => wants_next && final(self).is_open(turn) && turn.pollable()
            && grows_by(l, final(self).log@, is_prep()),
          None => final(self).inv() && if wants_next {
            &&& final(self).log@.len() > l.len()
            &&& grows_by(l, final(self).log@.drop_last(), is_prep())
            &&& final(self).found_empty()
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
      // First the executor's log gets the poll. Then a task that was woken during the poll joins the queue: only from then on
      // may another worker steal it. The look below copies that it joined, so the log names it after the poll: Verus refuses
      // another order. What no proof shows is that the poll, and `FoundEmpty`, are logged during this hold, not later.
      self.log = Ghost(self.log@.push(poll_event(self.log@, turn0.id(), result)));
      finished_turn = locked.end_poll(
        turn, is_finished, polled, finished, Tracked(self.seen.borrow_mut()), Tracked(self.ids.borrow_mut()));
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
      if next.is_none() {
        proof { mid = *self; }
        // Before the lock is free: what joins later is not what the worker looked for in vain.
        self.log = Ghost(self.log@.push(ExecutorEvent::Queue(QueueEvent::FoundEmpty)));
        proof {
          inv_after_quiet_event(mid, *self, self.log@.last());
          assert(self.log@.drop_last() =~= mid.log@);
          if stolen_between(mid.log@, old(self).log@.len() as int, mid.log@.len() as int) {
            let k = choose |k: int| old(self).log@.len() <= k < mid.log@.len() && #[trigger] is_stolen_at(mid.log@, k);
            assert(is_stolen_at(self.log@, k));
          }
        }
      }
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
    let Some(turn) = next else { return None };
    proof { inv_after_pop(mid, *self, turn); }
    Some(turn)
  }
}

} // end verus!
