use crate::types::{PanicPayload, PollResult, TaskView, Turn, TID};
use crate::spec::log::*;
use crate::spec::fifo_queue::*;
use crate::proof::log_steps::*;
use super::Executor;
use super::inv::*;
use vstd::prelude::*;
use vstd::tokens::ValueToken;

verus! {

impl Executor {
  /// Polls a task that uses up the first entry of the queue.
  pub fn poll_task(&mut self, turn: Turn)
    requires
      old(self).inv_with(drop_n(old(self).queue(), 1)),
      old(self).polls(turn),
      poll_ok_at(old(self).log@, old(self).log@.len() as int, turn.id(), 1),
    ensures
      final(self).inv(),
      final(self).event_interval == old(self).event_interval,
      final(self).wake_ctx.ids() == old(self).wake_ctx.ids(),
      final(self).log@ == old(self).log@.push(final(self).log@.last()),
      is_poll_task(final(self).log@.last()),
  {
    let ghost id = turn.id();
    let mut turn = turn;
    let (result, panic, polled) = turn.poll();
    let is_finished = match result { PollResult::Ready(()) => true, _ => false };
    // The order matters, though no proof checks it: the task that was woken during the poll joins the queue, whose own log
    // says so. Then the executor's log gets the poll, in the same hold of the lock. Only the next look copies that
    // the task joined, so the log names it after the poll.
    let mut locked = self.wake_ctx.queue().lock();
    let finished = locked.end_poll(
      turn, is_finished, polled, Tracked(self.seen.borrow_mut()), Tracked(self.ids.borrow_mut()));
    self.log = Ghost(self.log@.push(ExecutorEvent::Outbound(OutboundCall::PollTask {
      task_id: id,
      task: Some(TaskView { id }),
      result,
      consumed: 1,
    })));
    locked.unlock();
    let drop_panic = match finished {
      Some(turn) => turn.retire(),
      None => None,
    };
    proof {
      let e = self.log@.last();
      let pre = *old(self);
      assert forall |x: TID| #[trigger] self.live(x) <==> pre.live(x) && !finishes(e, x) by { }
      after_push(pre.log@, e);
      steps_ok_after_push(pre.log@, e);
    }
    if let Some(payload) = PanicPayload::first(panic, drop_panic) {
      self.continue_panic(payload);
    }
  }
}

} // end verus!
