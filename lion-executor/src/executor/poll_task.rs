use crate::types::{IdPair, PollResult, Polled, TID};
#[cfg(verus_keep_ghost)]
use crate::types::queue_state::spawned_in;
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
  pub fn poll_task(&mut self, pair: IdPair) -> (polled: Tracked<Polled>)
    requires
      old(self).inv_with(drop_n(old(self).queue(), 1)),
      old(self).is_live(pair),
      poll_ok_at(old(self).log@, old(self).log@.len() as int, pair.ghost_id@, 1),
    ensures
      final(self).inv(),
      final(self).event_interval == old(self).event_interval,
      final(self).wake_ctx.ids() == old(self).wake_ctx.ids(),
      final(self).log@ == old(self).log@.push(final(self).log@.last()),
      is_poll_task(final(self).log@.last()),
      polled@.ticket_issuer() == old(self).live_tasks.ticket_issuer(pair.exec_id@),
      polled@.turn() == old(self).live_tasks.n_turns(pair.exec_id@) + 1,
  {
    let IdPair { exec_id: ticket, ghost_id } = pair;
    let ghost r = ticket@;
    let (result, panic, polled) = self.live_tasks.poll(
      &self.wake_ctx, ticket, Tracked(self.turn.borrow_mut()), Tracked(self.seen.borrow_mut()));
    self.log_poll_task_action(ghost_id, Ghost(1), &result);
    proof {
      let e = self.log@.last();
      let (pre, id) = (*old(self), ghost_id@);
      let q = pre.seen@.value().queue;
      let (live0, live) = (pre.live_tasks, self.live_tasks);
      assert(self.turn@@ =~= Set::<nat>::empty());
      assert(live0@.contains(r) && live0.id(r) == id);
      assert(pre.live(id));
      live0.lemma_ids();
      assert forall |i: int| 0 <= i < q.len() implies live.names_one(#[trigger] q[i]) by {
        assert(live0.names_one(q[i]));
        assert(q[i].addr != r);
        if q[i].spawned && live.has_id(q[i].id) {
          let a = choose |a: nat| #[trigger] live@.contains(a) && live.id(a) == q[i].id;
          assert(live0@.contains(a) && live0.id(a) == q[i].id);
        }
      }
      assert(!spawned_in(q, id)) by {
        if spawned_in(q, id) {
          let i = choose |i: int| 0 <= i < q.len() && (#[trigger] q[i]).spawned && q[i].id == id;
          assert(live0.names_one(q[i]));
        }
      }
      assert forall |x: TID| #[trigger] self.live(x) <==> pre.live(x) && !finishes(e, x) by {
        if live.has_id(x) {
          let a = choose |a: nat| #[trigger] live@.contains(a) && live.id(a) == x;
          assert(live0@.contains(a) && live0.id(a) == x);
        }
        if live0.has_id(x) && !finishes(e, x) {
          let a = choose |a: nat| #[trigger] live0@.contains(a) && live0.id(a) == x;
          assert(live@.contains(a) && live.id(a) == x);
        }
      }
      after_push(pre.log@, e);
      steps_ok_after_push(pre.log@, e);
    }
    if let Some(payload) = panic {
      self.continue_panic(payload);
    }
    polled
  }
}

} // end verus!
