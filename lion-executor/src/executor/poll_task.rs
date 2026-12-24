use crate::types::{IdPair, Arrival, PollResult, TID};
#[cfg(verus_keep_ghost)]
use crate::types::queues::{joined_of, spawned_in};
use crate::spec::log::*;
use crate::spec::fifo_queue::*;
use crate::proof::log_steps::*;
use super::Executor;
use super::inv::*;
use vstd::prelude::*;
use vstd::tokens::{UniqueValueToken, ValueToken};

verus! {

impl Executor {
  /// Polls a task that uses up the first entry of the queue.
  pub fn poll_task(&mut self, pair: IdPair)
    requires
      old(self).inv_with(drop_n(old(self).queue(), 1)),
      old(self).is_live(pair),
      old(self).turns_left > 0,
      poll_ok_at(old(self).log@, old(self).log@.len() as int, pair.ghost_id@, 1),
    ensures
      final(self).inv(),
      final(self).same_numbers(*old(self)),
      final(self).log@ == old(self).log@.push(final(self).log@.last()),
      is_poll_task(final(self).log@.last()),
  {
    let IdPair { exec_id: ticket, ghost_id } = pair;
    let ghost r = ticket@;
    let (result, panic, yielded) = self.task_slab.poll(ticket, Tracked(self.turn.borrow_mut()));
    self.turns_left -= 1;
    let ghost has_yielded = yielded is Some;
    if let Some(turn) = yielded {
      // TODO: slow: a yield takes a place in a queue that other threads share, and while the
      // worker is busy the task waits for a look there. A queue of its own for tasks that
      // yielded would avoid both.
      let Tracked(sent) = self.wake_ctx.send(Arrival::Yielded(turn), Tracked(Some(self.global.borrow())));
      proof { self.global.borrow_mut().see_own(sent); }
    }
    self.wake_ctx.local()
      .look(&self.task_slab, Tracked(self.local.borrow_mut()), Tracked(self.ids.borrow_mut()));
    let ghost before = old(self).local@.value();
    let ghost since = self.local@.value().since(before);
    self.log_poll_task_action(ghost_id, Ghost(1), Ghost(joined_of(since)), &result, Ghost(has_yielded));
    proof {
      let e = self.log@.last();
      let (pre, id) = (*old(self), ghost_id@);
      let local = self.local@.value();
      let (slab0, slab) = (pre.task_slab, self.task_slab);
      assert(self.turn@@ =~= Set::<nat>::empty());
      assert(slab0@.contains(r) && slab0.id(r) == id);
      assert(pre.live(before, id));
      slab0.lemma_ids();
      queue_splits(local, before);
      joined_spawns(since);
      assert forall |x: TID| #[trigger] spawns(e, x) <==> spawned_in(since, x) by { }
      assert(!spawned_in(before.queue(), id)) by {
        if spawned_in(before.queue(), id) {
          let q = before.queue();
          let i = choose |i: int| 0 <= i < q.len() && (#[trigger] q[i]).spawned && q[i].id == id;
          assert(slab0.names_one(q[i]));
        }
      }
      assert((pre.logged())(id));
      assert forall |x: TID| #[trigger] self.live(local, x) <==> (pre.live(before, x) || spawns(e, x)) && !finishes(e, x) by {
        if slab.has_id(x) {
          let q = choose |q: nat| #[trigger] slab@.contains(q) && slab.id(q) == x;
          assert(slab0@.contains(q) && slab0.id(q) == x);
        }
        if slab0.has_id(x) && !finishes(e, x) {
          let q = choose |q: nat| #[trigger] slab0@.contains(q) && slab0.id(q) == x;
          assert(slab@.contains(q) && slab.id(q) == x);
        }
      }
      log_ok_after_push(pre, before, pre.logged(), *self, local, self.logged(), e);
      after_push(pre.log@, e);
    }
    if let Some(payload) = panic {
      self.continue_panic(payload);
    }
  }
}

} // end verus!
