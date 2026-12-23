use crate::types::{IdPair, PollResult, TID, TaskView, WakeQueue};
use crate::spec::log::*;
use crate::spec::fifo_queue::*;
use crate::proof::invariants::*;
use crate::proof::helpers::*;
use super::Executor;
use super::inv::*;
use vstd::prelude::*;
use vstd::tokens::{UniqueValueToken, ValueToken};

verus! {

impl Executor {
  pub fn poll_task(&mut self, pair: IdPair, consumed: Ghost<nat>)
    requires
      old(self).inv_with(drop_n(old(self).queue(), consumed@)),
      old(self).is_live(pair),
    ensures
      final(self).log@.len() == old(self).log@.len() + 1,
      old(self).log@ =~= final(self).log@.subrange(0, old(self).log@.len() as int),
      is_poll_task_at(final(self).log@, old(self).log@.len() as int),
      get_poll_task_id(final(self).log@[old(self).log@.len() as int]) == pair.ghost_id@,
      get_poll_consumed(final(self).log@[old(self).log@.len() as int]) == consumed@,
      !is_tick_begin(final(self).log@[old(self).log@.len() as int]),
      !is_tick_end(final(self).log@[old(self).log@.len() as int]),
      !is_park(final(self).log@[old(self).log@.len() as int]),
      final(self).inv(),
      final(self).ids == old(self).ids,
      ({
        let pos = old(self).log@.len() as int;
        let result = get_poll_result(final(self).log@[pos]);
        result == PollResult::<()>::Invalid <==>
          tid_is_invalid(final(self).log@, pos, pair.ghost_id@)
      }),
  {
    let IdPair { exec_id: ticket, ghost_id } = pair;
    let ghost r = ticket@;
    let (result, panic) = self.task_slab.poll(ticket, Tracked(self.turn.borrow_mut()));
    self.wake_ctx.queue(WakeQueue::Local).look(&self.task_slab, Tracked(self.local.borrow_mut()));
    let ghost joined = old(self).names(self.local@.value().since(old(self).local@.value()));
    self.log_poll_task_action(ghost_id, consumed, Ghost(joined), &result);
    if let PollResult::Ready(()) = result {
      self.live_map = Ghost(self.live_map@.remove(r));
    }
    proof {
      assert(self.turn@@ =~= Set::<nat>::empty());
      inv_after_poll(*old(self), *self, pair, self.log@.last(), drop_n(old(self).queue(), consumed@));
    }
    if let Some(payload) = panic {
      self.continue_panic(payload);
    }
  }
}

} // end verus!
