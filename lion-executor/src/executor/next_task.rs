use crate::types::{IdPair, Joins, TaskView, TID, WakeQueue};
use crate::spec::log::*;
use crate::spec::fifo_queue::*;
use crate::proof::invariants::*;
use crate::proof::helpers::*;
use crate::proof::fifo_helpers::*;
use super::Executor;
use super::inv::*;
use vstd::prelude::*;
use vstd::tokens::{UniqueValueToken, ValueToken};

verus! {

impl Executor {
  /// Pops the next task. Every entry is live, so its poll uses up exactly one entry of `queue()`.
  /// First logs the tasks that joined since the last event, if there are any.
  fn pop_current(&mut self) -> (ret: Option<(IdPair, Ghost<nat>)>)
    requires
      old(self).inv(),
    ensures
      final(self).same_tasks(*old(self)),
      old(self).log@.len() <= final(self).log@.len(),
      old(self).log@ =~= final(self).log@.subrange(0, old(self).log@.len() as int),
      forall |k: int| old(self).log@.len() <= k < final(self).log@.len() ==> is_wakes(#[trigger] final(self).log@[k]),
      old(self).queue().len() > 0 ==> ret is Some,
      match ret {
        Some((p, c)) => final(self).is_live(p)
          && final(self).inv_with(drop_n(final(self).queue(), c@))
          && poll_ok_at(final(self).log@, final(self).log@.len() as int, p.ghost_id@, c@),
        None => final(self).inv() && !has_live_entry(final(self).log@, final(self).log@.len() as int),
      },
  {
    let local = self.wake_ctx.queue(WakeQueue::Local);
    let popped = local.pop_front(&self.task_slab, Tracked(self.local.borrow_mut()), Tracked(self.turn.borrow_mut()));
    // The queue just before the pop.
    let ghost now = match popped {
      Some(_) => Joins { history: self.local@.value().history, taken: old(self).local@.value().taken },
      None => self.local@.value(),
    };
    let ghost joined = old(self).names(now.since(old(self).local@.value()));
    self.log = Ghost(with_wakes(self.log@, joined));
    proof {
      inv_after_wakes(*old(self), Executor { turn: old(self).turn, ..*self }, now);
      assert(self.queue().len() == now.queue().len());
    }
    let ticket = popped?;
    let ghost id = self.live_map@[ticket@];
    proof {
      let queue = self.queue();
      live_unfinished(*old(self), old(self).queue(), ticket@);
      assert(queue[0] == id);
      assert forall |k: int| 0 <= k < queue.len() - 1 implies
        #[trigger] self.local@.value().queue()[k] == now.queue()[k + 1] by { }
    }
    Some((IdPair { exec_id: ticket, ghost_id: Ghost(id) }, Ghost(1)))
  }

  pub fn next_task(&mut self) -> (result: Option<(IdPair, Ghost<nat>)>)
    requires
      old(self).inv(),
    ensures
      inv_valid_task_polling(final(self).log@),
      old(self).log@.len() <= final(self).log@.len(),
      old(self).log@ =~= final(self).log@.subrange(0, old(self).log@.len() as int),
      forall |k: int| old(self).log@.len() as int <= k < final(self).log@.len() as int ==>
        !is_tick_begin(final(self).log@[k]) && !is_tick_end(final(self).log@[k]) &&
        !is_park(final(self).log@[k]) && !is_poll_task(final(self).log@[k]),
      has_live_entry(old(self).log@, old(self).log@.len() as int) ==> result.is_some(),
      result.is_none() ==>
        forall |k: int| old(self).log@.len() as int <= k < final(self).log@.len() as int &&
          is_pop_injection_at(final(self).log@, k) ==>
          !get_pop_injection_task(final(self).log@[k]).is_some(),
      match result {
        Some((p, c)) => final(self).is_live(p)
          && final(self).inv_with(drop_n(final(self).queue(), c@))
          && tid_was_injected_before(final(self).log@, final(self).log@.len() as int, p.ghost_id@)
          && poll_ok_at(final(self).log@, final(self).log@.len() as int, p.ghost_id@, c@),
        None => final(self).inv(),
      },
  {
    let mut next = self.pop_current();
    let ghost after_first = self.log@;
    if next.is_none() {
      self.take_cross_thread_wakes();
      next = self.pop_current();
    }
    let ghost before_injection = self.log@;
    let mut accepted = false;
    if next.is_none() {
      accepted = self.pop_injection_action();
    }
    let ghost after_injection = self.log@;
    if accepted {
      next = self.pop_current();
    }
    proof {
      assert forall |k: int| old(self).log@.len() <= k < self.log@.len() implies {
        let e = #[trigger] self.log@[k];
        is_wakes(e) || is_pop_injection(e) && (accepted || get_pop_injection_task(e) is None)
      } by {
        if k < after_first.len() {
          prefix_preserves_at(after_first, before_injection, k);
          assert(is_wakes(after_first[k]));
        }
        if k < before_injection.len() {
          prefix_preserves_at(before_injection, after_injection, k);
          assert(is_wakes(before_injection[k]));
        }
        if k < after_injection.len() {
          prefix_preserves_at(after_injection, self.log@, k);
        }
      }
      if next is Some {
        let (p, c) = next->0;
        live_unfinished(*self, drop_n(self.queue(), c@), p.exec_id@);
      }
    }
    next
  }
}

} // end verus!
