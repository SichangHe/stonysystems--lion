use crate::types::{IdPair, TaskView, TID};
use crate::spec::log::*;
use crate::spec::fifo_queue::*;
use crate::proof::invariants::*;
use crate::proof::helpers::*;
use crate::proof::fifo_helpers::*;
use crate::types::WakeQueue;
use super::Executor;
use super::inv::*;
use vstd::prelude::*;

verus! {

impl Executor {
  /// Pops the next task. Every entry is live, so its poll uses up exactly one entry of `queue()`.
  fn pop_current(&mut self) -> (ret: Option<(IdPair, Ghost<nat>)>)
    requires
      old(self).inv(),
    ensures
      final(self).log == old(self).log,
      final(self).same_tasks(*old(self)),
      match ret {
        Some((p, c)) => final(self).is_live(p)
          && final(self).inv_with(drop_n(final(self).queue(), c@))
          && poll_ok_at(final(self).log@, final(self).log@.len() as int, p.ghost_id@, c@),
        None => final(self).inv() && !has_live_entry(final(self).log@, final(self).log@.len() as int),
      },
  {
    let ghost queue = self.queue();
    proof { self.local_queue.lemma_live(self.task_slab); }
    let ticket = self.local_queue.pop_front(&self.task_slab)?;
    let ghost id = self.live_map@[ticket@];
    proof {
      live_unfinished(*old(self), queue, ticket@);
      assert(queue[0] == id);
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
    if next.is_none() {
      self.drain_reactor_ready_into_local();
      // With a task of this thread to run, wakes from other threads can wait until the park,
      // and their lock is left alone.
      let has_next = self.local_queue.len() > 0 || self.n_woken(WakeQueue::Task) > 0;
      self.drain_task_ready_into_local(!has_next);
      next = self.pop_current();
    }
    if next.is_none() && self.pop_injection_action() {
      next = self.pop_current();
    }
    proof {
      if next is Some {
        let (p, c) = next->0;
        live_unfinished(*self, drop_n(self.queue(), c@), p.exec_id@);
      }
    }
    next
  }
}

} // end verus!
