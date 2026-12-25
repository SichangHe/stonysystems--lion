use crate::types::{IdPair, TaskView, TID};
use crate::spec::log::*;
use crate::spec::fifo_queue::*;
use crate::proof::invariants::*;
use crate::proof::helpers::*;
use crate::proof::fifo_helpers::*;
use super::Executor;
use super::inv::*;
use super::poll_task::clear_task_notified;
use vstd::prelude::*;

verus! {

impl Executor {
  /// Pops exec IDs until one names a live slot. Returns the task now in that slot,
  /// possibly a newer one that reuses the exec ID, and how many entries of `queue()`
  /// its poll uses up: the skipped ones plus this one.
  fn pop_current(&mut self) -> (ret: Option<(IdPair, Ghost<nat>)>)
    requires
      old(self).inv(),
    ensures
      final(self).log == old(self).log,
      final(self).same_tasks(*old(self)),
      match ret {
        Some((p, c)) => final(self).is_live(p)
          && final(self).inv_with(drop_n(final(self).queue(), c@))
          && final(self).local_queue@.len() == drop_n(final(self).queue(), c@).len()
          && poll_ok_at(final(self).log@, final(self).log@.len() as int, p.ghost_id@, c@),
        None => final(self).inv() && !has_live_entry(final(self).log@, final(self).log@.len() as int),
      },
  {
    loop
      invariant
        self.log == old(self).log,
        self.same_tasks(*old(self)),
        self.inv(),
      decreases self.local_queue@.len(),
    {
      let ghost queue = self.queue();
      let ghost n_skipped = queue.len() - self.local_queue@.len();
      proof {
        assert forall |k: int| 0 <= k < n_skipped implies
          tid_returned_ready_before(self.log@, self.log@.len() as int, #[trigger] queue[k])
        by { assert(!self.live_tasks().contains_key(queue[k])); }
      }
      let e = match self.local_queue.pop_front() {
        Some(e) => e,
        None => return None,
      };
      if self.task_slab.get(e.0).is_some() {
        let ghost c = (n_skipped + 1) as nat;
        let ghost id = self.live_map@[e@];
        proof {
          if queue[n_skipped] != id { assert(!self.live_tasks().contains_key(queue[n_skipped])); }
        }
        return Some((IdPair { exec_id: e, ghost_id: Ghost(id) }, Ghost(c)));
      }
      clear_task_notified(e);
    }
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
      self.drain_task_ready_into_local();
      next = self.pop_current();
    }
    if next.is_none() && self.pop_injection_action() {
      next = self.pop_current();
    }
    proof {
      if let Some((p, c)) = next {
        live_unfinished(*self, drop_n(self.queue(), c@), p.exec_id@);
      }
    }
    next
  }
}

} // end verus!
