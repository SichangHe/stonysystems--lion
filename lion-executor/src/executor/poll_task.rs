use crate::types::{TaskRef, IdPair, PollResult, TID, TaskView};
use crate::spec::log::*;
use crate::spec::fifo_queue::*;
use crate::proof::invariants::*;
use crate::proof::helpers::*;
use super::Executor;
use super::inv::*;
use vstd::prelude::*;

verus! {

/// The notified flag lives in the task and mutes further wakes while set. Clear it for
/// every entry that leaves a wake queue, polled or not: `block_on`'s stand-in task is
/// never polled here, but must stay wakeable.
#[verifier::external_body]
pub(super) fn clear_task_notified(task: &TaskRef) {
  task.notified.set(false);
}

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
      final(self).local_queue@ =~= old(self).local_queue@,
      final(self).inv(),
      final(self).ids == old(self).ids,
      ({
        let pos = old(self).log@.len() as int;
        let result = get_poll_result(final(self).log@[pos]);
        result == PollResult::<()>::Invalid <==>
          tid_is_invalid(final(self).log@, pos, pair.ghost_id@)
      }),
  {
    clear_task_notified(&pair.exec_id);
    let result = self.task_slab.poll(&pair.exec_id);
    self.log_poll_task_action(pair.ghost_id, consumed, &result);
    if let PollResult::Ready(()) = result {
      self.task_slab.finish(&pair.exec_id);
      self.live_map = Ghost(self.live_map@.remove(pair.exec_id@));
    }
    proof { inv_after_poll(*old(self), *self, pair, self.log@.last(), drop_n(old(self).queue(), consumed@)); }
  }
}

} // end verus!
