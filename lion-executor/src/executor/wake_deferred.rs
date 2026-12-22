use crate::types::TaskId;
use crate::spec::log::*;
use crate::spec::fifo_queue::*;
use crate::proof::invariants::*;
use crate::proof::helpers::*;
use crate::proof::fifo_helpers::*;
use super::Executor;
use vstd::prelude::*;

verus! {

impl Executor {
  pub fn wake_deferred(&mut self)
    requires
      all_queue_tids_injected(old(self).log@, old(self).ghost_queue@),
      fifo_queue_matches(old(self).log@, old(self).ghost_queue@),
      slab_matches_log(gslab(old(self).inv_map@), old(self).log@),
      ghost_ids_wf(old(self).live_map@, old(self).inv_map@, old(self).ids@.next(), old(self).task_slab@),
      queue_ok(old(self).live_map@, old(self).inv_map@, old(self).ids@.next(), old(self).local_queue@, old(self).ghost_queue@, old(self).n_skipped@),
      log_ghosts_below(old(self).log@, old(self).ids@.next()),
      old(self).task_slab.wf(),
    ensures
      final(self).log@.len() == old(self).log@.len() + 1,
      old(self).log@ =~= final(self).log@.subrange(0, old(self).log@.len() as int),
      is_drain_deferred_at(final(self).log@, old(self).log@.len() as int),
      all_queue_tids_injected(final(self).log@, final(self).ghost_queue@),
      fifo_queue_matches(final(self).log@, final(self).ghost_queue@),
      final(self).ghost_queue@.len() >= old(self).ghost_queue@.len(),
      slab_matches_log(gslab(final(self).inv_map@), final(self).log@),
      ghost_ids_wf(final(self).live_map@, final(self).inv_map@, final(self).ids@.next(), final(self).task_slab@),
      queue_ok(final(self).live_map@, final(self).inv_map@, final(self).ids@.next(), final(self).local_queue@, final(self).ghost_queue@, final(self).n_skipped@),
      log_ghosts_below(final(self).log@, final(self).ids@.next()),
      final(self).task_slab.wf(),
  {
    let ghost pre_log = self.log@;
    let ghost pre_queue = self.ghost_queue@;
    self.drain_deferred_into_local();

    proof {
      fifo_queue_prefix_preserved(pre_log, self.log@, pre_log.len() as int);
      fifo_queue_after_drain(self.log@, self.log@.len() as int);
      // fifo_queue_at(self.log@, self.log@.len()) ==
      //   fifo_queue_at(pre_log, pre_log.len()) + get_drain_task_ids(self.log@[pre_log.len()])
      // == pre_queue + task_ids
      // The external_body ensures: exists |task_ids| log == old.log.push(Drain{task_ids}) && queue == old.queue + task_ids
      // So get_drain_task_ids(self.log@[pre_log.len()]) == task_ids
      // And self.ghost_queue@ == pre_queue + task_ids
      // Therefore fifo_queue_at(self.log@, self.log@.len()) == pre_queue + task_ids == self.ghost_queue@
      let task_ids = choose |task_ids: Seq<crate::types::TID>| {
        self.log@ == pre_log.push(
          ExecutorEvent::Outbound(OutboundCall::Drain {
            source: DrainSource::Deferred,
            task_ids: task_ids,
          })
        ) &&
        self.ghost_queue@ =~= pre_queue + task_ids &&
        all_queue_tids_injected(self.log@, self.ghost_queue@)
      };
      assert(get_drain_task_ids(self.log@[pre_log.len() as int]) == task_ids);
      assert(fifo_queue_at(self.log@, self.log@.len() as int) =~= pre_queue + task_ids);
      assert(self.ghost_queue@ =~= pre_queue + task_ids);

      assert(is_drain_deferred_at(self.log@, pre_log.len() as int));
      assert(!is_pop_injection(self.log@[pre_log.len() as int])) by {
        drain_not_poll_task(self.log@[pre_log.len() as int]);
      }
      slab_inv_preserved_by_non_slab_event(gslab(self.inv_map@), pre_log, self.log@);
    }
  }
}

} // end verus!
