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
  pub fn park(&mut self)
    requires
      all_queue_tids_injected(old(self).log@, old(self).ghost_queue@),
      fifo_queue_matches(old(self).log@, old(self).ghost_queue@),
      slab_matches_log(gslab(old(self).inv_map@), old(self).log@),
      ghost_ids_wf(old(self).live_map@, old(self).inv_map@, old(self).ids@.next(), old(self).task_slab@),
      queue_ok(old(self).live_map@, old(self).inv_map@, old(self).ids@.next(), old(self).local_queue@, old(self).ghost_queue@, old(self).n_skipped@),
      log_ghosts_below(old(self).log@, old(self).ids@.next()),
      old(self).task_slab.wf(),
    ensures
      final(self).log@.len() == old(self).log@.len() + 3,
      old(self).log@ =~= final(self).log@.subrange(0, old(self).log@.len() as int),
      is_park_at(final(self).log@, old(self).log@.len() as int),
      is_drain_reactor_wake_at(final(self).log@, (old(self).log@.len() + 1) as int),
      is_drain_task_wake_at(final(self).log@, (old(self).log@.len() + 2) as int),
      all_queue_tids_injected(final(self).log@, final(self).ghost_queue@),
      fifo_queue_matches(final(self).log@, final(self).ghost_queue@),
      slab_matches_log(gslab(final(self).inv_map@), final(self).log@),
      ghost_ids_wf(final(self).live_map@, final(self).inv_map@, final(self).ids@.next(), final(self).task_slab@),
      queue_ok(final(self).live_map@, final(self).inv_map@, final(self).ids@.next(), final(self).local_queue@, final(self).ghost_queue@, final(self).n_skipped@),
      log_ghosts_below(final(self).log@, final(self).ids@.next()),
      final(self).task_slab.wf(),
  {
    let has_deferred = self.has_deferred_action();
    let has_reactor_ready = self.has_reactor_ready_action();
    self.reset_and_drain_cross_thread_action();
    let has_task_ready = self.has_task_ready_action();
    let has_local_tasks = self.local_queue.len() > 0;

    let block_on_yielded = self.take_block_on_yielded_action();
    let require_timeout = !block_on_yielded && !has_deferred && !has_reactor_ready && !has_task_ready && !has_local_tasks;

    let ghost pre_park_log = self.log@;
    let ghost pre_park_queue = self.ghost_queue@;
    self.park_action(require_timeout);

    proof {
      assert forall |k: int| 0 <= k < self.ghost_queue@.len() as int implies
        tid_was_injected_before(self.log@, self.log@.len() as int, self.ghost_queue@[k])
      by {
        assert(self.ghost_queue@[k] == pre_park_queue[k]);
        assert(tid_was_injected_before(pre_park_log, pre_park_log.len() as int, pre_park_queue[k]));
        let j = choose |j: int| 0 <= j < pre_park_log.len() &&
          is_pop_injection_at(pre_park_log, j) &&
          get_pop_injection_task(pre_park_log[j]).is_some() &&
          get_pop_injection_task(pre_park_log[j]).unwrap().id == pre_park_queue[k];
        assert(self.log@[j] == pre_park_log[j]);
        assert(is_pop_injection_at(self.log@, j));
      }

      fifo_queue_prefix_preserved(pre_park_log, self.log@, pre_park_log.len() as int);
      fifo_queue_noop_event(self.log@, self.log@.len() as int);

      slab_inv_preserved_by_non_slab_event(gslab(self.inv_map@), pre_park_log, self.log@);
    }

    let ghost after_park_log = self.log@;
    let ghost after_park_queue = self.ghost_queue@;
    self.drain_reactor_ready_into_local();
    let ghost after_reactor_log = self.log@;
    let ghost after_reactor_queue = self.ghost_queue@;

    proof {
      fifo_queue_prefix_preserved(after_park_log, after_reactor_log, after_park_log.len() as int);
      fifo_queue_after_drain(after_reactor_log, after_reactor_log.len() as int);
      let reactor_tids = choose |task_ids: Seq<crate::types::TID>| {
        after_reactor_log == after_park_log.push(
          ExecutorEvent::Outbound(OutboundCall::Drain {
            source: DrainSource::ReactorWake,
            task_ids: task_ids,
          })
        ) &&
        after_reactor_queue =~= after_park_queue + task_ids &&
        all_queue_tids_injected(after_reactor_log, after_reactor_queue)
      };
      assert(get_drain_task_ids(after_reactor_log[after_park_log.len() as int]) == reactor_tids);
      assert(fifo_queue_at(after_reactor_log, after_reactor_log.len() as int) =~= after_park_queue + reactor_tids);
      assert(after_reactor_queue =~= after_park_queue + reactor_tids);

      slab_inv_preserved_by_non_slab_event(gslab(self.inv_map@), after_park_log, after_reactor_log);
    }

    self.drain_task_ready_into_local();

    proof {
      fifo_queue_prefix_preserved(after_reactor_log, self.log@, after_reactor_log.len() as int);
      fifo_queue_after_drain(self.log@, self.log@.len() as int);
      let task_tids = choose |task_ids: Seq<crate::types::TID>| {
        self.log@ == after_reactor_log.push(
          ExecutorEvent::Outbound(OutboundCall::Drain {
            source: DrainSource::TaskWake,
            task_ids: task_ids,
          })
        ) &&
        self.ghost_queue@ =~= after_reactor_queue + task_ids &&
        all_queue_tids_injected(self.log@, self.ghost_queue@)
      };
      assert(get_drain_task_ids(self.log@[after_reactor_log.len() as int]) == task_tids);
      assert(fifo_queue_at(self.log@, self.log@.len() as int) =~= after_reactor_queue + task_tids);
      assert(self.ghost_queue@ =~= after_reactor_queue + task_tids);

      slab_inv_preserved_by_non_slab_event(gslab(self.inv_map@), after_reactor_log, self.log@);
    }
  }
}

} // end verus!
