use crate::types::{TaskId, TaskIdPair, TaskView, TID};
use crate::spec::log::*;
use crate::spec::fifo_queue::*;
use crate::proof::invariants::*;
use crate::proof::helpers::*;
use crate::proof::fifo_helpers::*;
use super::Executor;
use vstd::prelude::*;

verus! {

impl Executor {
  pub fn next_task(&mut self) -> (result: Option<TaskIdPair>)
    requires
      all_queue_tids_injected(old(self).log@, gq(old(self).local_queue@)),
      fifo_queue_matches(old(self).log@, gq(old(self).local_queue@)),
      slab_matches_log(gslab(old(self).inv_map@), old(self).log@),
      ghost_ids_wf(old(self).live_map@, old(self).inv_map@, old(self).ids@.next(), old(self).task_slab@),
      queue_ok(old(self).live_map@, old(self).inv_map@, old(self).ids@.next(), old(self).local_queue@),
      log_ghosts_below(old(self).log@, old(self).ids@.next()),
      old(self).task_slab.wf(),
      inv_valid_task_polling(old(self).log@),
    ensures
      inv_valid_task_polling(final(self).log@),
      old(self).log@.len() <= final(self).log@.len(),
      old(self).log@ =~= final(self).log@.subrange(0, old(self).log@.len() as int),
      forall |k: int| old(self).log@.len() as int <= k < final(self).log@.len() as int ==>
        !is_tick_begin(final(self).log@[k]) && !is_tick_end(final(self).log@[k]) &&
        !is_park(final(self).log@[k]) && !is_poll_task(final(self).log@[k]),
      all_queue_tids_injected(final(self).log@, gq(final(self).local_queue@)),
      slab_matches_log(gslab(final(self).inv_map@), final(self).log@),
      ghost_ids_wf(final(self).live_map@, final(self).inv_map@, final(self).ids@.next(), final(self).task_slab@),
      queue_ok(final(self).live_map@, final(self).inv_map@, final(self).ids@.next(), final(self).local_queue@),
      log_ghosts_below(final(self).log@, final(self).ids@.next()),
      final(self).task_slab.wf(),
      result.is_some() ==>
        tid_was_injected_before(final(self).log@, final(self).log@.len() as int, result.unwrap()@.1),
      gq(old(self).local_queue@).len() > 0 ==> result.is_some(),
      result.is_none() ==>
        forall |k: int| old(self).log@.len() as int <= k < final(self).log@.len() as int &&
          is_pop_injection_at(final(self).log@, k) ==>
          !get_pop_injection_task(final(self).log@[k]).is_some(),
      result.is_some() ==> is_fifo_head_at(final(self).log@, final(self).log@.len() as int, result.unwrap()@.1),
      result.is_some() ==>
        fifo_queue_at(final(self).log@, final(self).log@.len() as int) ==
          Seq::empty().push(result.unwrap()@.1) + gq(final(self).local_queue@),
      result.is_some() ==> pair_ok(final(self).live_map@, final(self).inv_map@, result.unwrap()@),
      result.is_some() ==> result.unwrap()@.1 < final(self).ids@.next(),
      result.is_none() ==> fifo_queue_matches(final(self).log@, gq(final(self).local_queue@)),
  {
    // Path 1: Pop directly from local queue
    if let Some(task_id) = self.local_queue.pop_front() {
      proof {
        assert(task_id@.1 == gq(old(self).local_queue@)[0]);
        let queue = fifo_queue_at(self.log@, self.log@.len() as int);
        assert(queue == gq(old(self).local_queue@));
        assert(queue.len() > 0);
        assert(queue[0] == task_id@.1);
        assert(is_fifo_head_at(self.log@, self.log@.len() as int, task_id@.1));
        assert(gq(self.local_queue@) =~= gq(old(self).local_queue@).subrange(1, gq(old(self).local_queue@).len() as int));
        assert(queue =~= Seq::empty().push(task_id@.1) + gq(self.local_queue@));
      }
      return Some(task_id);
    }

    // Queue was empty since pop_front returned None
    let ghost pre_drain = self.log@;
    let ghost pre_drain_queue = gq(self.local_queue@);

    self.drain_reactor_ready_into_local();
    let ghost mid = self.log@;
    let ghost mid_queue = gq(self.local_queue@);
    proof {
      slab_inv_preserved_by_non_slab_event(gslab(self.inv_map@), pre_drain, mid);
      assert(!is_poll_task_at(mid, pre_drain.len() as int));
      e4_recover_no_new_polls(pre_drain, mid);
    }

    self.drain_task_ready_into_local();
    let ghost after_drains = self.log@;
    let ghost after_drains_queue = gq(self.local_queue@);
    proof {
      slab_inv_preserved_by_non_slab_event(gslab(self.inv_map@), mid, self.log@);
      assert(!is_poll_task_at(self.log@, mid.len() as int));
      e4_recover_no_new_polls(mid, self.log@);
    }

    proof {
      prefix_transitive(pre_drain, mid, self.log@);

      // pre_drain == old(self).log@, gq(old(self).local_queue@) was empty
      // So fifo_queue_at(pre_drain, pre_drain.len()) == Seq::empty()

      // Reactor drain: fifo_queue tracks the drain event
      fifo_queue_prefix_preserved(pre_drain, mid, pre_drain.len() as int);
      fifo_queue_after_drain(mid, mid.len() as int);
      let reactor_tids = choose |task_ids: Seq<TID>| {
        mid == pre_drain.push(
          ExecutorEvent::Outbound(OutboundCall::Drain {
            source: DrainSource::ReactorWake,
            task_ids: task_ids,
          })
        ) &&
        mid_queue =~= pre_drain_queue + task_ids &&
        all_queue_tids_injected(mid, mid_queue)
      };
      assert(get_drain_task_ids(mid[pre_drain.len() as int]) == reactor_tids);
      assert(fifo_queue_at(mid, mid.len() as int) =~= pre_drain_queue + reactor_tids);
      assert(mid_queue =~= pre_drain_queue + reactor_tids);

      // Task drain: fifo_queue tracks the drain event
      fifo_queue_prefix_preserved(mid, self.log@, mid.len() as int);
      fifo_queue_after_drain(self.log@, self.log@.len() as int);
      let task_tids = choose |task_ids: Seq<TID>| {
        self.log@ == mid.push(
          ExecutorEvent::Outbound(OutboundCall::Drain {
            source: DrainSource::TaskWake,
            task_ids: task_ids,
          })
        ) &&
        after_drains_queue =~= mid_queue + task_ids &&
        all_queue_tids_injected(self.log@, after_drains_queue)
      };
      assert(get_drain_task_ids(self.log@[mid.len() as int]) == task_tids);
      assert(fifo_queue_at(self.log@, self.log@.len() as int) =~= mid_queue + task_tids);
      assert(after_drains_queue =~= mid_queue + task_tids);
      // fifo_queue_matches(after_drains, after_drains_queue) established
    }

    // Path 2: Pop after drain
    if let Some(task_id) = self.local_queue.pop_front() {
      proof {
        // pop_front doesn't change log, so fifo_queue_at is unchanged
        assert(after_drains_queue =~= fifo_queue_at(self.log@, self.log@.len() as int));
        assert(task_id@.1 == after_drains_queue[0]);
        assert(is_fifo_head_at(self.log@, self.log@.len() as int, task_id@.1));
        assert(gq(self.local_queue@) =~= after_drains_queue.subrange(1, after_drains_queue.len() as int));
        assert(after_drains_queue =~= Seq::empty().push(task_id@.1) + gq(self.local_queue@));
      }
      return Some(task_id);
    }

    // Queue is still empty after drain. pop_front returned None → after_drains_queue was empty.
    // self.log@ == after_drains (pop_front doesn't change log)
    // fifo_queue_at(self.log@, self.log@.len()) == after_drains_queue == Seq::empty() == gq(self.local_queue@)

    let ghost pre_inj_log = self.log@;
    let ghost pre_inj_slab = self.task_slab@;
    let pop_result = self.pop_injection_action();
    proof {
      assert(!is_poll_task_at(self.log@, pre_inj_log.len() as int));
      e4_recover_no_new_polls(pre_inj_log, self.log@);
    }
    if let Some(task) = pop_result {
      let task_id = task.id();
      let ghost r = task_id@;
      let ghost slab_v = task@;
      let ghost gid_slab = self.task_slab@;
      let ghost gid_map = self.live_map@;
      let ghost gid_inv = self.inv_map@;
      let ghost gid_next = self.ids@.next();
      let ghost gid_q = self.local_queue@;
      let ghost tid = gid_next;
      let ghost task_view = TaskView { id: tid };
      let pair = TaskIdPair { real: task_id, ghost: Ghost(gid_next) };
      self.task_slab.insert(task_id.0, task);
      self.live_map = Ghost(self.live_map@.insert(r, gid_next));
      self.inv_map = Ghost(self.inv_map@.insert(gid_next, r));
      proof { let _id = self.ids.borrow_mut().take(); }
      self.local_queue.push_back(pair);
      proof {
        ghost_ids_insert_fresh(gid_map, gid_inv, gid_next, gid_slab, r, slab_v);
        gslab_insert(gid_inv, gid_next, r);
        log_ghosts_below_injection(pre_inj_log, self.log@, gid_next);
        assert(self.local_queue@ =~= gid_q.push((r, gid_next)));
        assert forall |k: int| 0 <= k < self.local_queue@.len() implies
          (#[trigger] self.local_queue@[k]).1 < self.ids@.next() &&
          pair_ok(self.live_map@, self.inv_map@, self.local_queue@[k])
        by {
          if k < gid_q.len() {
            assert(self.local_queue@[k] == gid_q[k]);
            assert(gid_q[k].0 != r);
            assert(pair_ok(gid_map, gid_inv, gid_q[k]));
          }
        }
        assert(gq(self.local_queue@) =~= gq(gid_q).push(tid));
      }

      proof {
        let inj_pos = pre_inj_log.len() as int;
        assert(is_pop_injection_at(self.log@, inj_pos));
        assert(get_pop_injection_task(self.log@[inj_pos]).is_some());
        assert(task_view.id == tid);
        assert(get_pop_injection_task(self.log@[inj_pos]).unwrap().id == tid);

        slab_inv_preserved_by_injection(gslab(gid_inv), pre_inj_log, self.log@, tid, task_view);

        assert(gq(self.local_queue@).len() == 1);
        assert(gq(self.local_queue@)[0] == tid);
        assert forall |k: int| 0 <= k < gq(self.local_queue@).len() as int implies
          tid_was_injected_before(self.log@, self.log@.len() as int, gq(self.local_queue@)[k])
        by {
          assert(gq(self.local_queue@)[k] == tid);
          assert(0 <= inj_pos);
          assert(inj_pos < self.log@.len());
          assert(get_pop_injection_task(self.log@[inj_pos]).unwrap().id == gq(self.local_queue@)[k]);
        }

        prefix_transitive(pre_drain, pre_inj_log, self.log@);

        fifo_queue_prefix_preserved(pre_inj_log, self.log@, pre_inj_log.len() as int);
        fifo_queue_after_push_injection(self.log@, self.log@.len() as int, tid);
        assert(fifo_queue_at(self.log@, self.log@.len() as int) =~= Seq::<TID>::empty().push(tid));
        assert(gq(self.local_queue@) =~= Seq::<TID>::empty().push(tid));
      }

      let result = self.local_queue.pop_front();
      proof {
        assert(result.is_some());
        assert(result.unwrap()@.1 == tid);
        assert(fifo_queue_at(self.log@, self.log@.len() as int) =~= Seq::<TID>::empty().push(tid));
        assert(is_fifo_head_at(self.log@, self.log@.len() as int, result.unwrap()@.1));
        assert(gq(self.local_queue@) =~= Seq::<TID>::empty());
        assert(Seq::<TID>::empty().push(tid) =~=
          Seq::empty().push(result.unwrap()@.1) + gq(self.local_queue@));
      }
      return result;
    }

    proof {
      prefix_transitive(pre_drain, pre_inj_log, self.log@);
      prefix_transitive(mid, pre_inj_log, self.log@);
      assert forall |k: int| pre_drain.len() as int <= k < self.log@.len() as int &&
        is_pop_injection_at(self.log@, k) implies
        !get_pop_injection_task(self.log@[k]).is_some()
      by {
        if k == pre_inj_log.len() as int {
        } else if k < mid.len() as int {
          prefix_preserves_at(mid, self.log@, k);
        } else {
          prefix_preserves_at(pre_inj_log, self.log@, k);
        }
      }

      fifo_queue_prefix_preserved(pre_inj_log, self.log@, pre_inj_log.len() as int);
      fifo_queue_after_failed_injection(self.log@, self.log@.len() as int);

      slab_inv_preserved_by_non_slab_event(gslab(self.inv_map@), pre_inj_log, self.log@);
    }

    None
  }
}

} // end verus!
