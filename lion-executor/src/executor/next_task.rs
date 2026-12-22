use crate::types::{TaskId, IdPair, TaskView, TID};
use crate::spec::log::*;
use crate::spec::fifo_queue::*;
use crate::proof::invariants::*;
use crate::proof::helpers::*;
use crate::proof::fifo_helpers::*;
use super::Executor;
use super::poll_task::clear_task_notified;
use vstd::prelude::*;

verus! {

impl Executor {
  // 🧑 "on pop from the local queue: look up the current ghost ID from the
  // slab/live map; if the slot is empty, skip the entry and log nothing; if a
  // different (newer) task is in the slot, just run it under its own ghost ID."
  // Pops exec IDs until one names a live slot; returns that task's IdPair and
  // how many spec-queue entries the poll will use up (skipped ones included).
  fn pop_current(&mut self) -> (ret: Option<(IdPair, Ghost<nat>)>)
    requires
      all_queue_tids_injected(old(self).log@, old(self).wq@),
      fifo_queue_matches(old(self).log@, old(self).wq@),
      slab_matches_log(gslab(old(self).inv_map@), old(self).log@),
      ghost_ids_wf(old(self).live_map@, old(self).inv_map@, old(self).ids@.next(), old(self).task_slab@),
      queue_ok(old(self).live_map@, old(self).inv_map@, old(self).ids@.next(), old(self).local_queue@, old(self).wq@, old(self).n_dead@),
      old(self).task_slab.wf(),
    ensures
      final(self).log == old(self).log,
      final(self).task_slab@ == old(self).task_slab@,
      final(self).task_slab.wf() == old(self).task_slab.wf(),
      final(self).live_map == old(self).live_map,
      final(self).inv_map == old(self).inv_map,
      final(self).ids == old(self).ids,
      queue_ok(final(self).live_map@, final(self).inv_map@, final(self).ids@.next(), final(self).local_queue@, final(self).wq@, final(self).n_dead@),
      all_queue_tids_injected(final(self).log@, final(self).wq@),
      ret.is_none() ==> final(self).wq@ == old(self).wq@ && !has_live_entry(final(self).log@, final(self).log@.len() as int),
      ret.is_some() ==> ({
        let (p, c) = ret.unwrap();
        &&& pair_live(final(self).live_map@, p@)
        &&& p@.1 < final(self).ids@.next()
        &&& final(self).n_dead@ == 0
        &&& c@ <= old(self).wq@.len()
        &&& final(self).wq@ =~= drop_n(old(self).wq@, c@)
        &&& poll_ok_at(final(self).log@, final(self).log@.len() as int, p@.1, c@)
      }),
  {
    loop
      invariant
        self.log == old(self).log,
        self.task_slab@ == old(self).task_slab@,
        self.task_slab.wf() == old(self).task_slab.wf(),
        self.live_map == old(self).live_map,
        self.inv_map == old(self).inv_map,
        self.ids == old(self).ids,
        self.wq == old(self).wq,
        all_queue_tids_injected(self.log@, self.wq@),
        fifo_queue_matches(self.log@, self.wq@),
        slab_matches_log(gslab(self.inv_map@), self.log@),
        ghost_ids_wf(self.live_map@, self.inv_map@, self.ids@.next(), self.task_slab@),
        queue_ok(self.live_map@, self.inv_map@, self.ids@.next(), self.local_queue@, self.wq@, self.n_dead@),
      decreases self.local_queue@.len(),
    {
      let ghost q0 = self.local_queue@;
      let ghost nd = self.n_dead@;
      let ghost wq = self.wq@;
      match self.local_queue.pop_front() {
        None => {
          proof {
            assert forall |k: int| 0 <= k < wq.len() implies
              tid_returned_ready_before(self.log@, self.log@.len() as int, #[trigger] wq[k])
            by {
              assert(!self.inv_map@.contains_key(wq[k]));
              assert(!gslab(self.inv_map@).contains_key(wq[k]));
            }
            assert(fifo_queue_at(self.log@, self.log@.len() as int) == wq);
          }
          return None;
        }
        Some(e) => {
          let ghost s = wq[nd as int];
          proof {
            assert(q0[0] == e@);
            assert(self.local_queue@ =~= q0.subrange(1, q0.len() as int));
          }
          if self.task_slab.get(e.0).is_some() {
            let ghost g = self.live_map@[e@];
            let ghost c: nat = nd + 1;
            self.wq = Ghost(drop_n(wq, c));
            self.n_dead = Ghost(0);
            proof {
              assert(self.live_map@.contains_key(e@));
              assert(self.inv_map@.contains_key(g));
              let l = self.log@;
              let n = l.len() as int;
              assert(fifo_queue_at(l, n) == wq);
              assert forall |k: int| 0 <= k < c - 1 implies
                tid_returned_ready_before(l, n, #[trigger] wq[k])
              by {
                assert(!self.inv_map@.contains_key(wq[k]));
                assert(!gslab(self.inv_map@).contains_key(wq[k]));
              }
              if s != g {
                assert(!self.inv_map@.contains_key(s)) by {
                  if self.inv_map@.contains_key(s) {
                    assert(0 <= 0 < q0.len() && self.inv_map@.contains_key(wq[nd as int + 0]));
                    assert(self.inv_map@[s] == e@);
                  }
                }
                assert(!gslab(self.inv_map@).contains_key(s));
              }
              assert forall |k: int| 0 <= k < self.local_queue@.len() &&
                #[trigger] self.inv_map@.contains_key(self.wq@[0 + k]) implies
                self.inv_map@[self.wq@[0 + k]] == self.local_queue@[k]
              by {
                assert(self.wq@[k] == wq[nd + 1 + k]);
                assert(self.local_queue@[k] == q0[k + 1]);
                assert(self.inv_map@.contains_key(wq[nd as int + (k + 1)]));
              }
              assert forall |k: int| 0 <= k < self.wq@.len() implies #[trigger] self.wq@[k] < self.ids@.next()
              by { assert(self.wq@[k] == wq[c + k]); }
              assert forall |k: int| 0 <= k < self.wq@.len() implies
                tid_was_injected_before(l, n, #[trigger] self.wq@[k])
              by { assert(self.wq@[k] == wq[c + k]); }
            }
            return Some((IdPair { exec_id: e, ghost_id: Ghost(g) }, Ghost(c)));
          }
          clear_task_notified(e);
          self.n_dead = Ghost(nd + 1);
          proof {
            assert(!self.live_map@.contains_key(e@));
            assert(!self.inv_map@.contains_key(s)) by {
              if self.inv_map@.contains_key(s) {
                assert(0 <= 0 < q0.len() && self.inv_map@.contains_key(wq[nd as int + 0]));
                assert(self.inv_map@[s] == e@);
              }
            }
            assert forall |k: int| 0 <= k < self.n_dead@ implies !self.inv_map@.contains_key(#[trigger] wq[k])
            by { if k < nd { } }
            assert forall |k: int| 0 <= k < self.local_queue@.len() &&
              #[trigger] self.inv_map@.contains_key(wq[self.n_dead@ + k]) implies
              self.inv_map@[wq[self.n_dead@ + k]] == self.local_queue@[k]
            by {
              assert(self.local_queue@[k] == q0[k + 1]);
              assert(self.inv_map@.contains_key(wq[nd as int + (k + 1)]));
            }
          }
        }
      }
    }
  }

  pub fn next_task(&mut self) -> (result: Option<(IdPair, Ghost<nat>)>)
    requires
      all_queue_tids_injected(old(self).log@, old(self).wq@),
      fifo_queue_matches(old(self).log@, old(self).wq@),
      slab_matches_log(gslab(old(self).inv_map@), old(self).log@),
      ghost_ids_wf(old(self).live_map@, old(self).inv_map@, old(self).ids@.next(), old(self).task_slab@),
      queue_ok(old(self).live_map@, old(self).inv_map@, old(self).ids@.next(), old(self).local_queue@, old(self).wq@, old(self).n_dead@),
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
      all_queue_tids_injected(final(self).log@, final(self).wq@),
      slab_matches_log(gslab(final(self).inv_map@), final(self).log@),
      ghost_ids_wf(final(self).live_map@, final(self).inv_map@, final(self).ids@.next(), final(self).task_slab@),
      queue_ok(final(self).live_map@, final(self).inv_map@, final(self).ids@.next(), final(self).local_queue@, final(self).wq@, final(self).n_dead@),
      log_ghosts_below(final(self).log@, final(self).ids@.next()),
      final(self).task_slab.wf(),
      has_live_entry(old(self).log@, old(self).log@.len() as int) ==> result.is_some(),
      result.is_none() ==>
        forall |k: int| old(self).log@.len() as int <= k < final(self).log@.len() as int &&
          is_pop_injection_at(final(self).log@, k) ==>
          !get_pop_injection_task(final(self).log@[k]).is_some(),
      result.is_none() ==> fifo_queue_matches(final(self).log@, final(self).wq@),
      result.is_some() ==> ({
        let (p, c) = result.unwrap();
        let n = final(self).log@.len() as int;
        &&& pair_live(final(self).live_map@, p@)
        &&& p@.1 < final(self).ids@.next()
        &&& tid_was_injected_before(final(self).log@, n, p@.1)
        &&& poll_ok_at(final(self).log@, n, p@.1, c@)
        &&& drop_n(fifo_queue_at(final(self).log@, n), c@) =~= final(self).wq@
      }),
  {
    // Path 1: pop from the local queue
    let r1 = self.pop_current();
    if r1.is_some() {
      proof { live_pair_injected(self.log@, self.live_map@, self.inv_map@, self.ids@.next(), self.task_slab@, r1.unwrap().0@); }
      return r1;
    }
    let ghost pre_drain = self.log@;
    let ghost pre_drain_queue = self.wq@;

    self.drain_reactor_ready_into_local();
    let ghost mid = self.log@;
    let ghost mid_queue = self.wq@;
    proof {
      slab_inv_preserved_by_non_slab_event(gslab(self.inv_map@), pre_drain, mid);
      assert(!is_poll_task_at(mid, pre_drain.len() as int));
      e4_recover_no_new_polls(pre_drain, mid);
    }

    self.drain_task_ready_into_local();
    let ghost after_drains = self.log@;
    let ghost after_drains_queue = self.wq@;
    proof {
      slab_inv_preserved_by_non_slab_event(gslab(self.inv_map@), mid, self.log@);
      assert(!is_poll_task_at(self.log@, mid.len() as int));
      e4_recover_no_new_polls(mid, self.log@);
    }

    proof {
      prefix_transitive(pre_drain, mid, self.log@);

      // pre_drain == old(self).log@, old(self).wq@ was empty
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

    // Path 2: pop after drain
    let r2 = self.pop_current();
    if r2.is_some() {
      proof { live_pair_injected(self.log@, self.live_map@, self.inv_map@, self.ids@.next(), self.task_slab@, r2.unwrap().0@); }
      return r2;
    }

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
      let ghost gid_wq = self.wq@;
      let ghost tid = gid_next;
      let ghost task_view = TaskView { id: tid };
      self.task_slab.insert(task_id.0, task);
      self.live_map = Ghost(self.live_map@.insert(r, gid_next));
      self.inv_map = Ghost(self.inv_map@.insert(gid_next, r));
      proof { let _id = self.ids.borrow_mut().take(); }
      self.local_queue.push_back(task_id);
      self.wq = Ghost(self.wq@.push(gid_next));
      proof {
        ghost_ids_insert_fresh(gid_map, gid_inv, gid_next, gid_slab, r, slab_v);
        gslab_insert(gid_inv, gid_next, r);
        log_ghosts_below_injection(pre_inj_log, self.log@, gid_next);
        queue_ok_push_fresh(gid_map, gid_inv, gid_next, gid_slab, gid_q, gid_wq, self.n_dead@, r);
      }

      proof {
        let inj_pos = pre_inj_log.len() as int;
        assert(is_pop_injection_at(self.log@, inj_pos));
        assert(get_pop_injection_task(self.log@[inj_pos]).is_some());
        assert(task_view.id == tid);
        assert(get_pop_injection_task(self.log@[inj_pos]).unwrap().id == tid);

        slab_inv_preserved_by_injection(gslab(gid_inv), pre_inj_log, self.log@, tid, task_view);

        data_inv_preserved_by_extension(pre_inj_log, self.log@, gid_wq);
        assert forall |k: int| 0 <= k < self.wq@.len() as int implies
          tid_was_injected_before(self.log@, self.log@.len() as int, self.wq@[k])
        by {
          if k < gid_wq.len() {
            assert(self.wq@[k] == gid_wq[k]);
          } else {
            assert(self.wq@[k] == tid);
            assert(get_pop_injection_task(self.log@[inj_pos]).unwrap().id == self.wq@[k]);
          }
        }

        prefix_transitive(pre_drain, pre_inj_log, self.log@);

        fifo_queue_prefix_preserved(pre_inj_log, self.log@, pre_inj_log.len() as int);
        fifo_queue_after_push_injection(self.log@, self.log@.len() as int, tid);
        assert(fifo_queue_at(self.log@, self.log@.len() as int) =~= gid_wq.push(tid));
        assert(self.wq@ =~= gid_wq.push(tid));
        assert(!tid_returned_ready_before(self.log@, self.log@.len() as int, tid)) by {
          assert(gslab(self.inv_map@).contains_key(tid));
        }
        assert(self.wq@[self.wq@.len() - 1] == tid);
        assert(has_live_entry(self.log@, self.log@.len() as int));
      }
      let r3 = self.pop_current();
      proof { live_pair_injected(self.log@, self.live_map@, self.inv_map@, self.ids@.next(), self.task_slab@, r3.unwrap().0@); }
      return r3;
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
