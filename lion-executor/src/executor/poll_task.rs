use crate::types::{TaskId, TaskIdPair, PollResult, Task, TID, TaskView};
use crate::spec::log::*;
use crate::proof::invariants::*;
use crate::proof::helpers::*;
use crate::tls;
use super::Executor;
use vstd::prelude::*;

verus! {

#[verifier::external_body]
fn clear_task_notified(task_id: TaskId) {
  tls::clear_notified(task_id);
}

impl Executor {
  pub fn poll_task(&mut self, pair: TaskIdPair)
    requires
      slab_matches_log(gslab(old(self).inv_map@), old(self).log@),
      ghost_ids_wf(old(self).live_map@, old(self).inv_map@, old(self).next_ghost@, old(self).task_slab@),
      queue_ok(old(self).live_map@, old(self).inv_map@, old(self).next_ghost@, old(self).local_queue@),
      log_ghosts_below(old(self).log@, old(self).next_ghost@),
      pair_ok(old(self).live_map@, old(self).inv_map@, pair@),
      old(self).task_slab.wf(),
    ensures
      final(self).log@.len() == old(self).log@.len() + 1,
      old(self).log@ =~= final(self).log@.subrange(0, old(self).log@.len() as int),
      is_poll_task_at(final(self).log@, old(self).log@.len() as int),
      get_poll_task_id(final(self).log@[old(self).log@.len() as int]) == pair@.1,
      !is_tick_begin(final(self).log@[old(self).log@.len() as int]),
      !is_tick_end(final(self).log@[old(self).log@.len() as int]),
      !is_park(final(self).log@[old(self).log@.len() as int]),
      final(self).local_queue@ =~= old(self).local_queue@,
      final(self).next_ghost == old(self).next_ghost,
      slab_matches_log(gslab(final(self).inv_map@), final(self).log@),
      ghost_ids_wf(final(self).live_map@, final(self).inv_map@, final(self).next_ghost@, final(self).task_slab@),
      queue_ok(final(self).live_map@, final(self).inv_map@, final(self).next_ghost@, final(self).local_queue@),
      log_ghosts_below(final(self).log@, final(self).next_ghost@),
      final(self).task_slab.wf(),
      ({
        let pos = old(self).log@.len() as int;
        let result = get_poll_result(final(self).log@[pos]);
        result == PollResult::<()>::Invalid <==>
          tid_is_invalid(final(self).log@, pos, pair@.1)
      }),
  {
    clear_task_notified(pair.real);
    let ghost old_inv = self.inv_map@;
    let ghost old_live = self.live_map@;
    let ghost gs = gslab(old_inv);
    let ghost old_slab = self.task_slab@;
    let ghost old_log = self.log@;
    let ghost r = pair@.0;
    let ghost tid = pair@.1;
    match self.task_slab.remove(pair.real.0) {
      Some(task) => {
        proof {
          assert(old_live.contains_key(r));
          assert(old_live[r] == tid);
          assert(old_inv.contains_key(tid));
          assert(gs.contains_key(tid));
          assert(tid_was_injected_before(old_log, old_log.len() as int, tid));
          assert(!tid_returned_ready_before(old_log, old_log.len() as int, tid));
        }
        let (result, task_back) = self.poll_task_action(pair, Some(task));
        let ghost post_log = self.log@;
        let ghost pos = old_log.len() as int;
        proof {
          log_ghosts_below_non_injection(old_log, post_log, self.next_ghost@);
          assert(!tid_is_invalid(post_log, pos, tid)) by {
            e4_witness_survives_extension(old_log, post_log, pos, tid);
            assert(!tid_returned_ready_before(post_log, pos, tid)) by {
              if tid_returned_ready_before(post_log, pos, tid) {
                let k = choose |k: int| 0 <= k < pos &&
                  is_poll_task_at(post_log, k) && get_poll_task_id(post_log[k]) == tid &&
                  get_poll_result(post_log[k]) == PollResult::<()>::Ready(());
                assert(post_log[k] == old_log[k]);
                assert(is_poll_task_at(old_log, k));
                assert(get_poll_task_id(old_log[k]) == tid);
                assert(get_poll_result(old_log[k]) == PollResult::<()>::Ready(()));
                assert(tid_returned_ready_before(old_log, old_log.len() as int, tid));
              }
            }
          }
        }
        match result {
          PollResult::Ready(()) => {
            self.live_map = Ghost(self.live_map@.remove(r));
            self.inv_map = Ghost(self.inv_map@.remove(tid));
            proof {
              slab_inv_preserved_by_poll_ready(gs, old_log, post_log, tid);
              gslab_remove(old_inv, tid);
              ghost_ids_remove(old_live, old_inv, self.next_ghost@, old_slab, r);
              assert forall |k: int| 0 <= k < self.local_queue@.len() implies
                (#[trigger] self.local_queue@[k]).1 < self.next_ghost@ &&
                pair_ok(self.live_map@, self.inv_map@, self.local_queue@[k])
              by {
                assert(pair_ok(old_live, old_inv, self.local_queue@[k]));
              }
            }
          }
          _ => {
            let task_to_insert = task_back.unwrap();
            self.task_slab.insert(pair.real.0, task_to_insert);
            proof {
              assert(get_poll_result(post_log[pos]) == PollResult::<()>::Pending);
              slab_inv_preserved_by_poll_pending(gs, old_log, post_log, tid, TaskView { id: tid });
              assert(gs.remove(tid).insert(tid, TaskView { id: tid }) =~= gs);
              assert(forall |x: TID| #[trigger] self.task_slab@.contains_key(x) <==> old_slab.contains_key(x));
            }
          }
        }
      }
      None => {
        proof {
          assert(!old_live.contains_key(r));
          assert(!gs.contains_key(tid)) by {
            if old_inv.contains_key(tid) {
              assert(old_inv[tid] == r);
              assert(old_live.contains_key(old_inv[tid]));
            }
          }
          assert(tid_is_invalid(old_log, old_log.len() as int, tid)) by {
            if tid_was_injected_before(old_log, old_log.len() as int, tid) &&
               !tid_returned_ready_before(old_log, old_log.len() as int, tid) {
              assert(gs.contains_key(tid));
            }
          }
        }
        self.poll_task_invalid_action(pair);
        proof {
          log_ghosts_below_non_injection(old_log, self.log@, self.next_ghost@);
          tid_invalid_survives_one_step(old_log, self.log@, tid);
          slab_inv_preserved_by_poll_invalid(gs, old_log, self.log@, tid);
        }
      }
    }
  }
}

} // end verus!
