use crate::types::{TaskId, IdPair, PollResult, Task, TID, TaskView};
use crate::spec::log::*;
use crate::proof::invariants::*;
use crate::proof::helpers::*;
use crate::tls;
use super::Executor;
use vstd::prelude::*;

verus! {

// The notified flag is keyed by exec ID and mutes further wakes while set. Every
// entry leaving the queues must clear it, polled or not: a flag left by a finished
// task would mute the next task that reuses its exec ID.
#[verifier::external_body]
pub(super) fn clear_task_notified(task_id: TaskId) {
  tls::clear_notified(task_id);
}

impl Executor {
  pub fn poll_task(&mut self, pair: IdPair, c: Ghost<nat>)
    requires
      slab_matches_log(gslab(old(self).inv_map@), old(self).log@),
      ghost_ids_wf(old(self).live_map@, old(self).inv_map@, old(self).ids@.next(), old(self).task_slab@),
      queue_ok(old(self).live_map@, old(self).inv_map@, old(self).ids@.next(), old(self).local_queue@, old(self).ghost_queue@, old(self).n_skipped@),
      log_ghosts_below(old(self).log@, old(self).ids@.next()),
      pair_live(old(self).live_map@, pair@),
      old(self).task_slab.wf(),
    ensures
      final(self).log@.len() == old(self).log@.len() + 1,
      old(self).log@ =~= final(self).log@.subrange(0, old(self).log@.len() as int),
      is_poll_task_at(final(self).log@, old(self).log@.len() as int),
      get_poll_task_id(final(self).log@[old(self).log@.len() as int]) == pair@.1,
      get_poll_consumed(final(self).log@[old(self).log@.len() as int]) == c@,
      !is_tick_begin(final(self).log@[old(self).log@.len() as int]),
      !is_tick_end(final(self).log@[old(self).log@.len() as int]),
      !is_park(final(self).log@[old(self).log@.len() as int]),
      final(self).local_queue@ =~= old(self).local_queue@,
      final(self).ghost_queue == old(self).ghost_queue,
      final(self).n_skipped == old(self).n_skipped,
      final(self).ids == old(self).ids,
      slab_matches_log(gslab(final(self).inv_map@), final(self).log@),
      ghost_ids_wf(final(self).live_map@, final(self).inv_map@, final(self).ids@.next(), final(self).task_slab@),
      queue_ok(final(self).live_map@, final(self).inv_map@, final(self).ids@.next(), final(self).local_queue@, final(self).ghost_queue@, final(self).n_skipped@),
      log_ghosts_below(final(self).log@, final(self).ids@.next()),
      final(self).task_slab.wf(),
      ({
        let pos = old(self).log@.len() as int;
        let result = get_poll_result(final(self).log@[pos]);
        result == PollResult::<()>::Invalid <==>
          tid_is_invalid(final(self).log@, pos, pair@.1)
      }),
  {
    clear_task_notified(pair.exec_id);
    let ghost old_inv = self.inv_map@;
    let ghost old_live = self.live_map@;
    let ghost gs = gslab(old_inv);
    let ghost old_slab = self.task_slab@;
    let ghost old_log = self.log@;
    let ghost r = pair@.0;
    let ghost tid = pair@.1;
    match self.task_slab.remove(pair.exec_id.0) {
      Some(task) => {
        proof {
          assert(old_live.contains_key(r));
          assert(old_live[r] == tid);
          assert(old_inv.contains_key(tid));
          assert(gs.contains_key(tid));
          assert(tid_was_injected_before(old_log, old_log.len() as int, tid));
          assert(!tid_returned_ready_before(old_log, old_log.len() as int, tid));
        }
        let (result, task_back) = self.poll_task_action(pair, c, Some(task));
        let ghost post_log = self.log@;
        let ghost pos = old_log.len() as int;
        proof {
          log_ghosts_below_non_injection(old_log, post_log, self.ids@.next());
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
              ghost_ids_remove(old_live, old_inv, self.ids@.next(), old_slab, r);
              let pre_n_skipped = self.n_skipped@;
              assert forall |k: int| 0 <= k < pre_n_skipped implies !self.inv_map@.contains_key(#[trigger] self.ghost_queue@[k])
              by { assert(!old_inv.contains_key(self.ghost_queue@[k])); }
              assert forall |k: int| 0 <= k < self.local_queue@.len() &&
                #[trigger] self.inv_map@.contains_key(self.ghost_queue@[pre_n_skipped + k]) implies
                self.inv_map@[self.ghost_queue@[pre_n_skipped + k]] == self.local_queue@[k]
              by { assert(old_inv.contains_key(self.ghost_queue@[pre_n_skipped + k])); }
            }
          }
          _ => {
            let task_to_insert = task_back.unwrap();
            self.task_slab.insert(pair.exec_id.0, task_to_insert);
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
        proof { assert(old_live.contains_key(r)); }
      }
    }
  }
}

} // end verus!
