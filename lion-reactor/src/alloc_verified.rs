use crate::reactor::Reactor;
use crate::types::{IoError, IoResult, ResourceId};
use crate::spec::predicates::*;
use vstd::prelude::*;

verus! {

impl Reactor {
  // NOTE: the reactor does NOT recycle resource ids. `next_resource_id` is strictly
  // monotonic and the free-list reuse path is disabled ([RID-REUSE DISABLED] markers),
  // so each rid is handed out at most once. The ResourceSlab is indexed by rid, so its
  // window grows with the max live rid ⟹ worst-case UNBOUNDED memory for long-running
  // reactors. This is an accepted interim regression; bounded-memory recycling will be
  // reintroduced via generational ids (index, gen) that keep handles logically unique.
  #[verifier::rlimit(50)]
  pub fn alloc_resource_id(&mut self) -> (result: IoResult<ResourceId>)
    requires
      alloc_inv(old(self).log@, old(self).next_resource_id as nat),
      slab_alloc_inv(old(self).resources@, old(self).next_resource_id as nat),
      free_rids_wf(old(self).free_rids@, old(self).log@, old(self).resources@, old(self).next_resource_id as nat),
      forall |j: int| #![trigger is_wake_task_at(old(self).log@, j)] 0 <= j < old(self).log@.len() && is_wake_task_at(old(self).log@, j) ==>
        get_wake_task_source_rid(old(self).log@[j]) < old(self).next_resource_id as nat,
    ensures
      final(self).log == old(self).log,
      final(self).wheel == old(self).wheel,
      final(self).resources == old(self).resources,
      final(self).next_resource_id >= old(self).next_resource_id,
      alloc_inv(final(self).log@, final(self).next_resource_id as nat),
      free_rids_wf(final(self).free_rids@, final(self).log@, final(self).resources@, final(self).next_resource_id as nat),
      match result {
        IoResult::Ok(id) => {
          &&& id@ >= 1
          &&& id@ < final(self).next_resource_id as nat
          &&& !final(self).resources@.contains_key(id@)
          &&& no_prior_timer_registration(final(self).log@, id@, final(self).log@.len() as int)
          &&& no_prior_io_api_registration(final(self).log@, id@, final(self).log@.len() as int)
          &&& no_timer_with_rid_before(final(self).log@, id@, final(self).log@.len() as int)
          &&& no_io_api_with_rid_before(final(self).log@, id@, final(self).log@.len() as int)
          &&& forall |i: int| #![trigger final(self).free_rids@[i]] 0 <= i < final(self).free_rids@.len() ==> final(self).free_rids@[i] as nat != id@
        },
        IoResult::Err(_) => {
          old(self).next_resource_id == u64::MAX &&
          final(self).next_resource_id == old(self).next_resource_id &&
          final(self).free_rids@ == old(self).free_rids@
        }
      }
  {
    // [RID-REUSE DISABLED — restore when generational ids are added]
    // if let Some(rid) = self.free_rids.pop() {
    //   proof {
    //     free_rids_wf_pop(
    //       old(self).free_rids@,
    //       old(self).log@,
    //       old(self).resources@,
    //       old(self).next_resource_id as nat,
    //     );
    //     let ghost remaining = old(self).free_rids@.drop_last();
    //     assert(self.free_rids@ =~= remaining);
    //     assert forall |i: int| #![trigger self.free_rids@[i]]
    //       0 <= i < self.free_rids@.len() implies self.free_rids@[i] as nat != rid as nat
    //     by {
    //       assert(remaining[i] as nat != rid as nat);
    //     }
    //   }
    //   return IoResult::Ok(ResourceId(rid));
    // }
    if self.next_resource_id >= u64::MAX {
      IoResult::Err(IoError::resource_id_overflow())
    } else {
      let id = self.next_resource_id;
      self.next_resource_id = self.next_resource_id + 1;
      proof {
        let rid = id as nat;
        no_prior_timer_reg_vacuous(self.log@, rid, old(self).next_resource_id as nat);
        no_prior_io_api_reg_vacuous(self.log@, rid, old(self).next_resource_id as nat);
        assert(!self.resources@.contains_key(rid)) by {
          if self.resources@.contains_key(rid) {
            assert(rid < old(self).next_resource_id as nat);
          }
        }
        // [RID-REUSE DISABLED — restore when generational ids are added]
        // Reuse pop removed: free_rids is no longer known empty here. The free_rids_wf
        // ensures and the id-freshness clause both follow from the incoming free_rids_wf
        // under a monotonic next_rid increase (every free_rids[i] < old next_rid <= id).
        free_rids_wf_preserved_by_next_rid_increase(
          self.free_rids@,
          self.log@,
          self.resources@,
          old(self).next_resource_id as nat,
          self.next_resource_id as nat,
        );
      }
      IoResult::Ok(ResourceId(id))
    }
  }
}

}
