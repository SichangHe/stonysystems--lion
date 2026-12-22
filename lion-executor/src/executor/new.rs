use lion_reactor::Reactor as LionReactor;
use crate::collections::{VecDeque, MpscReceiver, TaskSlab, TidLedger};
use crate::config::RuntimeConfig;
use crate::proof::invariants::*;
use crate::types::{GhostIdAllocator, Reactor, Task};
use super::Executor;
use vstd::prelude::*;

verus! {

impl Executor {
  pub fn new(
  reactor: LionReactor,
  injection_queue: MpscReceiver<Task>,
  config: RuntimeConfig,
  ) -> (result: Self)
    ensures
      slab_matches_log(gslab(result.inv_map@), result.log@),
      ghost_ids_wf(result.live_map@, result.inv_map@, result.ids@.next(), result.task_slab@),
      queue_ok(result.live_map@, result.inv_map@, result.ids@.next(), result.local_queue@, result.ghost_queue@, result.n_skipped@),
      log_ghosts_below(result.log@, result.ids@.next()),
  {
  let result = Executor {
    task_slab: TaskSlab::new(),
    local_queue: VecDeque::new(),
    injection_queue,
    reactor: Reactor::new(reactor),
    event_interval: config.event_interval,
    log: Ghost(Seq::empty()),
    live_map: Ghost(Map::empty()),
    inv_map: Ghost(Map::empty()),
    ids: Tracked(GhostIdAllocator::new()),
    ghost_queue: Ghost(Seq::empty()),
    n_skipped: Ghost(0),
  };
  proof {
    assert(result.log@.len() == 0);
  }
  result
  }
}

} // end verus!
