use lion_reactor::Reactor as LionReactor;
use crate::collections::{VecDeque, MpscReceiver};
use crate::config::RuntimeConfig;
use crate::proof::invariants::*;
use crate::types::{GhostIdAllocator, LiveTasks, Reactor, TaskRef};
use super::Executor;
use vstd::prelude::*;

verus! {

impl Executor {
  pub fn new(
  reactor: LionReactor,
  injection_queue: MpscReceiver<TaskRef>,
  task_slab: LiveTasks,
  cross_thread_wakes: MpscReceiver<TaskRef>,
  config: RuntimeConfig,
  ) -> (result: Self)
    ensures result.inv(),
  {
  let result = Executor {
    task_slab,
    local_queue: VecDeque::new(),
    injection_queue,
    cross_thread_wakes,
    reactor: Reactor::new(reactor),
    event_interval: config.event_interval,
    log: Ghost(Seq::empty()),
    live_map: Ghost(Map::empty()),
    ids: Tracked(GhostIdAllocator::new()),
  };
  proof {
    assert(result.log@.len() == 0);
  }
  result
  }
}

} // end verus!
