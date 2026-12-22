use lion_reactor::Reactor as LionReactor;
use crate::collections::MpscReceiver;
use crate::config::RuntimeConfig;
use crate::proof::invariants::*;
use crate::types::{GhostIdAllocator, LiveTasks, LocalQueue, NewTask, Reactor, TaskRef, WakeCtx};
use std::sync::Arc;
use vstd::thread::IsThread;
use super::Executor;
use vstd::prelude::*;

verus! {

impl Executor {
  pub fn new(
  reactor: LionReactor,
  injection_queue: MpscReceiver<NewTask>,
  here: Tracked<IsThread>,
  cross_thread_wakes: MpscReceiver<TaskRef>,
  wake_ctx: Arc<WakeCtx>,
  config: RuntimeConfig,
  ) -> (result: Self)
    ensures result.inv(),
  {
  let task_slab = LiveTasks::new(here);
  let result = Executor {
    local_queue: LocalQueue::new(Ghost(task_slab)),
    task_slab,
    injection_queue,
    cross_thread_wakes,
    wake_ctx,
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
