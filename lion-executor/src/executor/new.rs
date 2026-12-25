use lion_reactor::{InterruptHandle, Reactor as LionReactor};
use crate::collections::{MpscReceiver, MpscSender};
use crate::config::RuntimeConfig;
use crate::proof::invariants::*;
use crate::types::{ExecutorTokens, GhostIdAllocator, LiveTasks, NewTask, Reactor, TaskRef, WakeCtx};
use std::sync::Arc;
use super::Executor;
use vstd::prelude::*;

verus! {

impl Executor {
  pub fn new(
  reactor: LionReactor,
  injection_queue: MpscReceiver<NewTask>,
  cross_thread_tx: MpscSender<TaskRef>,
  cross_thread_wakes: MpscReceiver<TaskRef>,
  interrupt: InterruptHandle,
  config: RuntimeConfig,
  ) -> (result: Self)
    ensures result.inv(),
  {
  let (wake_ctx, Tracked(tokens)) = WakeCtx::new(cross_thread_tx, interrupt);
  let tracked ExecutorTokens { here, turn, live, members, local, sleep, deferred } = tokens;
  let task_slab = LiveTasks::new(Tracked(here), Tracked(live), Tracked(members), Ghost(wake_ctx.ids()));
  let result = Executor {
    turn: Tracked(turn),
    local: Tracked(local),
    deferred: Tracked(deferred),
    sleep: Tracked(sleep),
    task_slab,
    injection_queue,
    cross_thread_wakes,
    wake_ctx: Arc::new(wake_ctx),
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
