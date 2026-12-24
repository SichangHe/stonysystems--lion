use lion_reactor::{InterruptHandle, Reactor as LionReactor};
use crate::config::RuntimeConfig;
use crate::proof::invariants::*;
use crate::spec::log::*;
use crate::types::{ExecutorTokens, LiveTasks, Reactor, WakeCtx};
use std::sync::Arc;
use super::Executor;
#[cfg(verus_keep_ghost)]
use crate::types::queues::joined_of;
use crate::types::TID;
use vstd::prelude::*;

verus! {

impl Executor {
  pub fn new(reactor: LionReactor, interrupt: InterruptHandle, config: RuntimeConfig) -> (result: Self)
    requires
      config.event_interval >= 1,
      config.look_interval >= 1,
      config.batch >= 1,
    ensures
      result.inv(),
      executor_inv(result.log@, result.look_interval as nat, result.event_interval as nat),
  {
    let (wake_ctx, receiver, Tracked(tokens)) = WakeCtx::new(interrupt);
    let tracked ExecutorTokens { here, turn, live, members, local, sleep, global, ids, live_ids } = tokens;
    let task_slab = LiveTasks::new(
      Tracked(here), Tracked(live), Tracked(members), Tracked(live_ids), Ghost(wake_ctx.ids()));
    let r = Executor {
      turn: Tracked(turn),
      local: Tracked(local),
      ids: Tracked(ids),
      sleep: Tracked(sleep),
      task_slab,
      receiver,
      global: Tracked(global),
      wake_ctx: Arc::new(wake_ctx),
      reactor: Reactor::new(reactor),
      event_interval: config.event_interval,
      look_interval: config.look_interval,
      batch: config.batch,
      turns_left: config.look_interval,
      log: Ghost(Seq::empty()),
    };
    proof {
      let q = r.local@.value().queue();
      assert(joined_of(q).map_values(|j: Joined| j.id) =~= r.queue());
      assert forall |id: TID| !#[trigger] r.live(r.local@.value(), id) by { }
    }
    r
  }
}

} // end verus!
