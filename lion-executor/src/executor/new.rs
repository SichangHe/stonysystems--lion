use lion_reactor::{InterruptHandle, Reactor as LionReactor};
use crate::config::RuntimeConfig;
use crate::proof::invariants::*;
use crate::spec::log::*;
use crate::types::{ExecutorTokens, LiveTasks, Reactor, WakeCtx};
use std::sync::Arc;
use super::Executor;
#[cfg(verus_keep_ghost)]
use crate::types::queue_state::joined_of;
use crate::types::TID;
use vstd::prelude::*;

verus! {

impl Executor {
  pub fn new(reactor: LionReactor, interrupt: InterruptHandle, config: RuntimeConfig) -> (result: Self)
    requires
      config.event_interval >= 1,
    ensures
      result.inv(),
      executor_inv(result.log@, result.event_interval as nat),
  {
    let (wake_ctx, Tracked(tokens)) = WakeCtx::new(interrupt);
    let tracked ExecutorTokens { here, turn, live, members, seen, sleep, ids, live_ids } = tokens;
    let live_tasks = LiveTasks::new(
      Tracked(here), Tracked(live), Tracked(members), Tracked(live_ids), Ghost(wake_ctx.ids()));
    let r = Executor {
      turn: Tracked(turn),
      seen: Tracked(seen),
      ids: Tracked(ids),
      sleep: Tracked(sleep),
      live_tasks,
      wake_ctx: Arc::new(wake_ctx),
      reactor: Reactor::new(reactor),
      event_interval: config.event_interval,
      log: Ghost(Seq::empty()),
    };
    proof {
      let q = r.seen@.value().queue;
      assert(joined_of(q).map_values(|j: Joined| j.id) =~= r.queue());
      assert forall |id: TID| !#[trigger] r.live(id) by { }
    }
    r
  }
}

} // end verus!
