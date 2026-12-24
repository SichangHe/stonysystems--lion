use lion_reactor::Reactor as LionReactor;
use crate::config::RuntimeConfig;
use crate::proof::invariants::*;
use crate::spec::log::*;
use crate::types::{ExecutorTokens, Reactor, Seat};
use super::Executor;
use crate::types::TID;
use vstd::prelude::*;
use vstd::thread::thread_id;

verus! {

impl Executor {
  /// To be called on the thread that is to run it.
  pub fn new(reactor: LionReactor, seat: Seat, config: RuntimeConfig) -> (result: Self)
    requires
      config.event_interval >= 1,
    ensures
      result.inv(),
      executor_inv(result.log@, result.event_interval as nat),
  {
    let (me, wake_ctx, Tracked(tokens)) = seat.into_parts();
    let (_, Tracked(here)) = thread_id();
    let tracked ExecutorTokens { seen, sleep, ids } = tokens;
    let random = (me.worker() as u32 + 1).wrapping_mul(0x9e37_79b9);
    let mut carried = Vec::new();
    // More than that is rare: then it grows, while the lock of a queue is held.
    if me.n_workers() > 1 { carried.reserve(if config.steal_limit < 1024 { config.steal_limit } else { 1024 }); }
    let r = Executor {
      here: Tracked(here),
      seen: Tracked(seen),
      ids: Tracked(ids),
      sleep: Tracked(sleep),
      wake_ctx,
      me,
      steal_limit: config.steal_limit,
      random,
      carried,
      reactor: Reactor::new(reactor),
      event_interval: config.event_interval,
      log: Ghost(Seq::empty()),
    };
    r
  }
}

} // end verus!
