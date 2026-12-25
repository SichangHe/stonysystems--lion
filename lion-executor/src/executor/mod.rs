mod new;
mod tick;
mod next_task;
mod poll_task;
mod park;
mod ext;
mod inv;

use crate::spec::log::Log;
use crate::types::{IdLog, QueueSm, Reactor, SleepToken, WakeCtx};
use std::sync::Arc;
use vstd::prelude::*;
use vstd::thread::IsThread;

verus! {

pub struct Executor {
  /// Keeps the executor on its thread: that thread's wakes tell nobody.
  pub here: Tracked<IsThread>,
  /// The queue of `wake_ctx`, and its log, as the executor last saw them, and the task that it polls. Without this,
  /// nobody takes a task out.
  pub seen: Tracked<QueueSm::seen>,
  /// The IDs of the tasks that `log` names as spawned, and of those that are unfinished.
  pub ids: Tracked<IdLog>,
  /// Makes every sleep end with a look at the queue and one `Park` in the log: see `inv`.
  pub sleep: Tracked<SleepToken>,
  pub wake_ctx: Arc<WakeCtx>,
  pub reactor: Reactor,
  /// How many turns a tick has at most: see `RuntimeBuilder`.
  pub event_interval: usize,
  pub log: Ghost<Log>,
}

}
