mod new;
mod tick;
mod next_task;
mod poll_task;
mod park;
mod ext;
mod inv;

use crate::spec::log::Log;
use crate::types::{IdLog, LiveTasks, QueueSm, Reactor, SleepToken, TaskSet, WakeCtx};
use std::sync::Arc;
use vstd::prelude::*;

verus! {

pub struct Executor {
  pub live_tasks: LiveTasks,
  /// Lists the ticket of the task being polled.
  pub turn: Tracked<TaskSet>,
  /// The queue of `wake_ctx`, and its log, as the executor last saw them. Without this, nobody takes a
  /// task out.
  pub seen: Tracked<QueueSm::seen>,
  /// The IDs of the tasks that `log` names as spawned.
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
