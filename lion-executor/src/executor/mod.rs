mod new;
mod enter;
mod tick;
mod next_task;
mod poll_task;
mod park;
mod ext;
mod inv;

use crate::spec::log::Log;
use crate::types::{GlobalReceiver, GlobalView, IdLog, LiveTasks, QueueSm, Reactor, SleepToken, TaskSet, WakeCtx};
use std::sync::Arc;
use vstd::prelude::*;

verus! {

pub struct Executor {
  pub task_slab: LiveTasks,
  /// Lists the ticket of the task being polled.
  pub turn: Tracked<TaskSet>,
  /// The queue of `wake_ctx` as the executor last saw it. Without this, nobody takes a task out.
  pub local: Tracked<QueueSm::seen>,
  /// The IDs of the tasks that `log` names as spawned.
  pub ids: Tracked<IdLog>,
  /// Makes every sleep end with a look at the local queue and one `Park` in the log: see `inv`.
  pub sleep: Tracked<SleepToken>,
  /// The global queue: tasks that other threads spawned or woke, and those that yielded.
  pub receiver: GlobalReceiver,
  /// Its log, up to the executor's last look.
  pub global: Tracked<GlobalView>,
  pub wake_ctx: Arc<WakeCtx>,
  pub reactor: Reactor,
  /// See `RuntimeBuilder` for these three.
  pub event_interval: usize,
  pub look_interval: usize,
  pub batch: usize,
  /// The turns until the next that looks at the global queue before the local one.
  pub turns_left: usize,
  pub log: Ghost<Log>,
}

}
