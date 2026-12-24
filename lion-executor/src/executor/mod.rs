mod new;
mod tick;
mod next_task;
mod steal;
#[cfg(test)]
mod steal_tests;
mod park;
mod ext;
mod inv;

use crate::spec::log::Log;
use crate::types::queues::TaskPtr;
use crate::types::{IdLog, QueueSm, Reactor, SleepToken, WakeCtx, WorkerRef};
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
  /// The IDs of the tasks that `log` names as spawned.
  pub ids: Tracked<IdLog>,
  /// Makes every sleep end with a look at the queue and one `Park` in the log: see `inv`.
  pub sleep: Tracked<SleepToken>,
  pub wake_ctx: Arc<WakeCtx>,
  /// Which worker of the runtime this is. Its context is `wake_ctx`.
  pub me: WorkerRef,
  /// See `RuntimeBuilder::steal_limit`. 0: it never steals.
  pub steal_limit: usize,
  /// The last look before a sleep saw a task at another worker, and nothing was polled since. Only then it steals, and once: rule 4 of `crew.rs`. Nothing is
  /// proven of this.
  pub may_steal: bool,
  /// Chooses the worker from which it first tries to steal.
  pub random: u32,
  /// The tasks of a steal between its two holds. Empty otherwise, but keeps its memory.
  pub carried: Vec<TaskPtr>,
  pub reactor: Reactor,
  /// How many turns a tick has at most: see `RuntimeBuilder`.
  pub event_interval: usize,
  pub log: Ghost<Log>,
}

}
