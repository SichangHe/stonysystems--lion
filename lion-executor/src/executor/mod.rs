mod new;
mod enter;
mod tick;
mod next_task;
mod poll_task;
mod park;
mod wake_deferred;
mod ext;
mod inv;

use crate::collections::MpscReceiver;
use crate::spec::log::Log;
use crate::types::{GhostIdAllocator, LiveTasks, NewTask, QueueSm, Reactor, SleepToken, TaskRef, TaskSet, WakeCtx, TID};
use std::sync::Arc;
use vstd::prelude::*;

verus! {

pub struct Executor {
  pub task_slab: LiveTasks,
  /// Lists the ticket of the task being polled.
  pub turn: Tracked<TaskSet>,
  /// The queues of `wake_ctx` as the executor last saw them. Without these, nobody takes a
  /// task out.
  pub local: Tracked<QueueSm::seen>,
  pub deferred: Tracked<QueueSm::seen>,
  /// Makes every sleep end with a look at the local queue and one `Park` in the log: see `inv`.
  pub sleep: Tracked<SleepToken>,
  pub injection_queue: MpscReceiver<NewTask>,
  pub cross_thread_wakes: MpscReceiver<TaskRef>,
  pub wake_ctx: Arc<WakeCtx>,
  pub reactor: Reactor,
  pub event_interval: usize,
  pub log: Ghost<Log>,
  /// Exec ID to ghost ID, for live tasks. The log names tasks by ghost ID, which
  /// is never reused; an exec ID is the task's address, which may be reused once
  /// no reference to the finished task is left.
  pub live_map: Ghost<Map<TID, TID>>,
  pub ids: Tracked<GhostIdAllocator>,
}

}
