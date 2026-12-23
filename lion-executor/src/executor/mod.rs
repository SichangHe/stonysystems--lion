mod new;
mod tick;
mod next_task;
mod poll_task;
mod park;
mod wake_deferred;
mod ext;
mod inv;

use crate::collections::MpscReceiver;
use crate::spec::log::Log;
use crate::types::{GhostIdAllocator, LiveTasks, LocalQueue, NewTask, Reactor, TaskKey, WakeCtx, TID};
use std::sync::Arc;
use vstd::prelude::*;

verus! {

pub struct Executor {
  pub task_slab: LiveTasks,
  pub local_queue: LocalQueue,
  pub injection_queue: MpscReceiver<NewTask>,
  pub wake_ctx: Arc<WakeCtx>,
  pub reactor: Reactor,
  pub event_interval: usize,
  pub log: Ghost<Log>,
  /// Exec ID to ghost ID, for live tasks. The log names tasks by ghost ID, a
  /// number that counts up; an exec ID is the task's `TaskKey`.
  pub live_map: Ghost<Map<TaskKey, TID>>,
  pub ids: Tracked<GhostIdAllocator>,
}

}
