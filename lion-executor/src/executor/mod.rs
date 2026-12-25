mod new;
mod enter;
mod tick;
mod next_task;
mod poll_task;
mod park;
mod wake_deferred;
mod ext;
mod inv;

use crate::collections::{VecDeque, MpscReceiver, TaskSlab};
use crate::spec::log::Log;
use crate::types::{GhostIdAllocator, Reactor, Task, TaskId, TID};
use vstd::prelude::*;

verus! {

pub struct Executor {
  pub task_slab: TaskSlab,
  pub local_queue: VecDeque<TaskId>,
  pub injection_queue: MpscReceiver<Task>,
  pub reactor: Reactor,
  pub event_interval: usize,
  pub log: Ghost<Log>,
  /// Exec ID to ghost ID, for live tasks. The log names tasks by ghost ID, which
  /// is never reused; an exec ID may be reused once its task has finished.
  pub live_map: Ghost<Map<TID, TID>>,
  pub ids: Tracked<GhostIdAllocator>,
}

}
