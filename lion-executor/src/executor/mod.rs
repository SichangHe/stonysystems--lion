mod new;
mod enter;
mod tick;
mod next_task;
mod poll_task;
mod park;
mod wake_deferred;
mod ext;

use crate::collections::{VecDeque, MpscReceiver, TaskSlab, TidLedger};
use crate::spec::log::Log;
use crate::types::{Reactor, Task, TaskId, TID};
use vstd::prelude::*;

verus! {

pub struct Executor {
  pub task_slab: TaskSlab,
  pub local_queue: VecDeque<TaskId>,
  pub injection_queue: MpscReceiver<Task>,
  pub reactor: Reactor,
  pub event_interval: usize,
  pub log: Ghost<Log>,
  pub ledger: TidLedger,
  // Ghost task IDs (not yet used by any proof): the live map sends each
  // live task's real ID to its ghost ID; next_ghost is the next unused ghost ID.
  pub live_map: Ghost<Map<TID, nat>>,
  pub next_ghost: Ghost<nat>,
}

}
