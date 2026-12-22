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
use crate::types::{GhostIdAllocator, Reactor, Task, TaskId, IdPair, TID};
use vstd::prelude::*;

verus! {

pub struct Executor {
  pub task_slab: TaskSlab,
  pub local_queue: VecDeque<TaskId>,
  pub injection_queue: MpscReceiver<Task>,
  pub reactor: Reactor,
  pub event_interval: usize,
  pub log: Ghost<Log>,
  // Ghost task IDs: live_map sends each live task's real ID to its ghost ID,
  // inv_map is its inverse, ids hands out fresh ghost IDs. The log
  // names tasks by ghost ID only.
  pub live_map: Ghost<Map<TID, nat>>,
  pub inv_map: Ghost<Map<nat, TID>>,
  pub ids: Tracked<GhostIdAllocator>,
  // Ghost spec queue for local_queue; see queue_ok.
  pub wq: Ghost<Seq<nat>>,
  pub n_dead: Ghost<nat>,
}

}
