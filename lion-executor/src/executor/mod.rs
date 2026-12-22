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
  // Ghost task IDs: live_map sends each live task's exec ID to its ghost ID,
  // inv_map is its inverse, ids hands out fresh ghost IDs. The log
  // names tasks by ghost ID only.
  pub live_map: Ghost<Map<TID, nat>>,
  pub inv_map: Ghost<Map<nat, TID>>,
  pub ids: Tracked<GhostIdAllocator>,
  // The spec's FIFO queue: the ghost ID each entry was enqueued under. Its first
  // n_skipped entries were already popped from local_queue and skipped because
  // their tasks had finished; the rest match local_queue one to one. See queue_ok.
  pub ghost_queue: Ghost<Seq<nat>>,
  pub n_skipped: Ghost<nat>,
}

}
