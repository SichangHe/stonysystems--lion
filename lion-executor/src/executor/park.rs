use crate::spec::log::*;
use crate::spec::fifo_queue::*;
use crate::proof::invariants::*;
use crate::proof::helpers::*;
use crate::proof::fifo_helpers::*;
use crate::types::WakeQueue;
use super::Executor;
use super::inv::*;
use vstd::prelude::*;

verus! {

impl Executor {
  pub fn park(&mut self)
    requires
      old(self).inv(),
    ensures
      final(self).inv(),
      final(self).log@.len() == old(self).log@.len() + 3,
      old(self).log@ =~= final(self).log@.subrange(0, old(self).log@.len() as int),
      is_park_at(final(self).log@, old(self).log@.len() as int),
      is_drain_reactor_wake_at(final(self).log@, (old(self).log@.len() + 1) as int),
      is_drain_task_wake_at(final(self).log@, (old(self).log@.len() + 2) as int),
  {
    let has_deferred = self.n_woken(WakeQueue::Deferred) > 0;
    let has_reactor_ready = self.n_woken(WakeQueue::Reactor) > 0;
    // True if a task was spawned or woken by another thread since the last reset. Those push,
    // then interrupt. An interrupt before this reset keeps us from sleeping, a later one ends
    // the park. The drain after the park, or the next `pop_injection`, then finds the task.
    let was_interrupted = self.reset_interrupt_action();
    let has_task_ready = self.n_woken(WakeQueue::Task) > 0;
    let has_local_tasks = self.local_queue.len() > 0;

    let block_on_woken = self.take_block_on_woken_action();
    let require_timeout = !was_interrupted && !block_on_woken && !has_deferred && !has_reactor_ready && !has_task_ready && !has_local_tasks;

    self.park_action(require_timeout);
    proof { inv_after_event(*old(self), *self, self.log@.last(), old(self).queue()); }
    self.drain_reactor_ready_into_local();
    // Look at what other threads woke even without an interrupt. A thread may be stopped after
    // its push and before its interrupt. Its task counts as woken then, so that a timer or io
    // that fires in the park adds nothing, and only this look finds it.
    self.drain_task_ready_into_local(true);
  }
}

} // end verus!
