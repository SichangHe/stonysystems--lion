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
    let tracked here = self.task_slab.here();
    let has_deferred = self.wake_ctx.queue(WakeQueue::Deferred).len(Tracked(here)) > 0;
    let has_reactor_ready = self.wake_ctx.queue(WakeQueue::Reactor).len(Tracked(here)) > 0;
    // Also true if a task was spawned since `pop_injection`: its `wake` interrupts no park if
    // an earlier one set the flag already.
    let was_interrupted = self.reset_interrupt_action();
    self.take_cross_thread_wakes();
    let has_task_ready = self.wake_ctx.queue(WakeQueue::Task).len(Tracked(here)) > 0;
    let has_local_tasks = self.local_queue.len() > 0;

    let block_on_woken = self.take_block_on_woken_action();
    let require_timeout = !was_interrupted && !block_on_woken && !has_deferred && !has_reactor_ready && !has_task_ready && !has_local_tasks;

    self.park_action(require_timeout);
    proof { inv_after_event(*old(self), *self, self.log@.last(), old(self).queue()); }
    self.drain_reactor_ready_into_local();
    self.drain_task_ready_into_local();
  }
}

} // end verus!
