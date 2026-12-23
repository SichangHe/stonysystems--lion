use crate::spec::log::*;
use crate::spec::fifo_queue::*;
use crate::proof::invariants::*;
use crate::proof::helpers::*;
use crate::proof::fifo_helpers::*;
use crate::types::WakeQueue;
use super::Executor;
use super::inv::*;
use vstd::prelude::*;
use vstd::tokens::{UniqueValueToken, ValueToken};

verus! {

impl Executor {
  pub fn park(&mut self)
    requires
      old(self).inv(),
    ensures
      final(self).inv(),
      final(self).log@.len() == old(self).log@.len() + 1,
      old(self).log@ =~= final(self).log@.subrange(0, old(self).log@.len() as int),
      is_park_at(final(self).log@, old(self).log@.len() as int),
  {
    let tracked here = self.task_slab.here();
    let has_deferred = self.wake_ctx.queue(WakeQueue::Deferred).len(Tracked(here)) > 0;
    // Also true if a task was spawned since `pop_injection`: its `wake` interrupts no park if
    // an earlier one set the flag already.
    let was_interrupted = self.reset_interrupt_action();
    self.take_cross_thread_wakes();
    let has_local_tasks = self.wake_ctx.queue(WakeQueue::Local).len(Tracked(here)) > 0;

    let block_on_woken = self.take_block_on_woken_action();
    let require_timeout = !was_interrupted && !block_on_woken && !has_deferred && !has_local_tasks;

    self.park_action(require_timeout);
    self.take_cross_thread_wakes();
    self.wake_ctx.queue(WakeQueue::Local).look(&self.task_slab, Tracked(self.local.borrow_mut()));
    self.log_park_action(Ghost(old(self).names(self.local@.value().since(old(self).local@.value()))));
    proof { inv_after_event(*old(self), *self, self.log@.last(), self.local@.value()); }
  }
}

} // end verus!
