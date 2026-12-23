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
  /// Sleeps until something happens. The next log entry is that of the sleep. It names all tasks that
  /// joined the local queue since the entry before, until the look that follows the sleep: those that
  /// the reactor woke in it, and any that joined before the sleep. Those that other threads woke
  /// too, but the contract cannot say so, as nothing is claimed of their channel.
  pub fn park(&mut self)
    requires
      old(self).inv(),
    ensures
      final(self).inv(),
      final(self).log@ == old(self).log@.push(ExecutorEvent::Outbound(OutboundCall::Park {
        joined: old(self).names(final(self).local@.value().since(old(self).local@.value())),
      })),
      final(self).local@.value().extends(old(self).local@.value()),
      // One sleep, and `local` is what `look_after_sleep` saw: nothing else ends a sleep.
      final(self).sleep@@.n_over == old(self).sleep@@.n_over + 1,
      old(self).log@ =~= final(self).log@.subrange(0, old(self).log@.len() as int),
      is_park_at(final(self).log@, old(self).log@.len() as int),
  {
    let tracked here = self.task_slab.here();
    let has_deferred = self.wake_ctx.queue(WakeQueue::Deferred).len(Tracked(here)) > 0;
    // Also true if a task was spawned since `pop_injection`: its `wake` interrupts no park if
    // an earlier one set the flag already.
    let was_interrupted = self.reset_interrupt_action();
    self.take_cross_thread_wakes();
    let tracked here = self.task_slab.here();
    let has_local_tasks = self.wake_ctx.queue(WakeQueue::Local).len(Tracked(here)) > 0;

    let block_on_woken = self.take_block_on_woken_action();
    let require_timeout = !was_interrupted && !block_on_woken && !has_deferred && !has_local_tasks;

    self.park_action(require_timeout);
    self.take_cross_thread_wakes();
    self.wake_ctx.queue(WakeQueue::Local)
      .look_after_sleep(&self.task_slab, Tracked(self.local.borrow_mut()), Tracked(self.sleep.borrow_mut()));
    self.log_park_action(Ghost(old(self).names(self.local@.value().since(old(self).local@.value()))));
    proof { inv_after_event(*old(self), *self, self.log@.last(), self.local@.value()); }
  }
}

} // end verus!
