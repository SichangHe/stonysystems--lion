use crate::spec::log::*;
use crate::proof::log_steps::*;
#[cfg(verus_keep_ghost)]
use crate::types::queues::joined_of;
use super::Executor;
use super::inv::*;
use vstd::prelude::*;
use vstd::tokens::{UniqueValueToken, ValueToken};

verus! {

impl Executor {
  /// Sleeps until something happens, unless there is work. Before a sleep it looks at the global
  /// queue once more. The last log entry is that of the sleep. It names all tasks that joined
  /// the local queue since the entry before, until the look that follows the sleep: those that
  /// the reactor woke in it, and any that joined before the sleep.
  pub fn park(&mut self)
    requires
      old(self).inv(),
    ensures
      final(self).inv(),
      final(self).same_numbers(*old(self)),
      final(self).log@.len() > old(self).log@.len(),
      grows_by(old(self).log@, final(self).log@.drop_last(), is_prep()),
      is_park(final(self).log@.last()),
      // One sleep: nothing else ends a sleep.
      final(self).sleep@@.n_over == old(self).sleep@@.n_over + 1,
  {
    let tracked here = self.task_slab.here();
    let has_local = self.wake_ctx.local().len(Tracked(here)) > 0;
    let was_interrupted = self.reset_interrupt_action();
    let mut is_idle = !was_interrupted && !has_local;
    if is_idle {
      // What arrives after this look interrupts the sleep.
      let is_empty = self.take_batch();
      let tracked here = self.task_slab.here();
      is_idle = is_empty && self.wake_ctx.local().len(Tracked(here)) == 0;
    }
    // After the look, which may set it.
    let block_on_woken = self.wake_ctx.take_block_on_woken();
    let ghost pre = *self;
    self.park_action(is_idle && !block_on_woken);
    self.wake_ctx.local()
      .look_after_sleep(
        &self.task_slab, Tracked(self.local.borrow_mut()), Tracked(self.ids.borrow_mut()), Tracked(self.sleep.borrow_mut()));
    self.log_park_action(Ghost(joined_of(self.local@.value().since(pre.local@.value()))));
    proof {
      inv_after_event(pre, *self, self.log@.last(), self.local@.value(), self.logged());
      assert(self.log@.drop_last() =~= pre.log@);
    }
  }
}

} // end verus!
