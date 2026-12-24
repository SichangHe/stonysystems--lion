use crate::spec::log::*;
use crate::proof::log_steps::*;
use super::Executor;
use super::inv::*;
use vstd::prelude::*;
use vstd::tokens::ValueToken;

verus! {

impl Executor {
  /// Sleeps until something happens, unless there is work. Logs the sleep, and then what came into
  /// the queue until the look that follows it, for example what the reactor woke.
  pub fn park(&mut self)
    requires
      old(self).inv(),
    ensures
      final(self).inv(),
      final(self).event_interval == old(self).event_interval,
      final(self).log@.len() > old(self).log@.len(),
      is_park(final(self).log@[old(self).log@.len() as int]),
      grows_by(old(self).log@.push(final(self).log@[old(self).log@.len() as int]), final(self).log@, is_prep()),
      // One sleep: nothing else ends a sleep.
      final(self).sleep@@.n_over == old(self).sleep@@.n_over + 1,
  {
    let was_interrupted = self.reset_interrupt_action();
    // A task that joins after this look interrupts the sleep.
    let locked = self.wake_ctx.queue().lock();
    let has_task = locked.len() > 0;
    locked.unlock();
    let block_on_woken = self.wake_ctx.take_block_on_woken();
    self.park_action(!was_interrupted && !has_task && !block_on_woken);
    self.log_park_action();
    let ghost mid = *self;
    proof { state_after_quiet_event(*old(self), mid, mid.log@.last()); }
    let mut locked = self.wake_ctx.queue().lock();
    locked.look_after_sleep(
      &self.task_slab, Tracked(self.seen.borrow_mut()), Tracked(self.ids.borrow_mut()), Tracked(self.sleep.borrow_mut()));
    locked.unlock();
    self.log = Ghost(with_news(self.log@, self.seen@.value().news(mid.seen@.value())));
    proof {
      state_after_look(mid, *self);
      let n = old(self).log@.len() as int;
      assert(mid.log@ == self.log@.subrange(0, n + 1));
      assert(self.log@[n] == mid.log@[n]);
    }
  }
}

} // end verus!
