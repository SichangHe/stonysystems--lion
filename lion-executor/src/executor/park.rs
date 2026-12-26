use crate::spec::log::*;
use crate::proof::log_steps::*;
use super::Executor;
use super::inv::*;
use crate::types::QueueSm;
use vstd::prelude::*;
use vstd::tokens::ValueToken;

verus! {

impl Executor {
  /// Sleeps until something happens, unless there is work. Logs the sleep, and then what came into
  /// the queue until the look that follows it, for example what the reactor woke. `earlier`: what was in the queue's
  /// log at some time before, and so is in the worker's log now.
  pub fn park(&mut self, earlier: Tracked<&QueueSm::logged>)
    requires
      old(self).inv(),
      earlier@.instance_id() == old(self).wake_ctx.ids().queue.sm,
    ensures
      final(self).inv(),
      final(self).event_interval == old(self).event_interval,
      final(self).log@.len() > old(self).log@.len(),
      is_park(final(self).log@[old(self).log@.len() as int]),
      grows_by(old(self).log@.push(final(self).log@[old(self).log@.len() as int]), final(self).log@, is_prep()),
      earlier@.element().is_prefix_of(queue_log(final(self).log@)),
      final(self).wake_ctx.ids() == old(self).wake_ctx.ids(),
      // One sleep: nothing else ends a sleep.
      final(self).sleep@@.n_over == old(self).sleep@@.n_over + 1,
  {
    self.flush_dropped_timers();
    // First say it, then look: whoever has work for this thread after the look ends the sleep.
    self.wake_ctx.will_sleep(Tracked(self.sleep.borrow_mut()));
    let locked = self.wake_ctx.queue().lock();
    let has_task = locked.len_before_sleep(Tracked(self.sleep.borrow_mut())) > 0;
    locked.unlock();
    let block_on_woken = self.wake_ctx.block_on_woken_before_sleep(has_task, Tracked(self.sleep.borrow_mut()));
    // If others have too much, this tick still has turns to steal it, or the next one has. After the call above: whoever adds a task after
    // this look wakes this worker.
    let sees_loot = !has_task && !block_on_woken && self.sees_loot();
    self.may_steal = sees_loot;
    let may_wait = !has_task && !block_on_woken && !sees_loot;
    self.park_action(may_wait);
    self.log_park_action();
    let ghost mid = *self;
    proof { state_after_quiet_event(*old(self), mid, mid.log@.last()); }
    let mut locked = self.wake_ctx.queue().lock();
    locked.look_after_sleep(
      Tracked(self.seen.borrow_mut()), Tracked(self.ids.borrow_mut()), Tracked(self.sleep.borrow_mut()), earlier);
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
