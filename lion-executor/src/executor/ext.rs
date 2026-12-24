use crate::types::{Duration, PanicPayload, PollResult, Reactor, Sleep, SleepStage, SleepToken, TID, TaskView};
use crate::spec::log::*;
use super::Executor;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

// Ghost-log action macro: every expansion appends exactly the given event to the
// log and leaves every other Executor field unchanged. Verified, not trusted: what
// remains to audit is that each event says what the code around it did.
//
// macro_rules! cannot live inside verus! (proc macro), so each expansion emits
// its own `verus! { impl Executor { .. } }` block; the event is captured as raw
// token trees because verus spec syntax (`@` etc.) is not plain rust expr.
macro_rules! executor_log_action {
  ($(#[$attr:meta])* $vis:vis fn $name:ident(&mut self $(, $arg:ident: $ty:ty)* $(,)?) => $($event:tt)*) => {
    verus! {
      impl Executor {
        $(#[$attr])*
        $vis fn $name(&mut self $(, $arg: $ty)*)
          ensures
            final(self).log@ == old(self).log@.push($($event)*),
            *final(self) == (Executor { log: final(self).log, ..*old(self) }),
        {
          self.log = Ghost(self.log@.push($($event)*));
        }
      }
    }
  };
}

executor_log_action! {
  pub fn tick_begin_action(&mut self) =>
    ExecutorEvent::Inbound(InboundCall::Tick { result: None })
}

executor_log_action! {
  pub fn tick_end_action(&mut self) =>
    ExecutorEvent::Inbound(InboundCall::Tick { result: Some(()) })
}

executor_log_action! {
  pub(super) fn log_poll_task_action(&mut self, id: Ghost<TID>, consumed: Ghost<nat>, result: &PollResult<()>) =>
    ExecutorEvent::Outbound(OutboundCall::PollTask {
      task_id: id@,
      task: Some(TaskView { id: id@ }),
      result: *result,
      consumed: consumed@,
    })
}

executor_log_action! {
  pub(super) fn log_park_action(&mut self) =>
    ExecutorEvent::Outbound(OutboundCall::Park)
}

executor_log_action! {
  pub(super) fn found_empty_action(&mut self) =>
    ExecutorEvent::Queue(QueueEvent::FoundEmpty)
}

verus! {

impl Executor {
  /// Continues a panic caught in a future. Whoever catches it may use or drop the runtime,
  /// so the executor must be intact.
  #[verifier::external_body]
  pub(super) fn continue_panic(&self, payload: PanicPayload)
    requires
      self.inv(),
    ensures
      false,
  {
    payload.resume()
  }

  /// Before the last look for work, not after it: dropping a timer drops its waker, which may be
  /// the last thing that wakes a task. That comes from this thread, so it ends no sleep.
  #[verifier::external_body]
  pub(super) fn flush_dropped_timers(&mut self)
    ensures
      *final(self) == (Executor { reactor: final(self).reactor, ..*old(self) }),
  {
    self.reactor.flush_pending_deregister();
  }

  /// Raw sleep in the reactor, which wakes tasks meanwhile. Takes only the reactor, no claims.
  /// `wait`: until something happens, or 100 ms pass. Only for `park_action`. No code of the
  /// user runs between `flush_dropped_timers` and this, so no dropped timer is left.
  /// `queue`: that of this worker. Nothing proves that `reactor` is the one of this worker.
  #[verifier::external_body]
  fn park_raw(reactor: &mut Reactor, wait: bool, Ghost(queue): Ghost<InstanceId>, Tracked(sleep): Tracked<&mut SleepToken>)
    requires
      old(sleep).id() == queue,
      old(sleep)@.stage matches SleepStage::Asleep { may_wait } && may_wait == wait,
    ensures
      final(sleep).id() == old(sleep).id(),
      final(sleep)@ == (Sleep { stage: SleepStage::Asleep { may_wait: false }, ..old(sleep)@ }),
  {
    let timeout = if wait { Duration::from_millis(100) } else { Duration::zero() };
    reactor.park(Some(timeout));
  }

  /// One sleep. The caller must log it, once it has seen who woke up.
  pub fn park_action(&mut self, wait: bool)
    requires
      old(self).sleep@.id() == old(self).wake_ctx.ids().queue.sm,
      old(self).sleep@@.stage is AboutToSleep,
      wait ==> old(self).sleep@@.stage.found_nothing(),
    ensures
      *final(self) == (Executor { sleep: final(self).sleep, reactor: final(self).reactor, ..*old(self) }),
      final(self).sleep@.id() == old(self).sleep@.id(),
      final(self).sleep@@ == (Sleep { stage: SleepStage::Asleep { may_wait: false }, ..old(self).sleep@@ }),
  {
    proof { self.sleep.borrow_mut().fall_asleep(wait); }
    if wait {
      Self::park_raw(&mut self.reactor, true, Ghost(self.wake_ctx.ids().queue.sm), Tracked(self.sleep.borrow_mut()));
      self.wake_ctx.awake(Tracked(self.sleep.borrow()));
    } else {
      self.wake_ctx.awake(Tracked(self.sleep.borrow()));
      Self::park_raw(&mut self.reactor, false, Ghost(self.wake_ctx.ids().queue.sm), Tracked(self.sleep.borrow_mut()));
    }
  }

  /// Before the executor goes away: drops the tasks, and empties the queue, which
  /// would otherwise keep them and `wake_ctx` alive. Nothing can fill it again.
  pub fn shut_down(&mut self)
    requires
      old(self).inv(),
  {
    // Dropped last: destructors of futures run user code, which may panic.
    let _tasks = self.live_tasks.shut_down(
      &self.wake_ctx, Tracked(self.seen.borrow_mut()));
  }
}

} // end verus!
