use crate::types::{Duration, PanicPayload, PollResult, Reactor, Sleep, SleepStage, SleepToken, TID, TaskView};
use crate::spec::log::*;
use super::Executor;
use vstd::prelude::*;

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

  /// Raw sleep in the reactor, which wakes tasks meanwhile. Takes only the reactor, no claims.
  /// Only for `park_action`.
  #[verifier::external_body]
  fn park_raw(reactor: &mut Reactor, timeout: Option<Duration>, sleep: Tracked<&SleepToken>)
    requires
      sleep@@.stage is Asleep,
  {
    reactor.flush_pending_deregister();
    reactor.park(timeout);
  }

  /// One sleep. The caller must log it, once it has seen who woke up.
  pub fn park_action(&mut self, require_timeout: bool)
    requires
      old(self).sleep@@.stage is Awake,
    ensures
      *final(self) == (Executor { sleep: final(self).sleep, reactor: final(self).reactor, ..*old(self) }),
      final(self).sleep@.id() == old(self).sleep@.id(),
      final(self).sleep@@ == (Sleep { stage: SleepStage::Asleep, ..old(self).sleep@@ }),
  {
    let timeout = if require_timeout {
      Some(Duration::from_millis(100))
    } else {
      Some(Duration::zero())
    };
    proof { self.sleep.borrow_mut().fall_asleep(); }
    Self::park_raw(&mut self.reactor, timeout, Tracked(self.sleep.borrow()));
  }

  #[verifier::external_body]
  pub fn reset_interrupt_action(&self) -> (was_interrupted: bool)
  {
    self.wake_ctx.interrupt.reset()
  }

  /// Before the executor goes away: drops the tasks, and empties the queue, which
  /// would otherwise keep them and `wake_ctx` alive. Nothing can fill it again.
  pub fn shut_down(&mut self)
    requires
      old(self).inv(),
  {
    // Dropped last: destructors of futures run user code, which may panic.
    let _tasks = self.task_slab.shut_down(
      &self.wake_ctx, Tracked(self.seen.borrow_mut()));
  }
}

} // end verus!
