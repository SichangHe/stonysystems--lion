use crate::tls;
use crate::types::{Duration, NewTask, PanicPayload, PollResult, TaskKey, TaskView, TID, WakeQueue};
use crate::spec::log::*;
use crate::proof::invariants::*;
use crate::spec::fifo_queue::*;
use super::Executor;
use lion_reactor::InterruptHandle;
use super::inv::*;
use vstd::prelude::*;

// Ghost-log action macro: the ONE definition of the "ghost-log shape" trusted
// on the executor side. Every expansion is an external_body method whose whole
// contract is (a) append exactly the given event to the log and (b) leave every
// other Executor field (local_queue, and those in same_tasks) unchanged.
// Auditing the frame clauses of all log actions reduces to auditing
// this macro body once.
//
// macro_rules! cannot live inside verus! (proc macro), so each expansion emits
// its own `verus! { impl Executor { .. } }` block; the event is captured as raw
// token trees because verus spec syntax (`@` etc.) is not plain rust expr.
macro_rules! executor_log_action {
  ($(#[$attr:meta])* $vis:vis fn $name:ident(&mut self $(, $arg:ident: $ty:ty)* $(,)?) => $($event:tt)*) => {
    verus! {
      impl Executor {
        $(#[$attr])*
        #[verifier::external_body]
        $vis fn $name(&mut self $(, $arg: $ty)*)
          ensures
            final(self).log@ == old(self).log@.push($($event)*),
            final(self).local_queue == old(self).local_queue,
            final(self).same_tasks(*old(self)),
        { }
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

// Ghost-log shape trust only: appends the PollTask event recording what the
// verified layer observed; touches nothing else.
executor_log_action! {
  pub(super) fn log_poll_task_action(&mut self, id: Ghost<TID>, consumed: Ghost<nat>, result: &PollResult<()>) =>
    ExecutorEvent::Outbound(OutboundCall::PollTask {
      task_id: id@,
      task: Some(TaskView { id: id@ }),
      result: *result,
      consumed: consumed@,
    })
}

// Ghost-log shape trust only: appends the PopInjection event recording
// exactly what the verified layer decided (accepted task or None).
executor_log_action! {
  fn log_pop_injection_action(&mut self, task: Ghost<Option<TaskView>>) =>
    ExecutorEvent::Outbound(OutboundCall::PopInjection {
      task: task@
    })
}

// Ghost-log shape trust only: append one Drain event recording exactly the
// ids the verified layer kept.
executor_log_action! {
  fn log_drain_task_wake_action(&mut self, ids: Ghost<Seq<TID>>) =>
    ExecutorEvent::Outbound(OutboundCall::Drain {
      source: DrainSource::TaskWake,
      task_ids: ids@,
    })
}

executor_log_action! {
  fn log_drain_reactor_wake_action(&mut self, ids: Ghost<Seq<TID>>) =>
    ExecutorEvent::Outbound(OutboundCall::Drain {
      source: DrainSource::ReactorWake,
      task_ids: ids@,
    })
}

executor_log_action! {
  fn log_drain_deferred_action(&mut self, ids: Ghost<Seq<TID>>) =>
    ExecutorEvent::Outbound(OutboundCall::Drain {
      source: DrainSource::Deferred,
      task_ids: ids@,
    })
}

/// A waker may panic inside the park. The drain after it, which the interrupt asked for, is then
/// skipped, so the next park has to see the interrupt again.
struct InterruptAgainOnPanic<'a>(&'a InterruptHandle);

impl Drop for InterruptAgainOnPanic<'_> {
  fn drop(&mut self) {
    if std::thread::panicking() {
      self.0.wake();
    }
  }
}

verus! {

impl Executor {
  // Raw channel pop. Takes only the receiver — no executor access, no ghost
  // effects, no semantic claims about what comes out of the mpsc.
  #[verifier::external_body]
  fn try_recv_raw(rx: &crate::collections::MpscReceiver<NewTask>) -> Option<NewTask>
  {
    rx.try_recv()
  }

  /// Pops one task from the injection channel; if accepted, stores it under a
  /// fresh ghost ID and queues it. A task made for another executor is dropped and logged
  /// as an empty pop. That branch is dead today: `spawn` uses this executor's context.
  pub fn pop_injection_action(&mut self) -> (accepted: bool)
    requires
      old(self).inv(),
    ensures
      final(self).inv(),
      !tid_was_injected_before(old(self).log@, old(self).log@.len() as int, old(self).ids@.next()),
      final(self).log@ == old(self).log@.push(
        ExecutorEvent::Outbound(OutboundCall::PopInjection {
          task: if accepted { Some(TaskView { id: old(self).ids@.next() }) } else { None }
        })
      ),
      final(self).queue() == if accepted { old(self).queue().push(old(self).ids@.next()) } else { old(self).queue() },
      accepted ==> has_live_entry(final(self).log@, final(self).log@.len() as int),
  {
    if let Some(new) = Self::try_recv_raw(&self.injection_queue) {
      if let Some(turn) = self.task_slab.insert(new, &self.wake_ctx, &mut self.local_queue) {
        let ghost r = turn@;
        let ghost id = self.ids@.next();
        self.log_pop_injection_action(Ghost(Some(TaskView { id })));
        self.local_queue.push_back(turn, &self.task_slab);
        self.live_map = Ghost(self.live_map@.insert(r, id));
        proof {
          self.ids.borrow_mut().take();
          inv_after_injection(*old(self), *self, r);
          live_unfinished(*self, self.queue(), r);
          assert(self.queue().last() == id);
        }
        return true;
      }
    }
    self.log_pop_injection_action(Ghost(None));
    proof { inv_after_event(*old(self), *self, self.log@.last(), old(self).queue()); }
    false
  }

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

  #[verifier::external_body]
  pub fn park_action(&mut self, require_timeout: bool)
    ensures
      final(self).log@ == old(self).log@.push(
        ExecutorEvent::Outbound(OutboundCall::Park)
      ),
      final(self).local_queue == old(self).local_queue,
      final(self).same_tasks(*old(self)),
  {
    let timeout = if require_timeout {
      Some(Duration::from_millis(100))
    } else {
      Some(Duration::zero())
    };
    let _again = InterruptAgainOnPanic(&self.wake_ctx.interrupt);
    self.reactor.flush_pending_deregister();
    self.reactor.park(timeout);
  }

  #[verifier::external_body]
  pub fn reset_interrupt_action(&self) -> (was_interrupted: bool)
  {
    self.wake_ctx.interrupt.reset()
  }

  #[verifier::external_body]
  pub fn take_block_on_woken_action(&self) -> (ret: bool)
  {
    tls::take_block_on_woken()
  }

  /// How many tasks wait in one of the wake queues of this thread.
  pub(super) fn n_woken(&self, queue: WakeQueue) -> usize
    requires
      self.task_slab.wf(),
      self.task_slab.ids() == self.wake_ctx.ids(),
      !queue.is_remote(),
  {
    let tracked here = self.task_slab.here();
    self.wake_ctx.queue(queue).len(Tracked(here))
  }

  /// Moves the tasks that other threads woke into the local queue, which has `before` more than
  /// the log says. Returns the ghost IDs that all these name now.
  fn drain_remote(&mut self, Ghost(before): Ghost<Seq<TID>>) -> (kept: Ghost<Seq<TID>>)
    requires
      old(self).inv_with(old(self).queue() + before),
      old(self).local_queue.no_turn(),
    ensures
      final(self).log == old(self).log,
      final(self).same_tasks(*old(self)),
      final(self).inv_with(old(self).queue() + kept@),
      final(self).local_queue.no_turn(),
      final(self).local_queue@.len() + before.len() == old(self).local_queue@.len() + kept@.len(),
  {
    let Ghost(taken) = self.local_queue.take_shared(self.wake_ctx.remote(), &self.task_slab);
    let ghost ids = taken.map_values(|r: TaskKey| self.live_map@[r]);
    proof {
      let queue = old(self).queue() + before;
      assert forall |i: int| 0 <= i < taken.len() implies
        tid_was_injected_before(self.log@, self.log@.len() as int, #[trigger] ids[i]) by {
        assert(self.task_slab@.contains(taken[i]));
        live_unfinished(*old(self), queue, taken[i]);
      }
      assert(self.queue_ok(queue + ids));
      assert(old(self).queue() + (before + ids) =~= queue + ids);
    }
    Ghost(before + ids)
  }

  /// Moves the woken tasks into the local queue. Returns the ghost IDs they name now.
  fn drain(&mut self, queue: WakeQueue) -> (kept: Ghost<Seq<TID>>)
    requires
      old(self).inv(),
      !queue.is_remote(),
    ensures
      final(self).log == old(self).log,
      final(self).same_tasks(*old(self)),
      final(self).inv_with(old(self).queue() + kept@),
      final(self).local_queue.no_turn(),
      final(self).local_queue@.len() == old(self).local_queue@.len() + kept@.len(),
  {
    let ghost mut kept: Seq<TID> = Seq::empty();
    proof { assert(old(self).queue() + kept =~= old(self).queue()); }
    let n = self.n_woken(queue);
    for _ in 0..n
      invariant
        old(self).inv(),
        !queue.is_remote(),
        self.log == old(self).log,
        self.same_tasks(*old(self)),
        self.inv_with(old(self).queue() + kept),
        self.local_queue.no_turn(),
        self.local_queue@.len() == old(self).local_queue@.len() + kept.len(),
    {
      let Some(Ghost(r)) = self.local_queue.take_woken(self.wake_ctx.queue(queue), &self.task_slab) else { break; };
      proof {
        let id = self.live_map@[r];
        live_unfinished(*old(self), old(self).queue(), r);
        let queue = old(self).queue() + kept;
        kept = kept.push(id);
        assert(self.queue_ok(queue.push(id)));
        assert(old(self).queue() + kept == queue.push(id));
      }
    }
    Ghost(kept)
  }

  /// With `look_remote`, also takes what other threads woke.
  pub fn drain_task_ready_into_local(&mut self, look_remote: bool)
    requires
      old(self).inv(),
    ensures
      final(self).drained(*old(self), DrainSource::TaskWake),
  {
    let kept = self.drain(WakeQueue::Task);
    let kept = if look_remote { self.drain_remote(kept) } else { kept };
    let ghost pre = *self;
    self.log_drain_task_wake_action(kept);
    proof { inv_after_event(pre, *self, self.log@.last(), old(self).queue() + kept@); }
  }

  pub fn drain_reactor_ready_into_local(&mut self)
    requires
      old(self).inv(),
    ensures
      final(self).drained(*old(self), DrainSource::ReactorWake),
  {
    let kept = self.drain(WakeQueue::Reactor);
    let ghost pre = *self;
    self.log_drain_reactor_wake_action(kept);
    proof { inv_after_event(pre, *self, self.log@.last(), old(self).queue() + kept@); }
  }

  pub fn drain_deferred_into_local(&mut self)
    requires
      old(self).inv(),
    ensures
      final(self).drained(*old(self), DrainSource::Deferred),
  {
    let kept = self.drain(WakeQueue::Deferred);
    let ghost pre = *self;
    self.log_drain_deferred_action(kept);
    proof { inv_after_event(pre, *self, self.log@.last(), old(self).queue() + kept@); }
  }

  /// Before the executor goes away: drops the tasks, and empties the wake queues, which would
  /// otherwise keep them and `wake_ctx` alive. No wake can fill them again.
  pub fn shut_down(&mut self)
    requires
      old(self).inv(),
  {
    // Dropped last: destructors of futures run user code, which may panic.
    let _tasks = self.task_slab.shut_down(&self.wake_ctx);
  }
}

} // end verus!
