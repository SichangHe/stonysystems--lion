use std::task::Context;
use crate::tls;
use crate::types::{create_waker, Duration, Instant, PollResult, Task, TaskId, IdPair, TID, TaskView, WakeSource};
use crate::spec::log::*;
use crate::proof::invariants::*;
use crate::spec::fifo_queue::*;
use super::Executor;
use super::inv::*;
use super::poll_task::clear_task_notified;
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
//
// The local_queue frame clause uses `==` where the handwritten originals used
// `=~=`: the `=~=` punct loses token jointness through macro_rules transcription
// and the plain-cargo builtin_macros parser (vstd rev db81a74) rejects it
// ("expected an expression" at `~`). As an ASSUMED external_body postcondition
// the two are logically equivalent for Seq (`==` gives `=~=` by congruence;
// `=~=` gives `==` by the extensionality axiom), and `==` is the direct form.
macro_rules! executor_log_action {
  ($(#[$attr:meta])* $vis:vis fn $name:ident(&mut self $(, $arg:ident: $ty:ty)* $(,)?) => $($event:tt)*) => {
    verus! {
      impl Executor {
        $(#[$attr])*
        #[verifier::external_body]
        $vis fn $name(&mut self $(, $arg: $ty)*)
          ensures
            final(self).log@ == old(self).log@.push($($event)*),
            final(self).local_queue@ == old(self).local_queue@,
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
  fn log_poll_task_action(&mut self, id: Ghost<TID>, consumed: Ghost<nat>, task: &Option<Task>, result: &PollResult<()>) =>
    ExecutorEvent::Outbound(OutboundCall::PollTask {
      task_id: id@,
      task: match *task { Some(t) => Some(TaskView { id: id@ }), None => None },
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

verus! {

impl Executor {
  // Runs the user future. This free function takes NO executor reference —
  // that the executor state is untouched during a user poll is now a fact of
  // the type system, not a trusted claim. Residual trust: user wake/spawn
  // effects route through TLS (consumed by the drain path), and the returned
  // pair has the shape below.
  #[verifier::external_body]
  fn poll_future_raw(task_id: TaskId, task: Option<Task>)
    -> (ret: (PollResult<()>, Option<Task>))
    ensures
      task.is_some() ==> ret.1.is_some(),
      task.is_some() ==> (ret.0 == PollResult::<()>::Ready(()) || ret.0 == PollResult::<()>::Pending),
      task.is_none() ==> ret.0 == PollResult::<()>::Pending && ret.1.is_none(),
  {
    match task {
      Some(mut t) => {
        tls::set_current_task(task_id);
        let waker = create_waker(task_id, WakeSource::Task, false);
        let mut context = Context::from_waker(&waker);
        let poll_result = PollResult::from(t.poll(&mut context));
        tls::clear_current_task();
        (poll_result, Some(t))
      }
      None => {
        (PollResult::Pending, None)
      }
    }
  }

  // The old poll_task_action contract, now ASSEMBLED from the two pieces
  // above inside verified code (poll without executor access, then log).
  pub fn poll_task_action(&mut self, pair: IdPair, consumed: Ghost<nat>, task: Option<Task>)
    -> (ret: (PollResult<()>, Option<Task>))
    ensures final(self).log@ == old(self).log@.push(
      ExecutorEvent::Outbound(OutboundCall::PollTask {
        task_id: pair.ghost_id@,
        task: match ret.1 { Some(t) => Some(TaskView { id: pair.ghost_id@ }), None => None },
        result: ret.0,
        consumed: consumed@,
      })
    ),
    final(self).local_queue@ =~= old(self).local_queue@,
    final(self).same_tasks(*old(self)),
    task.is_some() ==> ret.1.is_some(),
    task.is_some() ==> (ret.0 == PollResult::<()>::Ready(()) || ret.0 == PollResult::<()>::Pending),
    task.is_none() ==> ret.0 == PollResult::<()>::Pending && ret.1.is_none(),
  {
    let has_task = task.is_some();
    let (result, task_back) = Self::poll_future_raw(pair.exec_id, task);
    self.log_poll_task_action(pair.ghost_id, consumed, &task_back, &result);
    (result, task_back)
  }

  // Raw channel pop. Takes only the receiver — no executor access, no ghost
  // effects, no semantic claims about what comes out of the mpsc.
  #[verifier::external_body]
  fn try_recv_raw(rx: &crate::collections::MpscReceiver<Task>) -> Option<Task>
  {
    rx.try_recv()
  }

  /// Pops one task from the injection channel; if accepted, stores it under a
  /// fresh ghost ID and queues it. A task whose exec ID is live is dropped and
  /// logged as an empty pop. That branch is dead today: spawn allocates exec IDs
  /// from a monotone counter.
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
    if let Some(task) = Self::try_recv_raw(&self.injection_queue) {
      let task_id = task.id();
      if self.task_slab.get(task_id.0).is_none() {
        let ghost id = self.ids@.next();
        self.log_pop_injection_action(Ghost(Some(TaskView { id })));
        self.task_slab.insert(task_id.0, task);
        self.local_queue.push_back(task_id);
        self.live_map = Ghost(self.live_map@.insert(task_id@, id));
        proof {
          self.ids.borrow_mut().take();
          inv_after_injection(*old(self), *self, task_id@);
          live_unfinished(*self, self.queue(), task_id@);
          assert(self.queue().last() == id);
        }
        return true;
      }
    }
    self.log_pop_injection_action(Ghost(None));
    proof { inv_after_event(*old(self), *self, self.log@.last(), old(self).queue()); }
    false
  }

  #[verifier::external_body]
  pub fn park_action(&mut self, require_timeout: bool)
    ensures
      final(self).log@ == old(self).log@.push(
        ExecutorEvent::Outbound(OutboundCall::Park)
      ),
      final(self).local_queue@ =~= old(self).local_queue@,
      final(self).same_tasks(*old(self)),
  {
    let timeout = if require_timeout {
      Some(Duration::from_millis(100))
    } else {
      Some(Duration::zero())
    };
    self.reactor.flush_pending_deregister();
    self.reactor.park(timeout);
  }

  #[verifier::external_body]
  pub fn reset_and_drain_cross_thread_action(&self) -> (was_interrupted: bool)
  {
    let was_interrupted = tls::reset_interrupt();
    tls::drain_cross_thread();
    was_interrupted
  }

  #[verifier::external_body]
  pub fn has_deferred_action(&self) -> (ret: bool)
  {
    tls::has_deferred()
  }

  #[verifier::external_body]
  pub fn has_reactor_ready_action(&self) -> (ret: bool)
  {
    tls::has_reactor_ready()
  }

  #[verifier::external_body]
  pub fn has_task_ready_action(&self) -> (ret: bool)
  {
    tls::has_task_ready()
  }

  #[verifier::external_body]
  pub fn take_block_on_woken_action(&self) -> (ret: bool)
  {
    tls::take_block_on_woken()
  }

  // Raw TLS takers: hand over whatever the wake path pushed, as a plain Vec.
  // No executor access, no ghost effects, no semantic claims — fabricated
  // TIDs are filtered by the verified layer below; lost wakes remain covered
  // by the model-side arrival assumptions.
  #[verifier::external_body]
  fn take_task_ready_from_tls() -> Vec<TaskId>
  {
    tls::drain_cross_thread();
    tls::take_task_ready().into()
  }

  #[verifier::external_body]
  fn take_reactor_ready_from_tls() -> Vec<TaskId>
  {
    tls::take_reactor_ready().into()
  }

  #[verifier::external_body]
  fn take_deferred_from_tls() -> Vec<TaskId>
  {
    tls::take_deferred().into()
  }

  /// Verified half of every drain: keep the exec IDs that name a live task and
  /// append them to the local queue. Returns the ghost IDs they name now.
  fn filter_and_enqueue(&mut self, ids: Vec<TaskId>) -> (kept: Ghost<Seq<TID>>)
    requires
      old(self).inv(),
    ensures
      final(self).log == old(self).log,
      final(self).same_tasks(*old(self)),
      final(self).inv_with(old(self).queue() + kept@),
      final(self).local_queue@.len() == old(self).local_queue@.len() + kept@.len(),
  {
    let ghost mut kept: Seq<TID> = Seq::empty();
    let mut i: usize = 0;
    proof { assert(old(self).queue() + kept =~= old(self).queue()); }
    while i < ids.len()
      invariant
        old(self).inv(),
        self.log == old(self).log,
        self.same_tasks(*old(self)),
        self.inv_with(old(self).queue() + kept),
        self.local_queue@.len() == old(self).local_queue@.len() + kept.len(),
      decreases ids@.len() - i,
    {
      let t = ids[i];
      if self.task_slab.get(t.0).is_some() {
        self.local_queue.push_back(t);
        proof {
          let id = self.live_map@[t@];
          live_unfinished(*old(self), old(self).queue(), t@);
          let queue = old(self).queue() + kept;
          kept = kept.push(id);
          assert(self.queue_ok(queue.push(id)));
          assert(old(self).queue() + kept == queue.push(id));
        }
      } else {
        clear_task_notified(t);
      }
      i = i + 1;
    }
    Ghost(kept)
  }

  pub fn drain_task_ready_into_local(&mut self)
    requires
      old(self).inv(),
    ensures
      final(self).drained(*old(self), DrainSource::TaskWake),
  {
    let ids = Self::take_task_ready_from_tls();
    let kept = self.filter_and_enqueue(ids);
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
    let ids = Self::take_reactor_ready_from_tls();
    let kept = self.filter_and_enqueue(ids);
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
    let ids = Self::take_deferred_from_tls();
    let kept = self.filter_and_enqueue(ids);
    let ghost pre = *self;
    self.log_drain_deferred_action(kept);
    proof { inv_after_event(pre, *self, self.log@.last(), old(self).queue() + kept@); }
  }

}

} // end verus!

