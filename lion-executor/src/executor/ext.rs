use crate::tls;
use crate::types::{Duration, Joins, NewTask, PanicPayload, PollResult, Reactor, Sleep, SleepStage, SleepToken, TID, TaskView, WakeQueue};
use crate::spec::log::*;
use crate::proof::invariants::*;
use crate::spec::fifo_queue::*;
use super::Executor;
use super::inv::*;
use vstd::prelude::*;
use vstd::tokens::{UniqueValueToken, ValueToken};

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
            final(self).same_queues(*old(self)),
            final(self).same_tasks(*old(self)),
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
  pub(super) fn log_poll_task_action(
    &mut self, id: Ghost<TID>, consumed: Ghost<nat>, joined: Ghost<Seq<TID>>, result: &PollResult<()>) =>
    ExecutorEvent::Outbound(OutboundCall::PollTask {
      task_id: id@,
      task: Some(TaskView { id: id@ }),
      result: *result,
      consumed: consumed@,
      joined: joined@,
    })
}

executor_log_action! {
  fn log_pop_injection_action(&mut self, task: Ghost<Option<TaskView>>) =>
    ExecutorEvent::Outbound(OutboundCall::PopInjection {
      task: task@
    })
}

executor_log_action! {
  pub(super) fn log_park_action(&mut self, joined: Ghost<Seq<TID>>) =>
    ExecutorEvent::Outbound(OutboundCall::Park { joined: joined@ })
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
  // Raw channel pop. Takes only the receiver — no executor access, no ghost
  // effects, no semantic claims about what comes out of the mpsc.
  #[verifier::external_body]
  fn try_recv_raw<T>(rx: &crate::collections::MpscReceiver<T>) -> Option<T>
  {
    rx.try_recv()
  }

  /// Logs the tasks that joined the local queue since the last event, if there are any.
  pub fn log_wakes(&mut self)
    requires
      old(self).inv(),
    ensures
      final(self).inv(),
      final(self).same_tasks(*old(self)),
      exists |joined: Seq<TID>| {
        &&& final(self).log@ == with_wakes(old(self).log@, joined)
        &&& final(self).queue() == old(self).queue() + joined
      },
  {
    self.wake_ctx.queue(WakeQueue::Local).look(&self.task_slab, Tracked(self.local.borrow_mut()));
    let ghost joined = self.names(self.local@.value().since(old(self).local@.value()));
    self.log = Ghost(with_wakes(self.log@, joined));
    proof {
      assert(joined == old(self).names(self.local@.value().since(old(self).local@.value())));
      inv_after_wakes(*old(self), *self, self.local@.value());
    }
  }

  /// Pops one task from the injection channel; if accepted, stores it under a
  /// fresh ghost ID and queues it. A task made for another executor is dropped and logged
  /// as an empty pop. That branch is dead today: `spawn` uses this executor's context.
  /// Before it, `Wakes` may be logged.
  pub fn pop_injection_action(&mut self) -> (accepted: bool)
    requires
      old(self).inv(),
    ensures
      final(self).inv(),
      ({
        let (n, last) = (old(self).log@.len() as int, final(self).log@.len() - 1);
        &&& n <= last
        &&& old(self).log@ =~= final(self).log@.subrange(0, n)
        &&& forall |k: int| n <= k < last ==> is_wakes(#[trigger] final(self).log@[k])
        &&& final(self).log@[last] == ExecutorEvent::Outbound(OutboundCall::PopInjection {
          task: if accepted { Some(TaskView { id: old(self).ids@.next() }) } else { None }
        })
      }),
      final(self).queue().len() >= old(self).queue().len() + if accepted { 1int } else { 0 },
      accepted ==> has_live_entry(final(self).log@, final(self).log@.len() as int),
  {
    if let Some(new) = Self::try_recv_raw(&self.injection_queue) {
      if let Some(r) = self.task_slab.insert(new, &self.wake_ctx, Tracked(self.local.borrow_mut())) {
        let ghost r = r@;
        let ghost id = self.ids@.next();
        let ghost before = old(self).local@.value();
        let ghost after = self.local@.value();
        // The queue just before the new task joined.
        let ghost local = Joins { history: after.history.drop_last(), taken: after.taken };
        let ghost joined = old(self).names(local.since(before));
        self.log = Ghost(with_wakes(self.log@, joined));
        let ghost mid = Executor { log: self.log, ..*old(self) };
        self.log_pop_injection_action(Ghost(Some(TaskView { id })));
        self.live_map = Ghost(self.live_map@.insert(r, id));
        proof {
          assert(local.push(r).history =~= after.history);
          assert(local.queue() =~= after.queue().drop_last());
          assert(local.queue() =~= before.queue() + local.since(before));
          assert(old(self).task_slab.contains_all(local.queue())) by {
            assert forall |i: int| 0 <= i < local.queue().len() implies
              old(self).task_slab@.contains(#[trigger] local.queue()[i]) by {
              assert(local.queue()[i] == after.queue()[i]);
              assert(after.queue().drop_last().contains(local.queue()[i]));
            }
          }
          self.ids.borrow_mut().take();
          inv_after_wakes(*old(self), mid, local);
          inv_after_injection(mid, *self, local, r);
          live_unfinished(*self, self.queue(), r);
          assert(self.queue().last() == id);
        }
        return true;
      }
    }
    self.log_pop_injection_action(Ghost(None));
    proof { inv_after_quiet_event(*old(self), *self, self.log@.last()); }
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

  /// Puts the tasks that other threads woke into the local queue.
  /// TERMINATION is unproven: it relies on finitely many wakes. Threads that send them faster than
  /// this takes them would keep it here.
  #[verifier::exec_allows_no_decreases_clause]
  pub fn take_cross_thread_wakes(&mut self)
    ensures
      *final(self) == (Executor { sleep: final(self).sleep, ..*old(self) }),
      final(self).sleep@.id() == old(self).sleep@.id(),
      final(self).sleep@@ == (match old(self).sleep@@.stage {
        SleepStage::Asleep => Sleep { stage: SleepStage::TookWakes, ..old(self).sleep@@ },
        _ => old(self).sleep@@,
      }),
  {
    let mut next = Self::try_recv_raw(&self.cross_thread_wakes);
    while next.is_some()
      invariant *self == *old(self),
      ensures next is None,
    {
      let Some(task) = next else { break; };
      task.wake();
      next = Self::try_recv_raw(&self.cross_thread_wakes);
    }
    proof {
      if self.sleep@@.stage is Asleep { self.sleep.borrow_mut().take_wakes(next); }
    }
  }

  #[verifier::external_body]
  pub fn take_block_on_woken_action(&self) -> (ret: bool)
  {
    tls::take_block_on_woken()
  }

  /// Moves the tasks that yielded into the local queue.
  pub fn drain_deferred_into_local(&mut self)
    requires
      old(self).inv(),
    ensures
      final(self).drained(*old(self), DrainSource::Deferred),
  {
    let n = {
      let tracked here = self.task_slab.here();
      self.wake_ctx.queue(WakeQueue::Deferred).len(Tracked(here))
    };
    for _ in 0..n
      invariant
        old(self).inv(),
        self.log == old(self).log,
        self.same_tasks(*old(self)),
        self.local == old(self).local,
        self.sleep == old(self).sleep,
        self.deferred@.instance_id() == old(self).deferred@.instance_id(),
        self.turn@.id() == old(self).turn@.id(),
        self.turn@@ == Set::<nat>::empty(),
    {
      let queue = self.wake_ctx.queue(WakeQueue::Deferred);
      let Some(turn) = queue.pop_front(
        &self.task_slab, Tracked(self.deferred.borrow_mut()), Tracked(self.turn.borrow_mut())) else { break; };
      turn.requeue(&self.task_slab, Tracked(self.turn.borrow_mut()));
      assert(self.turn@@ =~= Set::<nat>::empty());
    }
    self.wake_ctx.queue(WakeQueue::Local).look(&self.task_slab, Tracked(self.local.borrow_mut()));
    let ghost joined = old(self).names(self.local@.value().since(old(self).local@.value()));
    self.log_drain_deferred_action(Ghost(joined));
    proof {
      let pre = Executor { turn: self.turn, ..*old(self) };
      assert(pre.queue() == old(self).queue());
      assert(joined =~= pre.names(self.local@.value().since(pre.local@.value())));
      inv_after_event(pre, *self, self.log@.last(), self.local@.value());
    }
  }

  /// Before the executor goes away: drops the tasks, and empties the queues, which would
  /// otherwise keep them and `wake_ctx` alive. No wake can fill them again.
  pub fn shut_down(&mut self)
    requires
      old(self).inv(),
  {
    // Dropped last: destructors of futures run user code, which may panic.
    let _tasks = self.task_slab.shut_down(
      &self.wake_ctx, Tracked(self.local.borrow_mut()), Tracked(self.deferred.borrow_mut()));
  }
}

} // end verus!
