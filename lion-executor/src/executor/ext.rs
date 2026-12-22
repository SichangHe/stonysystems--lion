use std::task::Context;
use crate::tls;
use crate::types::{create_waker, create_raw_task_waker, Duration, Instant, PollResult, Task, TaskId, TaskIdPair, TID, TaskView, WakeSource};
use crate::spec::log::*;
use crate::proof::invariants::*;
use crate::proof::helpers::*;
use super::Executor;
use vstd::prelude::*;

// Ghost-log action macro: the ONE definition of the "ghost-log shape" trusted
// on the executor side. Every expansion is an external_body method whose whole
// contract is (a) append exactly the given event to the log and (b) leave every
// other Executor field (local_queue / task_slab@ / task_slab.wf() / live_map / inv_map / next_ghost)
// unchanged. Auditing the frame clauses of all log actions reduces to auditing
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
            final(self).task_slab@ == old(self).task_slab@,
            final(self).task_slab.wf() == old(self).task_slab.wf(),
            final(self).live_map == old(self).live_map,
            final(self).inv_map == old(self).inv_map,
            final(self).next_ghost == old(self).next_ghost,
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
  fn log_poll_task_action(&mut self, task_id: TaskId, g: Ghost<nat>, task: &Option<Task>, result: &PollResult<()>) =>
    ExecutorEvent::Outbound(OutboundCall::PollTask {
      task_id: g@,
      task: match *task { Some(t) => Some(TaskView { id: g@ }), None => None },
      result: *result,
    })
}

// Ghost-log shape trust only: appends the PopInjection event recording
// exactly what the verified layer decided (accepted task or None).
executor_log_action! {
  fn log_pop_injection_action(&mut self, g: Ghost<nat>, task: &Option<Task>) =>
    ExecutorEvent::Outbound(OutboundCall::PopInjection {
      task: match *task { Some(t) => Some(TaskView { id: g@ }), None => None }
    })
}

// Ghost-log shape trust only: append one Drain event recording exactly the
// ids the verified layer kept.
executor_log_action! {
  fn log_drain_task_wake_action(&mut self, ids: &Vec<TaskIdPair>) =>
    ExecutorEvent::Outbound(OutboundCall::Drain {
      source: DrainSource::TaskWake,
      task_ids: gq(pv(ids@)),
    })
}

executor_log_action! {
  fn log_drain_reactor_wake_action(&mut self, ids: &Vec<TaskIdPair>) =>
    ExecutorEvent::Outbound(OutboundCall::Drain {
      source: DrainSource::ReactorWake,
      task_ids: gq(pv(ids@)),
    })
}

executor_log_action! {
  fn log_drain_deferred_action(&mut self, ids: &Vec<TaskIdPair>) =>
    ExecutorEvent::Outbound(OutboundCall::Drain {
      source: DrainSource::Deferred,
      task_ids: gq(pv(ids@)),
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
  pub fn poll_task_action(&mut self, pair: TaskIdPair, task: Option<Task>)
    -> (ret: (PollResult<()>, Option<Task>))
    ensures final(self).log@ == old(self).log@.push(
      ExecutorEvent::Outbound(OutboundCall::PollTask {
        task_id: pair@.1,
        task: match ret.1 { Some(t) => Some(TaskView { id: pair@.1 }), None => None },
        result: ret.0,
      })
    ),
    final(self).local_queue@ =~= old(self).local_queue@,
    final(self).task_slab@ == old(self).task_slab@,
    final(self).task_slab.wf() == old(self).task_slab.wf(),
    final(self).live_map == old(self).live_map,
    final(self).inv_map == old(self).inv_map,
    final(self).next_ghost == old(self).next_ghost,
    task.is_some() ==> ret.1.is_some(),
    task.is_some() ==> (ret.0 == PollResult::<()>::Ready(()) || ret.0 == PollResult::<()>::Pending),
    task.is_none() ==> ret.0 == PollResult::<()>::Pending && ret.1.is_none(),
  {
    let has_task = task.is_some();
    let (result, task_back) = Self::poll_future_raw(pair.real, task);
    self.log_poll_task_action(pair.real, pair.ghost, &task_back, &result);
    (result, task_back)
  }

  #[verifier::external_body]
  pub fn poll_task_invalid_action(&mut self, pair: TaskIdPair)
    ensures
      final(self).log@ == old(self).log@.push(
        ExecutorEvent::Outbound(OutboundCall::PollTask {
          task_id: pair@.1,
          task: None::<TaskView>,
          result: PollResult::<()>::Invalid,
        })
      ),
      final(self).local_queue@ =~= old(self).local_queue@,
      final(self).task_slab@ == old(self).task_slab@,
      final(self).task_slab.wf() == old(self).task_slab.wf(),
      final(self).live_map == old(self).live_map,
      final(self).inv_map == old(self).inv_map,
      final(self).next_ghost == old(self).next_ghost,
  { }

  // Raw channel pop. Takes only the receiver — no executor access, no ghost
  // effects, no semantic claims about what comes out of the mpsc.
  #[verifier::external_body]
  fn try_recv_raw(rx: &crate::collections::MpscReceiver<Task>) -> Option<Task>
  {
    rx.try_recv()
  }

  // Pop one task from the injection channel. Real IDs are NOT assumed to be
  // fresh: a task whose real ID is currently live (in the slab) or still
  // named by a queued pair is rejected (dropped, logged as an empty pop),
  // since accepting it would alias a live or queued task. Both rejection
  // branches are dead in today's runtime (spawn allocates real IDs from a
  // monotone counter). An accepted task is logged under the counter's
  // current value as its ghost ID, which is fresh against the whole log.
  pub fn pop_injection_action(&mut self) -> (ret: Option<Task>)
    requires
      inv_valid_task_polling(old(self).log@),
      log_ghosts_below(old(self).log@, old(self).next_ghost@),
    ensures
      final(self).log@ == old(self).log@.push(
        ExecutorEvent::Outbound(OutboundCall::PopInjection {
          task: match ret { Some(t) => Some(TaskView { id: old(self).next_ghost@ }), None => None }
        })
      ),
      final(self).local_queue@ =~= old(self).local_queue@,
      final(self).task_slab@ == old(self).task_slab@,
      final(self).task_slab.wf() == old(self).task_slab.wf(),
      final(self).live_map == old(self).live_map,
      final(self).inv_map == old(self).inv_map,
      final(self).next_ghost == old(self).next_ghost,
      ret.is_some() ==> !old(self).task_slab@.contains_key(ret.unwrap()@.id),
      ret.is_some() ==> forall |k: int| 0 <= k < old(self).local_queue@.len() ==>
        (#[trigger] old(self).local_queue@[k]).0 != ret.unwrap()@.id,
      ret.is_some() ==>
        !tid_was_injected_before(old(self).log@, old(self).log@.len() as int, old(self).next_ghost@),
      ret.is_some() ==>
        !tid_returned_ready_before(old(self).log@, old(self).log@.len() as int, old(self).next_ghost@),
  {
    let raw = Self::try_recv_raw(&self.injection_queue);
    match raw {
      None => {
        let none: Option<Task> = None;
        self.log_pop_injection_action(Ghost(0), &none);
        None
      }
      Some(task) => {
        let task_id = task.id();
        let live = self.task_slab.get(task_id.0).is_some();
        let queued = self.queue_has_real(task_id);
        if live || queued {
          let none: Option<Task> = None;
          self.log_pop_injection_action(Ghost(0), &none);
          None
        } else {
          let some_task = Some(task);
          self.log_pop_injection_action(Ghost(self.next_ghost@), &some_task);
          proof {
            log_ghosts_below_fresh(old(self).log@, old(self).next_ghost@);
            not_injected_implies_not_ready(old(self).log@, old(self).next_ghost@);
          }
          some_task
        }
      }
    }
  }

  // Linear scan: does any queued pair carry this real ID?
  fn queue_has_real(&self, t: TaskId) -> (ret: bool)
    ensures ret == exists |k: int| 0 <= k < self.local_queue@.len() &&
      (#[trigger] self.local_queue@[k]).0 == t@,
  {
    let n = self.local_queue.len();
    let mut i: usize = 0;
    while i < n
      invariant
        n == self.local_queue@.len(),
        i <= n,
        forall |k: int| 0 <= k < i ==> (#[trigger] self.local_queue@[k]).0 != t@,
      decreases n - i,
    {
      if self.local_queue.get(i).real.0 == t.0 {
        return true;
      }
      i = i + 1;
    }
    false
  }

  #[verifier::external_body]
  pub fn park_action(&mut self, require_timeout: bool)
    ensures
      final(self).log@ == old(self).log@.push(
        ExecutorEvent::Outbound(OutboundCall::Park)
      ),
      final(self).local_queue@ =~= old(self).local_queue@,
      final(self).task_slab@ == old(self).task_slab@,
      final(self).task_slab.wf() == old(self).task_slab.wf(),
      final(self).live_map == old(self).live_map,
      final(self).inv_map == old(self).inv_map,
      final(self).next_ghost == old(self).next_ghost,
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
  pub fn reset_and_drain_cross_thread_action(&self)
  {
    tls::reset_interrupt();
    tls::drain_cross_thread();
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
  pub fn take_block_on_yielded_action(&self) -> (ret: bool)
  {
    tls::take_block_on_yielded()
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

  // Verified half of every drain: wakers hand back only real IDs (a raw
  // machine word; no ghost value can travel through it). Keep only real IDs
  // that are live (in the slab), re-attach each one's ghost ID from the live
  // map, and append the pairs to the local queue.
  fn filter_and_enqueue(&mut self, ids: Vec<TaskId>) -> (kept: Vec<TaskIdPair>)
    requires
      all_queue_tids_injected(old(self).log@, gq(old(self).local_queue@)),
      slab_matches_log(gslab(old(self).inv_map@), old(self).log@),
      ghost_ids_wf(old(self).live_map@, old(self).inv_map@, old(self).next_ghost@, old(self).task_slab@),
      queue_ok(old(self).live_map@, old(self).inv_map@, old(self).next_ghost@, old(self).local_queue@),
    ensures
      final(self).log == old(self).log,
      final(self).task_slab@ == old(self).task_slab@,
      final(self).task_slab.wf() == old(self).task_slab.wf(),
      final(self).live_map == old(self).live_map,
      final(self).inv_map == old(self).inv_map,
      final(self).next_ghost == old(self).next_ghost,
      queue_ok(final(self).live_map@, final(self).inv_map@, final(self).next_ghost@, final(self).local_queue@),
      final(self).local_queue@ =~= old(self).local_queue@ + pv(kept@),
      gq(final(self).local_queue@) =~= gq(old(self).local_queue@) + gq(pv(kept@)),
      all_queue_tids_injected(final(self).log@, gq(final(self).local_queue@)),
  {
    let mut kept: Vec<TaskIdPair> = Vec::new();
    let mut i: usize = 0;
    while i < ids.len()
      invariant
        self.log == old(self).log,
        self.task_slab@ == old(self).task_slab@,
        self.task_slab.wf() == old(self).task_slab.wf(),
        self.live_map == old(self).live_map,
        self.inv_map == old(self).inv_map,
        self.next_ghost == old(self).next_ghost,
        slab_matches_log(gslab(self.inv_map@), self.log@),
        ghost_ids_wf(self.live_map@, self.inv_map@, self.next_ghost@, self.task_slab@),
        queue_ok(self.live_map@, self.inv_map@, self.next_ghost@, self.local_queue@),
        all_queue_tids_injected(self.log@, gq(self.local_queue@)),
        self.local_queue@ =~= old(self).local_queue@ + pv(kept@),
      decreases ids@.len() - i,
    {
      let t = ids[i];
      if self.task_slab.get(t.0).is_some() {
        let ghost g = self.live_map@[t@];
        let pair = TaskIdPair { real: t, ghost: Ghost(g) };
        let ghost pre_q = self.local_queue@;
        let ghost pre_kept = pv(kept@);
        kept.push(pair);
        self.local_queue.push_back(pair);
        proof {
          assert(self.live_map@.contains_key(t@));
          assert(self.inv_map@.contains_key(g));
          assert(gslab(self.inv_map@).contains_key(g));
          assert(tid_was_injected_before(self.log@, self.log@.len() as int, g));
          assert(self.local_queue@ =~= pre_q.push((t@, g)));
          assert(gq(self.local_queue@) =~= gq(pre_q).push(g));
          assert forall |k: int| 0 <= k < gq(self.local_queue@).len() implies
            tid_was_injected_before(self.log@, self.log@.len() as int, gq(self.local_queue@)[k])
          by {
            if k < pre_q.len() { assert(gq(self.local_queue@)[k] == gq(pre_q)[k]); }
          }
          assert forall |k: int| 0 <= k < self.local_queue@.len() implies
            (#[trigger] self.local_queue@[k]).1 < self.next_ghost@ &&
            pair_ok(self.live_map@, self.inv_map@, self.local_queue@[k])
          by {
            if k < pre_q.len() { assert(self.local_queue@[k] == pre_q[k]); }
          }
          assert(pv(kept@) =~= pre_kept.push((t@, g)));
        }
      }
      i = i + 1;
    }
    proof {
      assert(gq(self.local_queue@) =~= gq(old(self).local_queue@) + gq(pv(kept@)));
    }
    kept
  }

  pub fn drain_task_ready_into_local(&mut self)
    requires
      all_queue_tids_injected(old(self).log@, gq(old(self).local_queue@)),
      slab_matches_log(gslab(old(self).inv_map@), old(self).log@),
      ghost_ids_wf(old(self).live_map@, old(self).inv_map@, old(self).next_ghost@, old(self).task_slab@),
      queue_ok(old(self).live_map@, old(self).inv_map@, old(self).next_ghost@, old(self).local_queue@),
    ensures
      exists |task_ids: Seq<TID>| {
        &&& final(self).log@ == old(self).log@.push(
          ExecutorEvent::Outbound(OutboundCall::Drain {
            source: DrainSource::TaskWake,
            task_ids: task_ids,
          })
        )
        &&& gq(final(self).local_queue@) =~= gq(old(self).local_queue@) + task_ids
        &&& all_queue_tids_injected(final(self).log@, gq(final(self).local_queue@))
      },
      final(self).task_slab@ == old(self).task_slab@,
      final(self).task_slab.wf() == old(self).task_slab.wf(),
      final(self).live_map == old(self).live_map,
      final(self).inv_map == old(self).inv_map,
      final(self).next_ghost == old(self).next_ghost,
      queue_ok(final(self).live_map@, final(self).inv_map@, final(self).next_ghost@, final(self).local_queue@),
  {
    let ids = Self::take_task_ready_from_tls();
    let kept = self.filter_and_enqueue(ids);
    let ghost mid_log = self.log@;
    self.log_drain_task_wake_action(&kept);
    proof {
      let tids = gq(pv(kept@));
      assert(mid_log =~= self.log@.subrange(0, mid_log.len() as int));
      data_inv_preserved_by_extension(mid_log, self.log@, gq(self.local_queue@));
      assert(gq(self.local_queue@) =~= gq(old(self).local_queue@) + tids);
    }
  }

  pub fn drain_reactor_ready_into_local(&mut self)
    requires
      all_queue_tids_injected(old(self).log@, gq(old(self).local_queue@)),
      slab_matches_log(gslab(old(self).inv_map@), old(self).log@),
      ghost_ids_wf(old(self).live_map@, old(self).inv_map@, old(self).next_ghost@, old(self).task_slab@),
      queue_ok(old(self).live_map@, old(self).inv_map@, old(self).next_ghost@, old(self).local_queue@),
    ensures
      exists |task_ids: Seq<TID>| {
        &&& final(self).log@ == old(self).log@.push(
          ExecutorEvent::Outbound(OutboundCall::Drain {
            source: DrainSource::ReactorWake,
            task_ids: task_ids,
          })
        )
        &&& gq(final(self).local_queue@) =~= gq(old(self).local_queue@) + task_ids
        &&& all_queue_tids_injected(final(self).log@, gq(final(self).local_queue@))
      },
      final(self).task_slab@ == old(self).task_slab@,
      final(self).task_slab.wf() == old(self).task_slab.wf(),
      final(self).live_map == old(self).live_map,
      final(self).inv_map == old(self).inv_map,
      final(self).next_ghost == old(self).next_ghost,
      queue_ok(final(self).live_map@, final(self).inv_map@, final(self).next_ghost@, final(self).local_queue@),
  {
    let ids = Self::take_reactor_ready_from_tls();
    let kept = self.filter_and_enqueue(ids);
    let ghost mid_log = self.log@;
    self.log_drain_reactor_wake_action(&kept);
    proof {
      let tids = gq(pv(kept@));
      assert(mid_log =~= self.log@.subrange(0, mid_log.len() as int));
      data_inv_preserved_by_extension(mid_log, self.log@, gq(self.local_queue@));
      assert(gq(self.local_queue@) =~= gq(old(self).local_queue@) + tids);
    }
  }

  pub fn drain_deferred_into_local(&mut self)
    requires
      all_queue_tids_injected(old(self).log@, gq(old(self).local_queue@)),
      slab_matches_log(gslab(old(self).inv_map@), old(self).log@),
      ghost_ids_wf(old(self).live_map@, old(self).inv_map@, old(self).next_ghost@, old(self).task_slab@),
      queue_ok(old(self).live_map@, old(self).inv_map@, old(self).next_ghost@, old(self).local_queue@),
    ensures
      exists |task_ids: Seq<TID>| {
        &&& final(self).log@ == old(self).log@.push(
          ExecutorEvent::Outbound(OutboundCall::Drain {
            source: DrainSource::Deferred,
            task_ids: task_ids,
          })
        )
        &&& gq(final(self).local_queue@) =~= gq(old(self).local_queue@) + task_ids
        &&& all_queue_tids_injected(final(self).log@, gq(final(self).local_queue@))
      },
      final(self).task_slab@ == old(self).task_slab@,
      final(self).task_slab.wf() == old(self).task_slab.wf(),
      final(self).live_map == old(self).live_map,
      final(self).inv_map == old(self).inv_map,
      final(self).next_ghost == old(self).next_ghost,
      queue_ok(final(self).live_map@, final(self).inv_map@, final(self).next_ghost@, final(self).local_queue@),
  {
    let ids = Self::take_deferred_from_tls();
    let kept = self.filter_and_enqueue(ids);
    let ghost mid_log = self.log@;
    self.log_drain_deferred_action(&kept);
    proof {
      let tids = gq(pv(kept@));
      assert(mid_log =~= self.log@.subrange(0, mid_log.len() as int));
      data_inv_preserved_by_extension(mid_log, self.log@, gq(self.local_queue@));
      assert(gq(self.local_queue@) =~= gq(old(self).local_queue@) + tids);
    }
  }

}

} // end verus!

