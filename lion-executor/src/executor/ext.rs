use crate::types::{Arrival, Duration, Entry, IdPair, Joins, PanicPayload, PollResult, Popped, Reactor, Sleep, SleepStage, SleepToken, LiveTasks, TID, TaskView, Turn};
use crate::proof::log_steps::*;
use crate::spec::log::*;
use crate::proof::invariants::*;
use crate::spec::fifo_queue::*;
use super::Executor;
use super::inv::*;
#[cfg(verus_keep_ghost)]
use crate::types::Place;
#[cfg(verus_keep_ghost)]
use crate::types::global_queue::{entry_of, looked};
#[cfg(verus_keep_ghost)]
use crate::types::queues::{joined_of, spawned_in};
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
    &mut self, id: Ghost<TID>, consumed: Ghost<nat>, joined: Ghost<Seq<Joined>>, result: &PollResult<()>,
    yielded: Ghost<bool>) =>
    ExecutorEvent::Outbound(OutboundCall::PollTask {
      task_id: id@,
      task: Some(TaskView { id: id@ }),
      result: *result,
      consumed: consumed@,
      joined: joined@,
      yielded: yielded@,
    })
}

executor_log_action! {
  pub(super) fn log_park_action(&mut self, joined: Ghost<Seq<Joined>>) =>
    ExecutorEvent::Outbound(OutboundCall::Park { joined: joined@ })
}

verus! {

/// What a look at the global queue gave.
pub(super) enum Look {
  Nothing,
  /// A task that joined the local queue.
  Taken,
  /// The task to poll next.
  Next(IdPair),
}

/// Logging one look at the global queue, after the tasks that joined meanwhile, keeps the
/// invariant. `taken`: the task to poll, or to queue behind `local`, if there is one.
proof fn inv_after_take(pre: Executor, post: Executor, e: ExecutorEvent, local: Joins, taken: Option<Turn>)
  requires
    pre.inv(),
    is_take_global(e),
    is_look_first(e) ==> pre.turns_left == 0,
    post.log@ == with_wakes(pre.log@, joined_of(local.since(pre.local@.value()))).push(e),
    post.parts_ok(),
    post.same_numbers(pre),
    post.sleep == pre.sleep,
    post.wake_ctx == pre.wake_ctx,
    post.turns_left == if is_look_first(e) { pre.look_interval } else { pre.turns_left },
    looked(pre.global@@, post.global@@, get_global_entry(e)),
    local.extends(pre.local@.value()),
    pre.task_slab.names(local.queue()),
    post.task_slab.names(local.queue()),
    forall |id: TID| #[trigger] post.task_slab.yielded().count(id)
      == pre.task_slab.yielded().count(id) - if takes_yield(e, id) { 1int } else { 0 },
    post.task_slab.keeps(pre.task_slab),
    forall |id: TID| #[trigger] spawned_in(local.since(pre.local@.value()), id) ==> !pre.ids@@.contains(id),
    forall |id: TID| #[trigger] post.ids@@.contains(id) <==> {
      ||| pre.ids@@.contains(id) || spawned_in(local.since(pre.local@.value()), id)
      ||| taken is Some && get_global_entry(e)->0.how is Spawned && taken->0.id() == id
    },
    match taken {
      Some(t) => {
        &&& get_global_entry(e) is Some
        &&& post.task_slab.id(t@) == t.id() && t.id() == get_global_entry(e)->0.id
        &&& if get_global_entry(e)->0.how is Spawned {
          &&& !pre.task_slab@.contains(t@) && post.task_slab@ == pre.task_slab@.insert(t@)
          &&& !pre.ids@@.contains(t.id()) && !spawned_in(local.since(pre.local@.value()), t.id())
        } else {
          pre.task_slab@.contains(t@) && post.task_slab@ == pre.task_slab@
        }
        &&& if is_look_first(e) {
          &&& post.local@.value() == local
          &&& post.turn@@ == Set::<nat>::empty().insert(t@) && t.holder() == Some(Place::Listed(post.turn@.id()))
        } else {
          &&& post.local@.value() == local.push(Entry { addr: t@, id: t.id(), spawned: false })
          &&& post.task_slab.names(post.local@.value().queue())
          &&& post.turn@@ == Set::<nat>::empty()
        }
      },
      None => {
        &&& post.task_slab == pre.task_slab && post.local@.value() == local
        &&& post.turn@@ == Set::<nat>::empty()
        &&& get_global_entry(e) is None
      },
    },
  ensures
    post.log_ok(post.local@.value(), post.logged()),
    grows_by(pre.log@, post.log@, is_prep()),
    post.log@.len() > pre.log@.len(),
    post.log@.last() == e,
    match taken {
      Some(t) if is_look_first(e) => {
        &&& post.queue_ok(local, drop_n(post.queue(), 1))
        &&& poll_ok_at(post.log@, post.log@.len() as int, t.id(), 1)
      },
      _ => post.inv() && post.queue().len() >= pre.queue().len(),
    },
{
  let old = pre.local@.value();
  let since = local.since(old);
  let mid = Executor { log: Ghost(with_wakes(pre.log@, joined_of(since))), ..pre };
  let logged = |id: TID| pre.ids@@.contains(id) || spawned_in(since, id);
  inv_after_wakes(pre, mid, local, logged);
  after_push(mid.log@, e);
  let entry = get_global_entry(e);
  let now = post.local@.value();
  assert forall |id: TID| #[trigger] spawns(e, id) <==> entry is Some && entry->0.how is Spawned && entry->0.id == id by {
    if entry is Some {
      assert(get_joined(e) == seq![entry->0]);
      assert(get_joined(e)[0] == entry->0);
    }
  }
  if entry is Some && entry->0.how is Yielded {
    assert(post.task_slab.yielded().count(entry->0.id) >= 0);
    assert(takes_yield(e, entry->0.id));
    assert(mid.task_slab.yielded().count(entry->0.id) > 0);
  }
  if taken is Some && !is_look_first(e) {
    let last = Entry { addr: taken->0@, id: taken->0.id(), spawned: false };
    assert(now.queue() =~= local.queue().push(last));
    assert forall |id: TID| #[trigger] spawned_in(now.queue(), id) <==> spawned_in(local.queue(), id) by {
      if spawned_in(now.queue(), id) {
        let i = choose |i: int| 0 <= i < now.queue().len() && (#[trigger] now.queue()[i]).spawned && now.queue()[i].id == id;
        assert(local.queue()[i] == now.queue()[i]);
      }
      if spawned_in(local.queue(), id) {
        let i = choose |i: int| 0 <= i < local.queue().len() && (#[trigger] local.queue()[i]).spawned && local.queue()[i].id == id;
        assert(local.queue()[i] == now.queue()[i]);
      }
    }
    assert(ids(joined_of(now.queue())) =~= ids(joined_of(local.queue())).push(last.id));
  }
  assert forall |id: TID| #[trigger] post.live(now, id) <==> mid.live(local, id) || spawns(e, id) by {
    if post.task_slab.has_id(id) {
      let r = choose |r: nat| #[trigger] post.task_slab@.contains(r) && post.task_slab.id(r) == id;
      if pre.task_slab@.contains(r) { assert(mid.task_slab@.contains(r) && mid.task_slab.id(r) == id); }
    }
    if mid.task_slab.has_id(id) {
      let r = choose |r: nat| #[trigger] mid.task_slab@.contains(r) && mid.task_slab.id(r) == id;
      assert(post.task_slab@.contains(r) && post.task_slab.id(r) == id);
    }
    if spawns(e, id) { assert(post.task_slab@.contains(taken->0@)); }
  }
  assert forall |id: TID| #[trigger] (post.logged())(id) <==> logged(id) || spawns(e, id) by { }
  log_ok_after_push(mid, local, logged, post, now, post.logged(), e);
  match taken {
    Some(t) => {
      assert(ids(get_joined(e)) =~= seq![t.id()]);
      if is_look_first(e) {
        assert(post.queue() =~= seq![t.id()] + mid.queue());
        assert(drop_n(post.queue(), 1) =~= mid.queue());
        assert(post.queue()[0] == t.id());
      } else {
        assert(post.queue() =~= mid.queue().push(t.id()));
      }
    },
    None => {
      assert(ids(get_joined(e)) =~= Seq::empty());
      assert(post.queue() =~= mid.queue());
    },
  }
}

proof fn spawned_in_sum(a: Seq<Entry>, b: Seq<Entry>, id: TID)
  ensures
    spawned_in(a + b, id) <==> spawned_in(a, id) || spawned_in(b, id),
{
  let q = a + b;
  if spawned_in(q, id) {
    let i = choose |i: int| 0 <= i < q.len() && (#[trigger] q[i]).spawned && q[i].id == id;
    if i < a.len() { assert(a[i] == q[i]); } else { assert(b[i - a.len()] == q[i]); }
  }
  if spawned_in(a, id) {
    let i = choose |i: int| 0 <= i < a.len() && (#[trigger] a[i]).spawned && a[i].id == id;
    assert(q[i] == a[i]);
  }
  if spawned_in(b, id) {
    let i = choose |i: int| 0 <= i < b.len() && (#[trigger] b[i]).spawned && b[i].id == id;
    assert(q[a.len() + i] == b[i]);
  }
}

/// The entries of the local queue are as before a task from the global queue became live: its
/// ID is none of theirs, as the log names those.
proof fn accepted_is_not_queued(pre: Executor, slab: LiveTasks, t: Turn)
  requires
    pre.inv(),
    !pre.ids@@.contains(t.id()),
    slab@ == pre.task_slab@.insert(t@),
    slab.keeps(pre.task_slab),
    slab.id(t@) == t.id(),
    !pre.task_slab@.contains(t@),
  ensures
    slab.names(pre.local@.value().queue()),
{
  let local = pre.local@.value();
  let q = local.queue();
  assert forall |i: int| 0 <= i < q.len() implies slab.names_one(#[trigger] q[i]) by {
    assert(pre.task_slab.names_one(q[i]));
    if q[i].spawned {
      assert(spawned_in(q, q[i].id));
      assert(pre.live(local, q[i].id));
      assert((pre.logged())(q[i].id));
      if slab.has_id(q[i].id) {
        let r = choose |r: nat| #[trigger] slab@.contains(r) && slab.id(r) == q[i].id;
        assert(pre.task_slab@.contains(r) && pre.task_slab.id(r) == q[i].id);
      }
    }
  }
}

impl Executor {
  /// Logs the tasks that joined the local queue since the last event, if there are any.
  pub fn log_wakes(&mut self)
    requires
      old(self).inv(),
    ensures
      final(self).inv(),
      final(self).same_tasks(*old(self)),
      grows_by(old(self).log@, final(self).log@, is_prep()),
      final(self).queue().len() >= old(self).queue().len(),
  {
    self.wake_ctx.local()
      .look(&self.task_slab, Tracked(self.local.borrow_mut()), Tracked(self.ids.borrow_mut()));
    let ghost joined = joined_of(self.local@.value().since(old(self).local@.value()));
    self.log = Ghost(with_wakes(self.log@, joined));
    proof { inv_after_wakes(*old(self), *self, self.local@.value(), self.logged()); }
  }

  /// Takes one task out of the global queue. If it was the turn to look there `first`, the task
  /// comes back for a poll. Otherwise it joins the local queue.
  pub(super) fn take_one(&mut self, first: bool) -> (r: Look)
    requires
      old(self).inv(),
      first ==> old(self).turns_left == 0,
    ensures
      final(self).same_numbers(*old(self)),
      final(self).sleep == old(self).sleep,
      grows_by(old(self).log@, final(self).log@, is_prep()),
      final(self).log@.len() > old(self).log@.len(),
      is_take_global(final(self).log@.last()),
      first ==> final(self).turns_left == final(self).look_interval,
      !first ==> final(self).turns_left == old(self).turns_left,
      match r {
        Look::Next(p) => first && final(self).is_live(p)
          && final(self).inv_with(drop_n(final(self).queue(), 1))
          && poll_ok_at(final(self).log@, final(self).log@.len() as int, p.ghost_id@, 1),
        _ => final(self).inv() && final(self).queue().len() >= old(self).queue().len(),
      },
  {
    let arrival = self.receiver.take(Tracked(self.global.borrow_mut()));
    let ghost entry = entry_of(arrival);
    let was_empty = arrival.is_none();
    let turn = match arrival {
      None => None,
      Some(Arrival::New(new)) => {
        let new = new.log_spawn(Tracked(self.ids.borrow_mut()));
        Some(self.task_slab.accept(new, Tracked(self.turn.borrow_mut())))
      },
      Some(Arrival::Woken(turn)) | Some(Arrival::Yielded(turn)) => {
        Some(self.task_slab.resume(turn, Tracked(self.turn.borrow_mut())))
      },
    };
    // The local queue without this task.
    let ghost mut local = self.local@.value();
    let ghost before = old(self).local@.value();
    let ghost taken = turn;
    let ghost (seen1, ids1) = (self.local@, self.ids@);
    proof {
      if local == before { before.lemma_extends_self(); assert(local.since(before) =~= Seq::empty()); }
      if entry is Some && entry->0.how is Spawned {
        assert(old(self).task_slab.names(before.queue()));
        accepted_is_not_queued(*old(self), self.task_slab, taken->0);
      }
      assert(self.task_slab.names(local.queue()));
    }
    let mut next = None;
    if let Some(turn) = turn {
      let ghost id = turn.id();
      if first {
        next = Some(IdPair { exec_id: turn, ghost_id: Ghost(id) });
      } else {
        turn.requeue(
          &self.task_slab, Tracked(self.turn.borrow_mut()), Tracked(self.local.borrow_mut()), Tracked(self.ids.borrow_mut()));
        proof {
          let after = self.local@.value();
          let mid = local;
          let last = Entry { addr: taken->0@, id, spawned: false };
          local = Joins { history: after.history.drop_last(), taken: after.taken };
          after.lemma_without_last(mid);
          local.lemma_extends_trans(mid, before);
          assert(after == local.push(last));
          assert(after.queue() =~= local.queue().push(last));
          let (q, q1) = (local.queue(), after.queue());
          assert forall |i: int| 0 <= i < q.len() implies
            self.task_slab.names_one(#[trigger] q[i]) && old(self).task_slab.names_one(q[i]) by {
            assert(q1[i] == q[i]);
            assert(q1[i].differs(q1[q.len() as int]));
            if q[i].spawned && old(self).task_slab.has_id(q[i].id) {
              let r = choose |r: nat| #[trigger] old(self).task_slab@.contains(r) && old(self).task_slab.id(r) == q[i].id;
              assert(self.task_slab@.contains(r) && self.task_slab.id(r) == q[i].id);
            }
          }
          assert forall |i: int, j: int| 0 <= i < j < q.len() implies (#[trigger] q[i]).differs(#[trigger] q[j]) by {
            assert(q1[i].differs(q1[j]));
          }
          let (s1, s2, s3) = (mid.since(before), after.since(mid), local.since(before));
          assert(s1 + s2 =~= s3.push(last)) by {
            assert forall |i: int| 0 <= i < mid.history.len() implies mid.history[i] == after.history[i] by { }
          }
          assert forall |id: TID| #[trigger] spawned_in(s3, id) <==> spawned_in(s1, id) || spawned_in(s2, id) by {
            spawned_in_sum(s1, s2, id);
            spawned_in_sum(s3, seq![last], id);
            assert(s3.push(last) =~= s3 + seq![last]);
            assert(seq![last][0] == last);
          }
          assert(self.turn@@ =~= Set::<nat>::empty());
        }
      }
    }
    if first {
      self.turns_left = self.look_interval;
    }
    let ghost joined = joined_of(local.since(old(self).local@.value()));
    let ghost e = ExecutorEvent::Outbound(OutboundCall::TakeGlobal { entry, first });
    self.log = Ghost(with_wakes(self.log@, joined).push(e));
    proof { inv_after_take(*old(self), *self, e, local, taken); }
    match next {
      Some(p) => Look::Next(p),
      None => if was_empty { Look::Nothing } else { Look::Taken },
    }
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

  /// Before the executor goes away: drops the tasks, and empties the local queue, which
  /// would otherwise keep them and `wake_ctx` alive. Nothing can fill it again.
  pub fn shut_down(&mut self)
    requires
      old(self).inv(),
  {
    // Dropped last: destructors of futures run user code, which may panic.
    let _tasks = self.task_slab.shut_down(
      &self.wake_ctx, Tracked(self.local.borrow_mut()));
  }
}

} // end verus!
