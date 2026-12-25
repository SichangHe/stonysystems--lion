//! How a worker steals. It takes two holds: `take_loot` on the victim's queue, and `put_loot` on its own.

#[cfg(verus_keep_ghost)]
use crate::proof::invariants::finds_empty_between;
use crate::proof::log_steps::*;
use crate::spec::fifo_queue::*;
use crate::spec::log::*;
use crate::types::queues::Loot;
#[cfg(verus_keep_ghost)]
use crate::proof::invariants::found_empty_in_tick;
#[cfg(verus_keep_ghost)]
use crate::types::queue_state::{live_after, spawned_in, spawned_one_more};
#[cfg(verus_keep_ghost)]
use crate::types::queues::all_live;
use crate::types::{Ended, QueueSm, Turn, TID};
use super::inv::*;
#[cfg(verus_keep_ghost)]
use super::next_task::with_ended;
use super::Executor;
use vstd::prelude::*;
use vstd::tokens::ValueToken;

verus! {

/// The log after a steal.
proof fn open_after_theft(pre: Executor, post: Executor, turn: Turn, e: QueueEvent)
  requires
    pre.inv(),
    e matches QueueEvent::StolenFrom { first, .. } && first == turn.id(),
    found_empty_in_tick(pre.log@, pre.log@.len() as int),
    post == (Executor { seen: post.seen, log: post.log, ..pre }),
    post.log@ == pre.log@.push(ExecutorEvent::Queue(e)),
    post.seen@.instance_id() == pre.seen@.instance_id(),
    turn.wf(),
    ({
      let (old, now) = (pre.seen@.value(), post.seen@.value());
      &&& now.log == old.log.push(e) && now.queue == queue_after(old.queue, e) && now.live == live_after(old.live, e)
      &&& now.polling == Some(turn.header())
      &&& all_live(now.queue, now.live)
      &&& now.live.contains(turn.id()) && !now.queue.contains(turn.id())
      &&& now.live.disjoint(pre.ids@.finished())
    }),
  ensures
    post.is_open(turn),
{
  let ev = ExecutorEvent::Queue(e);
  after_push(pre.log@, ev);
  assert(thief_ok(pre.log@, ev)) by { reveal(thief_ok); }
  steps_ok_after_push(pre.log@, ev);
  let q = post.queue();
  assert(drop_n(q, 0) =~= q);
  assert forall |id: TID| #[trigger] post.ids@@.contains(id) <==> spawned_in(post.seen@.value().log, id) by {
    spawned_one_more(pre.seen@.value().log, e, id);
    assert(pre.ids@@.contains(id) <==> spawned_in(pre.seen@.value().log, id));
  }
  assert forall |id: TID| #[trigger] post.ids@.finished().contains(id) <==> finished(post.log@, id) by {
    assert(pre.ids@.finished().contains(id) <==> finished(pre.log@, id));
  }
}

impl Executor {
  /// It has just found its own queue empty.
  pub open spec fn found_empty(self) -> bool {
    &&& self.seen@.value().found_empty
    &&& self.log@.len() > 0 && is_found_empty(self.log@.last())
  }

  /// The executor is between the two holds of a steal: all is as it was before, but `loot` has its right to go on.
  pub open spec fn carries(self, loot: Loot) -> bool {
    let whole = Executor { seen: Tracked(loot.token()), ..self };
    &&& loot.fits(self.carried@) && loot.thief() == self.wake_ctx.ids()
    &&& whole.inv() && whole.found_empty()
  }

  /// The first hold. TODO: slow: it touches each task that it takes, about two cache misses each. Not measured yet. `None` if
  /// that worker's queue is empty or its first task was stolen too often, or if there is no such worker or it is this one.
  pub fn take_loot(&mut self, victim: u16) -> (r: Option<Tracked<Loot>>)
    requires
      old(self).inv() && old(self).found_empty(),
    ensures
      *final(self) == (Executor { seen: final(self).seen, carried: final(self).carried, ..*old(self) }),
      match r {
        Some(loot) => final(self).carries(loot@) && loot@.victim() == victim,
        None => final(self).seen == old(self).seen,
      },
  {
    let Some(ctx) = self.me.other(victim) else { return None };
    self.carried.clear();
    // The executor's token travels with the loot. Meanwhile the executor has a useless one.
    let tracked (_, _, _, _, _, _, Tracked(mut seen), _, _, _, _) = QueueSm::Instance::initialize();
    proof { vstd::modes::tracked_swap(self.seen.borrow_mut(), &mut seen); }
    let mut locked = ctx.queue().lock();
    #[cfg(feature = "steal-stats")]
    let start = std::time::Instant::now();
    let r = locked.steal_first(&self.me, self.steal_limit, &mut self.carried, Tracked(seen));
    #[cfg(feature = "steal-stats")]
    crate::steal_stats::robbed(self.me.worker(), start, self.carried.len());
    locked.unlock();
    match r {
      Ok(loot) => Some(loot),
      Err(back) => {
        self.seen = back;
        None
      },
    }
  }

  /// The second hold, and the entry in the log. Gives the first of the stolen tasks for its poll.
  pub fn put_loot(&mut self, loot: Tracked<Loot>) -> (turn: Turn)
    requires
      old(self).carries(loot@),
    ensures
      final(self).event_interval == old(self).event_interval,
      final(self).wake_ctx.ids() == old(self).wake_ctx.ids(),
      final(self).is_open(turn) && turn.pollable(),
      grows_by(old(self).log@, final(self).log@, in_loop()),
      n_polls(final(self).log@) == n_polls(old(self).log@),
      ends_with_theft(final(self).log@),
      final(self).log@.last()->Queue_0->victim == loot@.victim(),
  {
    let ghost pre = Executor { seen: Tracked(loot@.token()), ..*self };
    let ghost gone = loot@;
    let mut locked = self.wake_ctx.queue().lock();
    let (turn, Tracked(seen), Ghost(looked)) = locked.put_stolen(&mut self.carried, loot, Tracked(self.ids.borrow_mut()));
    let ghost e = QueueEvent::StolenFrom { first: turn.id(), rest: gone.ids().skip(1), victim: gone.victim() };
    self.log = Ghost(with_news(self.log@, looked.value().news(pre.seen@.value())));
    let ghost mid = Executor { seen: Tracked(looked), ..*self };
    proof {
      self.seen = Tracked(seen);
      let pre = Executor { carried: self.carried, ..pre };
      assert(pre.inv());
      inv_after_look(pre, mid);
    }
    // Still in this hold.
    self.log = Ghost(self.log@.push(ExecutorEvent::Queue(e)));
    locked.unlock();
    proof {
      let (l0, l1, l2) = (pre.log@, mid.log@, self.log@);
      let p = l0.len() - 1;
      assert(l1[p] == l0[p]) by { assert(l0[p] == l1.subrange(0, l0.len() as int)[p]); }
      assert(is_found_empty_at(l1, p));
      assert forall |k: int| p < k < l1.len() implies !is_tick_begin_at(l1, k) by { assert(is_prep()(l1[k])); }
      assert(found_empty_in_tick(l1, l1.len() as int));
      open_after_theft(mid, *self, turn, e);
      queue_grows(l0, l1, is_prep());
      after_push(l1, l2.last());
      assert(grows_by(l1, l2, in_loop()));
      grows_trans(l0, l1, l2, is_prep(), in_loop());
    }
    turn
  }

  /// If the last look saw a task: tries all other workers once, from a random one on. Gives the first stolen task for its poll.
  fn steal(&mut self) -> (next: Option<Turn>)
    requires
      old(self).inv() && old(self).found_empty(),
    ensures
      final(self).event_interval == old(self).event_interval,
      final(self).wake_ctx.ids() == old(self).wake_ctx.ids(),
      match next {
        Some(turn) => {
          &&& final(self).is_open(turn) && turn.pollable()
          &&& grows_by(old(self).log@, final(self).log@, in_loop())
          &&& n_polls(final(self).log@) == n_polls(old(self).log@)
        },
        None => final(self).inv() && final(self).log == old(self).log,
      },
  {
    if self.steal_limit == 0 || !self.may_steal { return None; }
    self.may_steal = false;
    let n = self.me.n_workers();
    if n < 2 { return None; }
    self.random = next_random(self.random);
    let mut victim = self.random as usize % n;
    for _i in 0..n
      invariant
        victim < n,
        self.inv() && self.found_empty(),
        self.event_interval == old(self).event_interval,
        self.wake_ctx.ids() == old(self).wake_ctx.ids(),
        self.log == old(self).log,
    {
      // There are at most 2^16 workers.
      if victim <= u16::MAX as usize {
        if let Some(loot) = self.take_loot(victim as u16) { return Some(self.put_loot(loot)); }
      }
      victim = if victim + 1 < n { victim + 1 } else { 0 };
    }
    #[cfg(feature = "steal-stats")]
    crate::steal_stats::searched_in_vain(self.me.worker());
    None
  }

  /// Whether a task waits at another worker that this one would steal now. Takes nothing.
  pub fn sees_loot(&self) -> bool {
    if self.steal_limit == 0 { return false; }
    let n = self.me.n_workers();
    for v in 0..n {
      if v > u16::MAX as usize { return false; }
      if let Some(ctx) = self.me.other(v as u16) {
        let locked = ctx.queue().lock();
        #[cfg(feature = "steal-stats")]
        let start = std::time::Instant::now();
        let has_task = locked.len() > 0;
        #[cfg(feature = "steal-stats")]
        crate::steal_stats::looked(self.me.worker(), start, has_task);
        locked.unlock();
        if has_task { return true; }
      }
    }
    false
  }

  /// `next_task`. If the queue is empty, it may steal.
  pub fn next_turn(&mut self, ended: Option<Ended>, wants_next: bool) -> (next: Option<Turn>)
    requires
      match ended {
        Some(ended) => ended.wf() && old(self).is_open(ended.turn),
        None => old(self).inv(),
      },
    ensures
      final(self).event_interval == old(self).event_interval,
      final(self).wake_ctx.ids() == old(self).wake_ctx.ids(),
      ended is None && wants_next && old(self).queue().len() > 0 ==> next is Some
        || stolen_between(final(self).log@, old(self).log@.len() as int, final(self).log@.len() as int),
      ({
        let l = with_ended(old(self).log@, ended);
        &&& grows_by(l, final(self).log@, in_loop())
        &&& n_polls(final(self).log@) == n_polls(l)
        &&& match next {
          Some(turn) => wants_next && final(self).is_open(turn) && turn.pollable(),
          None => final(self).inv() && (wants_next ==>
            finds_empty_between(final(self).log@, l.len() as int, final(self).log@.len() as int)),
        }
      }),
  {
    let next = self.next_task(ended, wants_next);
    let ghost l = with_ended(old(self).log@, ended);
    let ghost l1 = self.log@;
    proof {
      if next is Some {
        grows_trans(l, l1, l1, is_prep(), in_loop());
        queue_grows(l, l1, is_prep());
      } else if wants_next {
        found_empty_ends(l, l, l1);
      }
    }
    // The poll takes away the mark with which a thief must look: rule 4 of `crew.rs`.
    if next.is_some() { self.may_steal = false; }
    if next.is_some() || !wants_next { return next; }
    let next = self.steal();
    proof { if next is Some { grows_trans(l, l1, self.log@, in_loop(), in_loop()); } }
    next
  }
}

/// `xorshift32`: never 0 unless `x` is.
fn next_random(x: u32) -> u32 {
  let x = x ^ (x << 13);
  let x = x ^ (x >> 17);
  x ^ (x << 5)
}

/// `l2` is `l`, then what joined, and then that the queue was found empty.
proof fn found_empty_ends(l0: Log, l: Log, l2: Log)
  requires
    grows_by(l0, l, in_loop()),
    l2.len() > l.len(),
    grows_by(l, l2.drop_last(), is_prep()),
    is_found_empty(l2.last()),
  ensures
    grows_by(l0, l2, in_loop()),
    n_polls(l2) == n_polls(l),
    finds_empty_between(l2, l0.len() as int, l2.len() as int),
{
  let m = l2.drop_last();
  after_push(m, l2.last());
  assert(m.push(l2.last()) =~= l2);
  queue_grows(l, m, is_prep());
  assert(grows_by(m, l2, in_loop()));
  grows_trans(l, m, l2, is_prep(), in_loop());
  grows_trans(l0, l, l2, in_loop(), in_loop());
  assert(is_found_empty_at(l2, l2.len() - 1));
}

}
