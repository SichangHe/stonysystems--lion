use crate::types::{Entry, IdPair, Joins, Popped, TID};
#[cfg(verus_keep_ghost)]
use crate::types::queues::{joined_of, spawned_in};
use crate::spec::log::*;
use crate::spec::fifo_queue::*;
use crate::proof::invariants::*;
use crate::proof::log_steps::*;
use super::Executor;
use super::ext::Look;
use super::inv::*;
use vstd::prelude::*;
use vstd::tokens::{UniqueValueToken, ValueToken};

verus! {

/// The first task leaves the local queue. If it was new, it is live now.
proof fn inv_after_pop(pre: Executor, post: Executor, now: Joins, entry: Entry)
  requires
    pre.log_ok(now, pre.logged()),
    pre.queue_ok(now, pre.queue()),
    now.queue().len() > 0 && now.queue()[0] == entry,
    pre.local@.value() == now.pop() && now.pop().queue() == now.queue().drop_first(),
    post == (Executor { task_slab: post.task_slab, turn: post.turn, ..pre }),
    post.parts_ok(),
    if entry.spawned {
      &&& !pre.task_slab@.contains(entry.addr) && post.task_slab@ == pre.task_slab@.insert(entry.addr)
      &&& post.task_slab.keeps(pre.task_slab) && post.task_slab.id(entry.addr) == entry.id
    } else {
      post.task_slab == pre.task_slab
    },
    post.task_slab.yielded() == pre.task_slab.yielded(),
  ensures
    post.inv_with(drop_n(post.queue(), 1)),
    poll_ok_at(post.log@, post.log@.len() as int, entry.id, 1),
    post.task_slab@.contains(entry.addr) && post.task_slab.id(entry.addr) == entry.id,
{
  let (q0, q) = (now.queue(), now.pop().queue());
  let queue = pre.queue();
  assert(pre.task_slab.names_one(q0[0]));
  assert(queue[0] == entry.id);
  assert forall |i: int| 0 <= i < q.len() implies #[trigger] q[i] == q0[i + 1] by { }
  assert(ids(joined_of(q)) =~= drop_n(queue, 1));
  assert forall |id: TID| #[trigger] spawned_in(q0, id) <==> spawned_in(q, id) || (entry.spawned && entry.id == id) by {
    if spawned_in(q0, id) {
      let i = choose |i: int| 0 <= i < q0.len() && (#[trigger] q0[i]).spawned && q0[i].id == id;
      if i > 0 { assert(q[i - 1] == q0[i]); }
    }
    if spawned_in(q, id) {
      let i = choose |i: int| 0 <= i < q.len() && (#[trigger] q[i]).spawned && q[i].id == id;
      assert(q0[i + 1] == q[i]);
    }
  }
  assert forall |id: TID| #[trigger] post.task_slab.has_id(id) <==>
    pre.task_slab.has_id(id) || (entry.spawned && entry.id == id) by {
    if post.task_slab.has_id(id) {
      let r = choose |r: nat| #[trigger] post.task_slab@.contains(r) && post.task_slab.id(r) == id;
      if r != entry.addr || !entry.spawned { assert(pre.task_slab@.contains(r) && pre.task_slab.id(r) == id); }
    }
    if pre.task_slab.has_id(id) {
      let r = choose |r: nat| #[trigger] pre.task_slab@.contains(r) && pre.task_slab.id(r) == id;
      assert(post.task_slab@.contains(r) && post.task_slab.id(r) == id);
    }
    if entry.spawned && entry.id == id { assert(post.task_slab@.contains(entry.addr)); }
  }
  assert forall |id: TID| #[trigger] post.live(now.pop(), id) <==> pre.live(now, id) by { }
  assert(post.logged() =~= pre.logged());
  assert forall |i: int| 0 <= i < q.len() implies post.task_slab.names_one(#[trigger] q[i]) by {
    assert(q0[0].differs(q0[i + 1]));
    assert(pre.task_slab.names_one(q0[i + 1]));
  }
  assert forall |i: int, j: int| 0 <= i < j < q.len() implies (#[trigger] q[i]).differs(#[trigger] q[j]) by {
    assert(q0[i + 1].differs(q0[j + 1]));
  }
}

impl Executor {
  /// Pops the next task of the local queue. Every entry is unfinished, so its poll uses up exactly one
  /// entry of `queue()`. First logs the tasks that joined since the last event, if there are any.
  fn pop_current(&mut self) -> (ret: Option<IdPair>)
    requires
      old(self).inv(),
    ensures
      final(self).same_numbers(*old(self)),
      final(self).turns_left == old(self).turns_left,
      grows_by(old(self).log@, final(self).log@, is_prep()),
      old(self).queue().len() > 0 ==> ret is Some,
      match ret {
        Some(p) => final(self).is_live(p)
          && final(self).inv_with(drop_n(final(self).queue(), 1))
          && poll_ok_at(final(self).log@, final(self).log@.len() as int, p.ghost_id@, 1),
        None => final(self).inv() && final(self).queue().len() == 0,
      },
  {
    let local = self.wake_ctx.local();
    let popped = local.pop_front(
      &self.task_slab, Tracked(self.local.borrow_mut()), Tracked(self.ids.borrow_mut()), Tracked(self.turn.borrow_mut()));
    // The queue just before the pop.
    let ghost now = match popped {
      Some(_) => Joins { history: self.local@.value().history, taken: old(self).local@.value().taken },
      None => self.local@.value(),
    };
    self.log = Ghost(with_wakes(self.log@, joined_of(now.since(old(self).local@.value()))));
    let ghost mid = *self;
    proof {
      let post = Executor { turn: old(self).turn, ..*self };
      inv_after_wakes(*old(self), post, now, self.logged());
      assert(ids(joined_of(now.queue())).len() == now.queue().len());
      assert forall |id: TID| #[trigger] self.live(now, id) <==> post.live(now, id) by { }
      assert(self.logged() =~= post.logged());
      assert(self.log_ok(now, self.logged()));
    }
    let popped = popped?;
    let ghost entry = popped.entry();
    let ticket = match popped {
      Popped::Woken(ticket) => ticket,
      Popped::New(new) => self.task_slab.accept(new, Tracked(self.turn.borrow_mut())),
    };
    proof { inv_after_pop(mid, *self, now, entry); }
    Some(IdPair { exec_id: ticket, ghost_id: Ghost(entry.id) })
  }

  /// Moves a batch from the global queue to the local one. Returns whether the global queue was
  /// seen empty.
  pub(super) fn take_batch(&mut self) -> (is_empty: bool)
    requires
      old(self).inv(),
    ensures
      final(self).inv(),
      final(self).same_numbers(*old(self)),
      final(self).turns_left == old(self).turns_left,
      final(self).sleep == old(self).sleep,
      grows_by(old(self).log@, final(self).log@, is_prep()),
      final(self).log@.len() > old(self).log@.len(),
      is_take_global(final(self).log@.last()),
      final(self).queue().len() >= old(self).queue().len(),
  {
    let mut n: usize = 0;
    // The share of one worker is all that wait: `(waiting >> 0) + 1` is more than there are.
    while n < self.batch
      invariant
        n <= self.batch,
        self.batch >= 1,
        self.inv(),
        self.same_numbers(*old(self)),
        self.turns_left == old(self).turns_left,
        self.sleep == old(self).sleep,
        grows_by(old(self).log@, self.log@, is_prep()),
        n > 0 ==> self.log@.len() > old(self).log@.len() && is_take_global(self.log@.last()),
        self.queue().len() >= old(self).queue().len(),
      decreases self.batch - n,
    {
      let ghost pre = self.log@;
      let look = self.take_one(false);
      proof { grows_trans(old(self).log@, pre, self.log@, is_prep(), is_prep()); }
      if let Look::Nothing = look {
        return true;
      }
      n += 1;
    }
    false
  }

  /// The task to poll in this turn, if there is one, as Tokio chooses it.
  pub fn next_task(&mut self) -> (result: Option<IdPair>)
    requires
      old(self).inv(),
    ensures
      final(self).same_numbers(*old(self)),
      grows_by(old(self).log@, final(self).log@, is_prep()),
      old(self).queue().len() > 0 ==> result is Some,
      match result {
        Some(p) => final(self).is_live(p)
          && final(self).turns_left > 0
          && final(self).inv_with(drop_n(final(self).queue(), 1))
          && poll_ok_at(final(self).log@, final(self).log@.len() as int, p.ghost_id@, 1),
        None => final(self).inv()
          && looks_in_vain_between(final(self).log@, old(self).log@.len() as int, final(self).log@.len() as int),
      },
  {
    // TODO: slow if other threads spawn or wake many tasks while local ones keep the worker busy:
    // one of them per `look_interval` turns, about 1.2 us each with 100 busy tasks, 4 to 12 times
    // the cost before there was one global queue. Better: take turns between the global and the
    // local queue in proportion to how many wait in each. Of the proofs, `looks_first_often` and
    // `looks_first_rarely` depend on this.
    if self.turns_left == 0 {
      if let Look::Next(p) = self.take_one(true) {
        return Some(p);
      }
    }
    let ghost l1 = self.log@;
    let next = self.pop_current();
    proof { grows_trans(old(self).log@, l1, self.log@, is_prep(), is_prep()); }
    if next.is_some() {
      return next;
    }
    let ghost l2 = self.log@;
    self.take_batch();
    let ghost l3 = self.log@;
    proof { grows_trans(old(self).log@, l2, l3, is_prep(), is_prep()); }
    let next = self.pop_current();
    proof {
      grows_trans(old(self).log@, l3, self.log@, is_prep(), is_prep());
      if next is None {
        queue_grows(l3, self.log@, is_prep());
        fifo_queue_prefix_preserved(l3, self.log@, l3.len() as int);
        assert(is_take_global_at(self.log@, l3.len() - 1));
      }
    }
    next
  }
}

} // end verus!
