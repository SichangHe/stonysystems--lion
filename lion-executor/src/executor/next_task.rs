use crate::types::{Entry, IdPair, Popped, Seen, TID};
#[cfg(verus_keep_ghost)]
use crate::types::queue_state::{joined_of, spawned_in};
use crate::spec::log::*;
use crate::spec::fifo_queue::*;
use crate::proof::log_steps::*;
use super::Executor;
use super::inv::*;
use vstd::prelude::*;
use vstd::tokens::ValueToken;

verus! {

/// The first task leaves the queue. If it was new, it is live now.
proof fn inv_after_pop(pre: Executor, post: Executor, entry: Entry)
  requires
    pre.inv(),
    ({
      let queue = pre.seen@.value().queue;
      &&& queue.len() > 0 && queue[0] == entry
      &&& post.seen@.value() == (Seen { log: pre.seen@.value().log, queue: queue.drop_first(), over: pre.seen@.value().over })
    }),
    post == (Executor { live_tasks: post.live_tasks, turn: post.turn, seen: post.seen, ..pre }),
    post.parts_ok(),
    if entry.spawned {
      &&& !pre.live_tasks@.contains(entry.addr) && post.live_tasks@ == pre.live_tasks@.insert(entry.addr)
      &&& post.live_tasks.keeps(pre.live_tasks) && post.live_tasks.id(entry.addr) == entry.id
    } else {
      post.live_tasks == pre.live_tasks
    },
  ensures
    post.inv_with(drop_n(post.queue(), 1)),
    poll_ok_at(post.log@, post.log@.len() as int, entry.id, 1),
    post.live_tasks@.contains(entry.addr) && post.live_tasks.id(entry.addr) == entry.id,
    forall |i: int| 0 <= i < post.seen@.value().queue.len() ==>
      (#[trigger] post.seen@.value().queue[i]).addr != entry.addr,
{
  let (q0, q) = (pre.seen@.value().queue, post.seen@.value().queue);
  let queue = pre.queue();
  assert(ids(joined_of(q0)).len() == q0.len());
  assert(pre.live_tasks.names_one(q0[0]));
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
  assert forall |id: TID| #[trigger] post.live_tasks.has_id(id) <==>
    pre.live_tasks.has_id(id) || (entry.spawned && entry.id == id) by {
    if post.live_tasks.has_id(id) {
      let r = choose |r: nat| #[trigger] post.live_tasks@.contains(r) && post.live_tasks.id(r) == id;
      if r != entry.addr || !entry.spawned { assert(pre.live_tasks@.contains(r) && pre.live_tasks.id(r) == id); }
    }
    if pre.live_tasks.has_id(id) {
      let r = choose |r: nat| #[trigger] pre.live_tasks@.contains(r) && pre.live_tasks.id(r) == id;
      assert(post.live_tasks@.contains(r) && post.live_tasks.id(r) == id);
    }
    if entry.spawned && entry.id == id { assert(post.live_tasks@.contains(entry.addr)); }
  }
  assert forall |id: TID| #[trigger] post.live(id) <==> pre.live(id) by { }
  assert forall |i: int| 0 <= i < q.len() implies post.live_tasks.names_one(#[trigger] q[i]) by {
    assert(q0[0].differs(q0[i + 1]));
    assert(pre.live_tasks.names_one(q0[i + 1]));
  }
  assert forall |i: int| 0 <= i < q.len() implies (#[trigger] q[i]).addr != entry.addr by {
    assert(q0[0].differs(q0[i + 1]));
  }
  assert forall |i: int, j: int| 0 <= i < j < q.len() implies (#[trigger] q[i]).differs(#[trigger] q[j]) by {
    assert(q0[i + 1].differs(q0[j + 1]));
  }
}

impl Executor {
  /// The task to poll in this turn: the first in the queue, if there is one. Its poll uses up
  /// exactly one entry of `queue()`. First logs what came into the queue since the last look.
  pub fn next_task(&mut self) -> (ret: Option<IdPair>)
    requires
      old(self).inv(),
    ensures
      final(self).event_interval == old(self).event_interval,
      final(self).wake_ctx.ids() == old(self).wake_ctx.ids(),
      old(self).queue().len() > 0 ==> ret is Some,
      match ret {
        Some(p) => final(self).is_live(p)
          && final(self).inv_with(drop_n(final(self).queue(), 1))
          && grows_by(old(self).log@, final(self).log@, is_prep())
          && poll_ok_at(final(self).log@, final(self).log@.len() as int, p.ghost_id@, 1),
        None => final(self).inv()
          && final(self).log@.len() > old(self).log@.len()
          && grows_by(old(self).log@, final(self).log@.drop_last(), is_prep())
          && is_found_empty(final(self).log@.last()),
      },
  {
    let mut locked = self.wake_ctx.queue().lock();
    locked.look(&self.live_tasks, Tracked(self.seen.borrow_mut()), Tracked(self.ids.borrow_mut()));
    self.log = Ghost(with_news(self.log@, self.seen@.value().news(old(self).seen@.value())));
    proof {
      inv_after_look(*old(self), *self);
    }
    let ghost mid = *self;
    let popped = locked.pop_front(&self.live_tasks, Tracked(self.seen.borrow_mut()), Tracked(self.turn.borrow_mut()));
    locked.unlock();
    proof { assert(ids(joined_of(mid.seen@.value().queue)).len() == mid.seen@.value().queue.len()); }
    let Some(popped) = popped else {
      let ghost pre = *self;
      self.found_empty_action();
      proof {
        inv_after_quiet_event(pre, *self, self.log@.last());
        assert(self.log@.drop_last() =~= mid.log@);
      }
      return None;
    };
    let ghost entry = popped.entry();
    let ticket = match popped {
      Popped::Woken(ticket) => ticket,
      Popped::New(new) => self.live_tasks.accept(new, Tracked(self.turn.borrow_mut())),
    };
    proof { inv_after_pop(mid, *self, entry); }
    Some(IdPair { exec_id: ticket, ghost_id: Ghost(entry.id) })
  }
}

} // end verus!
