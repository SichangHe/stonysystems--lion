use crate::types::{Seen, Turn};
#[cfg(verus_keep_ghost)]
use crate::types::queue_state::joined_of;
use crate::spec::log::*;
use crate::spec::fifo_queue::*;
use crate::proof::log_steps::*;
use super::Executor;
use super::inv::*;
use vstd::prelude::*;
use vstd::tokens::ValueToken;

verus! {

/// The first task leaves the queue.
proof fn inv_after_pop(pre: Executor, post: Executor, turn: Turn)
  requires
    pre.inv(),
    ({
      let queue = pre.seen@.value().queue;
      &&& queue.len() > 0 && queue[0].id == turn.id()
      &&& post.seen@.value() == (Seen {
        log: pre.seen@.value().log, queue: queue.drop_first(), polling: Some(turn.header()),
      })
    }),
    post == (Executor { seen: post.seen, ..pre }),
    post.seen@.instance_id() == pre.seen@.instance_id(),
    turn.wf() && turn.pollable(),
  ensures
    post.inv_with(drop_n(post.queue(), 1)),
    poll_ok_at(post.log@, post.log@.len() as int, turn.id(), 1),
    post.polls(turn),
{
  let (q0, q) = (pre.seen@.value().queue, post.seen@.value().queue);
  let queue = pre.queue();
  assert(ids(joined_of(q0)).len() == q0.len());
  assert(queue[0] == turn.id());
  assert forall |i: int| 0 <= i < q.len() implies #[trigger] q[i] == q0[i + 1] by { }
  assert(ids(joined_of(q)) =~= drop_n(queue, 1));
  assert forall |id| #[trigger] post.live(id) <==> spawned(post.log@, id) && !finished(post.log@, id) by {
    assert(pre.live(id) <==> spawned(pre.log@, id) && !finished(pre.log@, id));
  }
  assert forall |id| #[trigger] spawned(post.log@, id) <==> post.ids@@.contains(id) by {
    assert(spawned(pre.log@, id) <==> pre.ids@@.contains(id));
  }
  assert forall |i: int| 0 <= i < q.len() implies (#[trigger] q[i]).id != turn.id() by {
    assert(q0[0].id != q0[i + 1].id);
  }
  assert forall |i: int, j: int| 0 <= i < j < q.len() implies (#[trigger] q[i]).id != (#[trigger] q[j]).id by {
    assert(q0[i + 1].id != q0[j + 1].id);
  }
}

impl Executor {
  /// The task to poll in this turn: the first in the queue, if there is one. Its poll uses up
  /// exactly one entry of `queue()`. First logs what came into the queue since the last look.
  pub fn next_task(&mut self) -> (ret: Option<Turn>)
    requires
      old(self).inv(),
    ensures
      final(self).event_interval == old(self).event_interval,
      final(self).wake_ctx.ids() == old(self).wake_ctx.ids(),
      old(self).queue().len() > 0 ==> ret is Some,
      match ret {
        Some(turn) => final(self).polls(turn)
          && final(self).inv_with(drop_n(final(self).queue(), 1))
          && grows_by(old(self).log@, final(self).log@, is_prep())
          && poll_ok_at(final(self).log@, final(self).log@.len() as int, turn.id(), 1),
        None => final(self).inv()
          && final(self).log@.len() > old(self).log@.len()
          && grows_by(old(self).log@, final(self).log@.drop_last(), is_prep())
          && is_found_empty(final(self).log@.last()),
      },
  {
    let mut locked = self.wake_ctx.queue().lock();
    locked.look(Tracked(self.seen.borrow_mut()), Tracked(self.ids.borrow_mut()));
    self.log = Ghost(with_news(self.log@, self.seen@.value().news(old(self).seen@.value())));
    proof {
      inv_after_look(*old(self), *self);
    }
    let ghost mid = *self;
    let turn = locked.pop_front(Tracked(self.seen.borrow_mut()));
    locked.unlock();
    proof { assert(ids(joined_of(mid.seen@.value().queue)).len() == mid.seen@.value().queue.len()); }
    let Some(turn) = turn else {
      let ghost pre = *self;
      self.found_empty_action();
      proof {
        inv_after_quiet_event(pre, *self, self.log@.last());
        assert(self.log@.drop_last() =~= mid.log@);
      }
      return None;
    };
    proof { inv_after_pop(mid, *self, turn); }
    Some(turn)
  }
}

} // end verus!
