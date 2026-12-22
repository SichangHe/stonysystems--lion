//! The executor's own queue of tickets, for tasks in its live set only. It answers for every
//! ticket it took in until the task's poll has ended.

use vstd::prelude::*;
use vstd::tokens::{InstanceId, UniqueValueToken, ValueToken};
use super::task::{LiveTasks, TaskRef, Ticket, Turn};
use super::task_state::{Holder, TaskSm, TicketSet};
use crate::collections::VecDeque;

verus! {

pub struct LocalQueue {
  queue: VecDeque<TaskRef>,
  /// The ticket of each entry, by address.
  tickets: Tracked<Map<nat, TaskSm::ticket>>,
  /// The tasks in `queue`, and the one being polled.
  set: Tracked<TicketSet>,
}

/// The addresses of the tasks.
impl View for LocalQueue {
  type V = Seq<nat>;

  closed spec fn view(&self) -> Seq<nat> {
    self.queue@
  }
}

impl LocalQueue {
  /// Every entry is the only one for its task, and the task is in `live`.
  pub closed spec fn wf(self, live: LiveTasks) -> bool {
    &&& self@.no_duplicates()
    &&& forall |r: nat| #[trigger] self.tickets@.contains_key(r) <==> self@.contains(r)
    &&& forall |r: nat| #[trigger] self.tickets@.contains_key(r) ==>
          live@.contains(r) && self.tickets@[r].instance_id() == live.sm_id(r)
          && self.tickets@[r].value() == self.holder()
    &&& forall |r: nat| #[trigger] self@.contains(r) ==> self.set@@.contains(r)
  }

  /// What the tickets of this queue say.
  pub closed spec fn holder(self) -> Holder {
    Some(self.set@.id())
  }

  /// Every ticket taken in is still here or used up.
  pub closed spec fn no_turn(self) -> bool {
    forall |r: nat| #[trigger] self.set@@.contains(r) ==> self@.contains(r)
  }

  /// The same, but for the ticket of `r`, which is out for a poll.
  pub closed spec fn has_turn(self, r: nat) -> bool {
    &&& !self@.contains(r)
    &&& forall |x: nat| #[trigger] self.set@@.contains(x) ==> x == r || self@.contains(x)
  }

  /// Lends out the set for the poll of `r`, which must take `r` off it.
  #[inline(always)]
  pub fn lend_set(&mut self, live: Ghost<LiveTasks>, r: Ghost<nat>) -> (set: Tracked<&mut TicketSet>)
    requires
      old(self).wf(live@),
      old(self).has_turn(r@),
    ensures
      Some(set@.id()) == old(self).holder(),
      final(set@).id() == set@.id() && final(set@)@ == set@@.remove(r@) ==> {
        &&& final(self).wf(live@)
        &&& final(self).no_turn()
        &&& final(self)@ == old(self)@
      },
  {
    Tracked(self.set.borrow_mut())
  }

  pub proof fn lemma_live(self, live: LiveTasks)
    requires self.wf(live),
    ensures
      self@.no_duplicates(),
      forall |k: int| 0 <= k < self@.len() ==> live@.contains(#[trigger] self@[k]),
  {
    assert forall |k: int| 0 <= k < self@.len() implies live@.contains(#[trigger] self@[k]) by {
      assert(self@.contains(self@[k]));
      assert(self.tickets@.contains_key(self@[k]));
    }
  }

  /// The queue stays valid while its own tasks stay in the live set.
  pub proof fn lemma_live_changed(self, old_live: LiveTasks, live: LiveTasks)
    requires
      self.wf(old_live),
      forall |r: nat| self@.contains(r) && old_live@.contains(r) ==>
        #[trigger] live@.contains(r) && live.sm_id(r) == old_live.sm_id(r),
    ensures
      self.wf(live),
  {
    assert forall |r: nat| #[trigger] self.tickets@.contains_key(r) implies
      live@.contains(r) && self.tickets@[r].instance_id() == live.sm_id(r)
      && self.tickets@[r].value() == self.holder() by {
      assert(self@.contains(r) && old_live@.contains(r));
    }
  }

  pub fn new(live: Ghost<LiveTasks>) -> (r: Self)
    ensures
      r.wf(live@),
      r@ == Seq::<nat>::empty(),
      r.no_turn(),
  {
    let tracked (set, _) = TicketSet::new(Set::empty());
    LocalQueue { queue: VecDeque::new(), tickets: Tracked(Map::tracked_empty()), set: Tracked(set) }
  }

  pub fn len(&self) -> (r: usize)
    ensures r == self@.len(),
  {
    self.queue.len()
  }

  pub fn push_back(&mut self, ticket: Ticket, live: &LiveTasks)
    requires
      live.wf(),
      old(self).wf(*live),
      old(self).no_turn(),
      live@.contains(ticket@),
      ticket.sm_id() == live.sm_id(ticket@),
    ensures
      final(self).wf(*live),
      final(self).no_turn(),
      final(self)@ == old(self)@.push(ticket@),
  {
    let ghost r = ticket@;
    let (task, Tracked(mut token)) = ticket.split();
    proof {
      if self.tickets@.contains_key(r) {
        token.unique(self.tickets.borrow().tracked_borrow(r));
      }
    }
    let Tracked(token) = live.list_ticket(&task, Tracked(token), Tracked(self.set.borrow_mut()));
    proof { self.tickets.borrow_mut().tracked_insert(r, token); }
    self.queue.push_back(task);
    proof {
      let (q, q0) = (self@, old(self)@);
      assert(q == q0.push(r));
      assert(q[q0.len() as int] == r);
      assert forall |x: nat| q.contains(x) <==> x == r || q0.contains(x) by {
        if q0.contains(x) {
          let k = choose |k: int| 0 <= k < q0.len() && q0[k] == x;
          assert(q[k] == x);
        }
      }
      assert(!q0.contains(r));
      assert forall |i: int, j: int| 0 <= i < q.len() && 0 <= j < q.len() && i != j implies q[i] != q[j] by {
        if i < q0.len() { assert(q0.contains(q0[i])); }
        if j < q0.len() { assert(q0.contains(q0[j])); }
      }
    }
  }

  pub fn pop_front(&mut self, live: &LiveTasks) -> (r: Option<Turn>)
    requires
      live.wf(),
      old(self).wf(*live),
      old(self).no_turn(),
    ensures
      final(self).wf(*live),
      match r {
        Some(ticket) => old(self)@.len() > 0
          && ticket@ == old(self)@[0]
          && final(self)@ == old(self)@.subrange(1, old(self)@.len() as int)
          && !final(self)@.contains(ticket@)
          && final(self).has_turn(ticket@)
          && ticket.holder() == final(self).holder()
          && live@.contains(ticket@),
        None => old(self)@.len() == 0 && *final(self) == *old(self),
      },
  {
    if self.queue.len() == 0 {
      return None;
    }
    let ghost r = self@[0];
    assert(self@.contains(r));
    assert(self.tickets@.contains_key(r));
    let task = self.queue.pop_front()?;
    proof { live.lemma_same_sm(&task); }
    let tracked token = self.tickets.borrow_mut().tracked_remove(r);
    proof {
      let (q, q0) = (self@, old(self)@);
      assert forall |x: nat| q.contains(x) <==> x != r && q0.contains(x) by {
        if q.contains(x) {
          let k = choose |k: int| 0 <= k < q.len() && q[k] == x;
          assert(q0[k + 1] == x);
        }
        if x != r && q0.contains(x) {
          let k = choose |k: int| 0 <= k < q0.len() && q0[k] == x;
          assert(q[k - 1] == x);
        }
      }
    }
    Some(Turn::new(task, Tracked(token)))
  }
}

}
