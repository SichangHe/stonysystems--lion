//! The queues of one executor. `LocalQueue` is its own, in polling order. A `WokenQueue` is
//! where wakes leave tasks until the executor looks, a `SharedQueue` where those from other
//! threads do.
//!
//! Each owns a `TaskSet` and answers for every ticket in it: a `WokenQueue` until the local
//! queue takes the ticket, the local queue until the task's poll has ended.

use vstd::cell::pcell::{self, PCell};
use vstd::cell::CellId;
use lion_reactor::lock::{Invariant, Lock};
use vstd::invariant::InvariantPredicate;
use vstd::{open_atomic_invariant, open_local_invariant};
use vstd::prelude::*;
use vstd::raw_ptr::ptr_ref;
use vstd::resource::Loc;
use vstd::thread::{IsThread, ThreadId};
use vstd::tokens::{ElementToken, InstanceId, UniqueValueToken, ValueToken};
use super::task::{drop_ref, LiveTasks, RefToken, TaskRef, Turn};
#[cfg(verus_keep_ghost)]
use super::task_raw::same_address_same_task;
use super::task_raw::TaskHeader;
use super::task_state::*;
use super::waker::WakeQueue;
use crate::collections::VecDeque;

verus! {

pub struct LocalQueue {
  queue: VecDeque<TaskRef>,
  /// The ticket of each entry, by address.
  tickets: Tracked<Map<nat, TaskSm::ticket>>,
  /// The tasks in `queue`, and the one being polled.
  set: Tracked<TaskSet>,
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
    &&& !self@.contains(r) && self.set@@.contains(r)
    &&& forall |x: nat| #[trigger] self.set@@.contains(x) ==> x == r || self@.contains(x)
  }

  /// Lends out the set for one step of `r`: the end of its poll, or its arrival.
  #[inline(always)]
  pub fn lend_set(&mut self, live: Ghost<LiveTasks>, r: Ghost<nat>) -> (set: Tracked<&mut TaskSet>)
    requires
      old(self).wf(live@),
      old(self).has_turn(r@) || old(self).no_turn() && !old(self)@.contains(r@),
    ensures
      Some(set@.id()) == old(self).holder(),
      old(self).no_turn() ==> !set@@.contains(r@),
      final(set@).id() == set@.id() ==> {
        &&& final(self).holder() == old(self).holder()
        &&& final(self)@ == old(self)@
        &&& final(set@)@ == set@@.remove(r@) ==> final(self).wf(live@) && final(self).no_turn()
        &&& final(set@)@ == set@@.insert(r@) ==> final(self).wf(live@) && final(self).has_turn(r@)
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
      assert(live@.contains(r));
    }
  }

  pub fn new(live: Ghost<LiveTasks>, set: Tracked<TaskSet>) -> (r: Self)
    requires
      set@@ == Set::<nat>::empty(),
    ensures
      r.wf(live@),
      r@ == Seq::<nat>::empty(),
      r.no_turn(),
      r.holder() == Some(set@.id()),
  {
    LocalQueue { queue: VecDeque::new(), tickets: Tracked(Map::tracked_empty()), set }
  }

  pub fn len(&self) -> (r: usize)
    ensures r == self@.len(),
  {
    self.queue.len()
  }

  /// Queues a task whose ticket the set lists already.
  pub fn push_back(&mut self, turn: Turn, live: &LiveTasks)
    requires
      live.wf(),
      old(self).wf(*live),
      old(self).has_turn(turn@),
      turn.holder() == old(self).holder(),
      live@.contains(turn@),
    ensures
      final(self).wf(*live),
      final(self).no_turn(),
      final(self).holder() == old(self).holder(),
      final(self)@ == old(self)@.push(turn@),
  {
    let ghost r = turn@;
    let (task, Tracked(token)) = turn.split();
    proof {
      live.lemma_same_sm(&task);
      self.tickets.borrow_mut().tracked_insert(r, token);
    }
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
      final(self).holder() == old(self).holder(),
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

  /// Takes the first task out of a queue whose contents the caller has opened. Every task there
  /// is live: its own invariant says so. `accept` must follow.
  #[inline(always)]
  fn take_first(
    &mut self,
    cell: &PCell<VecDeque<TaskPtr>>,
    Tracked(woken): Tracked<&mut Woken>,
    Ghost(k): Ghost<WokenKey>,
    live: &LiveTasks,
  ) -> (r: Option<(TaskPtr, Tracked<(RefToken, TaskSm::ticket)>)>)
    requires
      live.wf(),
      old(self).wf(*live),
      old(self).no_turn(),
      cell.id() == k.cell,
      WokenInv::inv(k, *old(woken)),
      k.live == live.ids().live,
      old(self).holder() == Some(k.local),
    ensures
      WokenInv::inv(k, *final(woken)),
      match r {
        Some((TaskPtr { ptr }, entry)) => {
          let (r, (task, ticket)) = (ptr@.addr as nat, entry@);
          &&& *final(self) == (LocalQueue { set: final(self).set, ..*old(self) })
          &&& final(self).set@.id() == old(self).set@.id()
          &&& final(self).set@@ == old(self).set@@.insert(r)
          &&& !old(self)@.contains(r) && live@.contains(r)
          &&& task.wf(ptr) && task.token.instance_id() == live.sm_id(r)
          &&& ticket.instance_id() == task.token.instance_id() && ticket.value() == old(self).holder()
        },
        None => *final(self) == *old(self),
      },
    opens_invariants [ 3int ]
    no_unwind
  {
    let ghost old_woken = *woken;
    let popped = cell.borrow_mut(Tracked(&mut woken.perm)).pop_front();
    match popped {
      None => {
        proof { assert(woken.perm.value()@ == old_woken.perm.value()@); }
        None
      },
      Some(TaskPtr { ptr }) => {
        let ghost r = ptr@.addr as nat;
        assert(old_woken.perm.value()@[0] == ptr);
        let tracked WokenEntry { task, ticket } = woken.entries.tracked_remove(r);
        let ghost key = TaskShared::word_key(task.token.element(), task.shared.sm.id());
        let tracked shared = task.shared.dup();
        assert(shared.wf(task.token.element()));
        let tracked mut ticket = ticket;
        let tracked mut moved = None;
        open_atomic_invariant!(shared.word.borrow() => word => {
          proof {
            shared.sm.ticket_means_woken(ticket.value(), &word.state, &ticket, &word.holder);
            live.lemma_is_live(word.live.tracked_borrow());
            live.lemma_same_token(&task, ptr);
            if self.set@@.contains(r) {
              assert(self@.contains(r));
              ticket.unique(self.tickets.borrow().tracked_borrow(r));
            }
            let tracked t = word.leave(key, &shared.sm, ticket, &mut woken.set);
            moved = Some(word.enter(key, &shared.sm, t, self.set.borrow_mut()));
          }
        });
        proof { WokenInv::lemma_popped(k, old_woken, *woken); }
        Some((TaskPtr { ptr }, Tracked((task, moved.tracked_unwrap()))))
      },
    }
  }

  /// Queues what `take_first` took.
  #[inline(always)]
  fn accept(&mut self, ptr: TaskPtr, Tracked(entry): Tracked<(RefToken, TaskSm::ticket)>, live: &LiveTasks)
    -> (r: Ghost<nat>)
    requires
      live.wf(),
      old(self).wf(*live),
      old(self).has_turn(ptr.ptr@.addr as nat),
      !old(self)@.contains(ptr.ptr@.addr as nat),
      live@.contains(ptr.ptr@.addr as nat),
      entry.0.wf(ptr.ptr),
      entry.0.token.instance_id() == live.sm_id(ptr.ptr@.addr as nat),
      entry.1.instance_id() == entry.0.token.instance_id(),
      entry.1.value() == old(self).holder(),
    ensures
      r@ == ptr.ptr@.addr,
      final(self).wf(*live),
      final(self).no_turn(),
      final(self).holder() == old(self).holder(),
      final(self)@ == old(self)@.push(r@),
  {
    let tracked (task, ticket) = entry;
    let turn = Turn::new(TaskRef::from_raw(ptr.ptr, Tracked(task)), Tracked(ticket));
    let ghost r = turn@;
    self.push_back(turn, live);
    Ghost(r)
  }

  /// Takes the next task from `from`.
  pub fn take_woken(&mut self, from: &WokenQueue, live: &LiveTasks) -> (r: Option<Ghost<nat>>)
    requires
      live.wf(),
      old(self).wf(*live),
      old(self).no_turn(),
      from.key().thread == live.ids().thread,
      from.key().live == live.ids().live,
      old(self).holder() == Some(from.key().local),
    ensures
      final(self).wf(*live),
      final(self).no_turn(),
      final(self).holder() == old(self).holder(),
      match r {
        Some(r) => live@.contains(r@) && final(self)@ == old(self)@.push(r@),
        None => *final(self) == *old(self),
      },
  {
    proof { use_type_invariant(from); }
    let tracked inv = from.inv.borrow().borrow(live.here());
    let first;
    open_local_invariant!(inv => woken => {
      first = self.take_first(&from.cell, Tracked(&mut woken), Ghost(inv.constant()), live);
    });
    let (ptr, entry) = first?;
    Some(self.accept(ptr, entry, live))
  }

  /// Takes all tasks from `from`. Holds its lock only to swap its sides.
  pub fn take_shared(&mut self, from: &SharedQueue, live: &LiveTasks) -> (r: Ghost<Seq<nat>>)
    requires
      live.wf(),
      old(self).wf(*live),
      old(self).no_turn(),
      from.key().a.thread == live.ids().thread,
      from.key().a.live == live.ids().live,
      old(self).holder() == Some(from.key().a.local),
    ensures
      final(self).wf(*live),
      final(self).no_turn(),
      final(self).holder() == old(self).holder(),
      final(self)@ == old(self)@ + r@,
      forall |i: int| 0 <= i < r@.len() ==> live@.contains(#[trigger] r@[i]),
  {
    proof { use_type_invariant(from); }
    let ghost mut taken: Seq<nat> = Seq::empty();
    let tracked here = live.here();
    from.swap_sides(Tracked(here));
    let tracked inv = from.spare_inv.borrow().borrow(here);
    for _ in 0..from.n_spare(Tracked(here))
      invariant
        live.wf(),
        self.wf(*live),
        self.no_turn(),
        from.wf(),
        inv.constant() == (from.spare.id(), from.key()) && inv.namespace() == 6,
        from.key().a.live == live.ids().live,
        self.holder() == Some(from.key().a.local),
        self.holder() == old(self).holder(),
        self@ =~= old(self)@ + taken,
        forall |i: int| 0 <= i < taken.len() ==> live@.contains(#[trigger] taken[i]),
    {
      let first;
      open_local_invariant!(inv => perm => {
        let side = from.spare.borrow_mut(Tracked(&mut perm));
        first = self.take_first(from.cell(side.is_b), Tracked(side.woken.borrow_mut()), Ghost(from.key().side(side.is_b)), live);
      });
      let Some((ptr, entry)) = first else { break; };
      let Ghost(r) = self.accept(ptr, entry, live);
      proof { taken = taken.push(r); }
    }
    Ghost(taken)
  }
}

pub ghost struct WokenKey {
  pub cell: CellId,
  /// The queue's `TaskSet`.
  pub set: Loc,
  /// The `TaskSet`s of its executor's live tasks and local queue, and that executor's thread.
  pub live: Loc,
  pub local: Loc,
  pub thread: ThreadId,
}

/// A queue entry is a pointer. This is the reference and the ticket it stands for.
pub tracked struct WokenEntry {
  pub tracked task: RefToken,
  pub tracked ticket: TaskSm::ticket,
}

impl WokenEntry {
  pub open spec fn wf(self, k: WokenKey, ptr: *mut TaskHeader) -> bool {
    let h = self.task.token.element();
    &&& self.task.wf(ptr)
    &&& self.task.header().ctx.ids().thread == k.thread
    &&& self.task.header().ctx.ids().live == k.live
    &&& self.task.header().ctx.ids().local == k.local
    &&& self.ticket.instance_id() == self.task.token.instance_id()
    &&& self.ticket.value() == Some(k.set)
  }
}

#[derive(Clone, Copy)]
pub struct TaskPtr {
  pub ptr: *mut TaskHeader,
}

impl View for TaskPtr {
  type V = *mut TaskHeader;

  open spec fn view(&self) -> *mut TaskHeader {
    self.ptr
  }
}

pub tracked struct Woken {
  pub tracked perm: pcell::PointsTo<VecDeque<TaskPtr>>,
  /// The tasks in the queue.
  pub tracked set: TaskSet,
  /// By address.
  pub tracked entries: Map<nat, WokenEntry>,
}

pub struct WokenInv;

impl InvariantPredicate<WokenKey, Woken> for WokenInv {
  open spec fn inv(k: WokenKey, v: Woken) -> bool {
    &&& v.perm.id() == k.cell
    &&& v.set.id() == k.set
    &&& Self::queue_wf(k, v)
    &&& forall |r: nat| #[trigger] v.set@.contains(r) ==> Self::has(v, r)
  }
}

impl WokenInv {
  /// Each entry is the only one for its task, and has what it stands for.
  pub open spec fn queue_wf(k: WokenKey, v: Woken) -> bool {
    let queue = v.perm.value()@;
    &&& forall |i: int, j: int| 0 <= i < j < queue.len() ==>
          (#[trigger] queue[i])@.addr != (#[trigger] queue[j])@.addr
    &&& forall |i: int| 0 <= i < queue.len() ==> {
      let r = (#[trigger] queue[i])@.addr as nat;
      v.entries.contains_key(r) && v.entries[r].wf(k, queue[i])
    }
  }

  pub open spec fn has(v: Woken, r: nat) -> bool {
    exists |i: int| 0 <= i < v.perm.value()@.len() && (#[trigger] v.perm.value()@[i])@.addr == r
  }
}

impl Woken {
  /// `WokenInv`, but the set also lists the task at `ptr`, which is still to be queued.
  pub open spec fn is_listed(self, k: WokenKey, ptr: *mut TaskHeader) -> bool {
    let r = ptr@.addr as nat;
    &&& self.perm.id() == k.cell
    &&& self.set.id() == k.set
    &&& WokenInv::queue_wf(k, self)
    &&& forall |i: int| 0 <= i < self.perm.value()@.len() ==>
          (#[trigger] self.perm.value()@[i])@.addr != ptr@.addr
    &&& forall |x: nat| #[trigger] self.set@.contains(x) ==> x == r || WokenInv::has(self, x)
  }

  /// Lists the unlisted ticket of the task at `ptr`. The task's own invariant is open.
  pub(super) proof fn list(
    tracked &mut self,
    k: WokenKey,
    ptr: *mut TaskHeader,
    tracked task: &RefToken,
    tracked ticket: TaskSm::ticket,
    tracked word: &mut Word,
  ) -> (tracked r: TaskSm::ticket)
    requires
      WokenInv::inv(k, *old(self)),
      task.wf(ptr),
      ticket.instance_id() == task.token.instance_id(),
      ticket.value() is None,
      old(word).lists(TaskShared::word_key(task.token.element(), task.token.instance_id())),
    ensures
      final(self).is_listed(k, ptr),
      final(self).perm == old(self).perm,
      final(word).lists(TaskShared::word_key(task.token.element(), task.token.instance_id())),
      final(word).perm == old(word).perm,
      final(word).state == old(word).state,
      final(word).live == old(word).live,
      final(word).holder.value() == Some(r.value()),
      r.instance_id() == ticket.instance_id(),
      r.value() == Some(k.set),
  {
    let r = ptr@.addr as nat;
    let queue = self.perm.value()@;
    let tracked mut ticket = ticket;
    if exists |i: int| 0 <= i < queue.len() && (#[trigger] queue[i])@.addr == ptr@.addr {
      let tracked other = self.entries.tracked_borrow(r);
      same_address_same_task(task.header_perm(), other.task.header_perm());
      ticket.unique(&other.ticket);
    }
    assert(!self.set@.contains(r));
    let k = TaskShared::word_key(task.token.element(), task.token.instance_id());
    word.enter(k, &task.shared.sm, ticket, &mut self.set)
  }
}

impl WokenInv {
  proof fn lemma_popped(k: WokenKey, old: Woken, new: Woken)
    requires
      Self::inv(k, old),
      old.perm.value()@.len() > 0,
      new.perm.id() == old.perm.id(),
      new.perm.value()@ == old.perm.value()@.subrange(1, old.perm.value()@.len() as int),
      new.set.id() == old.set.id(),
      new.set@ == old.set@.remove(old.perm.value()@[0]@.addr as nat),
      new.entries == old.entries.remove(old.perm.value()@[0]@.addr as nat),
    ensures
      Self::inv(k, new),
  {
    let (q0, q) = (old.perm.value()@, new.perm.value()@);
    assert forall |i: int| 0 <= i < q.len() implies #[trigger] q[i] == q0[i + 1] by { }
    assert forall |r: nat| #[trigger] new.set@.contains(r) implies
      exists |i: int| 0 <= i < q.len() && (#[trigger] q[i])@.addr == r by {
      let i = choose |i: int| 0 <= i < q0.len() && (#[trigger] q0[i])@.addr == r;
      assert(q[i - 1]@.addr == r);
    }
  }
}

pub struct WokenQueue {
  cell: PCell<VecDeque<TaskPtr>>,
  inv: Tracked<OwnerThreadOnly<WokenKey, Woken, WokenInv>>,
}

impl WokenQueue {
  #[verifier::type_invariant]
  spec fn wf(self) -> bool {
    &&& self.cell.id() == self.key().cell
    &&& self.inv@.thread() == self.key().thread
    &&& self.inv@.namespace() == 2
  }

  pub closed spec fn key(self) -> WokenKey {
    self.inv@.constant()
  }

  pub fn new(thread: Ghost<ThreadId>, live: Ghost<Loc>, local: Ghost<Loc>) -> (r: Self)
    ensures
      r.key().thread == thread@,
      r.key().live == live@,
      r.key().local == local@,
  {
    let (cell, Tracked(perm)) = PCell::new(VecDeque::new());
    let tracked (set, _) = TaskSet::new(Set::empty());
    let ghost k = WokenKey { cell: cell.id(), set: set.id(), live: live@, local: local@, thread: thread@ };
    let tracked woken = Woken { perm, set, entries: Map::tracked_empty() };
    WokenQueue { cell, inv: Tracked(OwnerThreadOnly::new(thread@, k, woken, 2)) }
  }

  #[inline(always)]
  pub fn len(&self, Tracked(here): Tracked<&IsThread>) -> usize
    requires
      here@ == self.key().thread,
  {
    proof { use_type_invariant(self); }
    let tracked inv = self.inv.borrow().borrow(here);
    let n;
    open_local_invariant!(inv => woken => { n = self.cell.borrow(Tracked(&woken.perm)).len(); });
    n
  }

  /// What the queue `to` of a task's executor holds. A wake opens it before the task's own
  /// invariant, and closes it after: no ticket is ever without a queue.
  pub(super) fn contents_of(
    ptr: *mut TaskHeader,
    Tracked(task): Tracked<&RefToken>,
    to: WakeQueue,
  ) -> (r: Tracked<OwnerThreadOnly<WokenKey, Woken, WokenInv>>)
    requires
      !to.is_remote(),
      task.wf(ptr),
    ensures
      r@.constant() == task.header().ctx.ids().woken(to),
      r@.thread() == task.header().ctx.thread(),
      r@.namespace() == 2,
  {
    let queue = ptr_ref(ptr, Tracked(task.header_perm())).ctx.queue(to);
    proof { use_type_invariant(queue); }
    Tracked(queue.inv.borrow().dup())
  }

  /// Queues a task whose ticket the set lists already.
  #[inline(always)]
  pub(super) fn push_listed(
    ptr: *mut TaskHeader,
    Tracked(entry): Tracked<WokenEntry>,
    to: WakeQueue,
    Tracked(woken): Tracked<&mut Woken>,
  )
    requires
      old(woken).is_listed(entry.task.header().ctx.ids().woken(to), ptr),
      entry.wf(entry.task.header().ctx.ids().woken(to), ptr),
    ensures
      WokenInv::inv(entry.task.header().ctx.ids().woken(to), *final(woken)),
      final(woken).perm.value()@.len() == old(woken).perm.value()@.len() + 1,
    opens_invariants none
    no_unwind
  {
    let ghost r = ptr@.addr as nat;
    let ghost old_queue = woken.perm.value()@;
    proof { woken.entries.tracked_insert(r, entry); }
    let header = ptr_ref(ptr, Tracked(woken.entries.tracked_borrow(r).task.header_perm()));
    let cell = if to.is_remote() {
      let queue = header.ctx.remote();
      proof { use_type_invariant(queue); }
      queue.cell(matches!(to, WakeQueue::RemoteB))
    } else {
      let queue = header.ctx.queue(to);
      proof { use_type_invariant(queue); }
      &queue.cell
    };
    cell.borrow_mut(Tracked(&mut woken.perm)).push_back(TaskPtr { ptr });
    proof {
      let new_queue = woken.perm.value()@;
      assert(new_queue == old_queue.push(ptr));
      assert(new_queue[old_queue.len() as int] == ptr);
      assert forall |x: nat| #[trigger] woken.set@.contains(x) implies
        exists |i: int| 0 <= i < new_queue.len() && (#[trigger] new_queue[i])@.addr == x by {
        if x != r {
          let i = choose |i: int| 0 <= i < old_queue.len() && (#[trigger] old_queue[i])@.addr == x;
          assert(new_queue[i]@.addr == x);
        }
      }
    }
  }

  /// Empties the queue of an executor that goes away. Its tasks count as finished and leave
  /// `live`. Frees the queue's memory too, which a `PCell` does not.
  pub fn shut_down(&self, Tracked(here): Tracked<&IsThread>, Tracked(live): Tracked<&mut TaskSet>)
    requires
      here@ == self.key().thread,
      old(live).id() == self.key().live,
    ensures
      final(live).id() == old(live).id(),
  {
    proof { use_type_invariant(self); }
    let tracked inv = self.inv.borrow().borrow(here);
    for _ in 0..self.len(Tracked(here))
      invariant
        self.wf(),
        inv.constant() == self.key() && inv.namespace() == 2,
        live.id() == self.key().live,
        live.id() == old(live).id(),
    {
      let first;
      open_local_invariant!(inv => woken => {
        first = finish_first(&self.cell, Tracked(&mut woken), Ghost(inv.constant()), Tracked(live));
      });
      if let Some((TaskPtr { ptr }, task)) = first {
        drop_ref(ptr, task);
      }
    }
    let empty = VecDeque::new();
    let _memory;
    open_local_invariant!(inv => woken => { _memory = free_if_empty(&self.cell, Tracked(&mut woken), Ghost(inv.constant()), empty); });
  }
}

/// Takes the first task out of a queue whose executor goes away. The task counts as finished
/// and leaves `live`.
fn finish_first(
  cell: &PCell<VecDeque<TaskPtr>>,
  Tracked(woken): Tracked<&mut Woken>,
  Ghost(k): Ghost<WokenKey>,
  Tracked(live): Tracked<&mut TaskSet>,
) -> (r: Option<(TaskPtr, Tracked<RefToken>)>)
  requires
    cell.id() == k.cell,
    WokenInv::inv(k, *old(woken)),
    old(live).id() == k.live,
  ensures
    WokenInv::inv(k, *final(woken)),
    final(live).id() == old(live).id(),
    r matches Some((TaskPtr { ptr }, task)) ==> task@.wf(ptr),
  opens_invariants [ 3int ]
  no_unwind
{
  let ghost old_woken = *woken;
  let popped = cell.borrow_mut(Tracked(&mut woken.perm)).pop_front();
  match popped {
    None => {
      proof { assert(woken.perm.value()@ == old_woken.perm.value()@); }
      None
    },
    Some(TaskPtr { ptr }) => {
      let ghost r = ptr@.addr as nat;
      assert(old_woken.perm.value()@[0] == ptr);
      let tracked WokenEntry { task, ticket } = woken.entries.tracked_remove(r);
      let ghost key = TaskShared::word_key(task.token.element(), task.shared.sm.id());
      let tracked shared = task.shared.dup();
      assert(shared.wf(task.token.element()));
      {
        let header = ptr_ref(ptr, Tracked(task.header_perm()));
        open_atomic_invariant!(shared.word.borrow() => word => {
          proof {
            shared.sm.ticket_means_woken(ticket.value(), &word.state, &ticket, &word.holder);
            live.delete_singleton(word.live.tracked_take());
            let tracked ticket = word.leave(key, &shared.sm, ticket, &mut woken.set);
            shared.sm.use_up_ticket(TaskState::Finished, &mut word.state, ticket, &mut word.holder);
          }
          header.state.store(Tracked(&mut word.perm), FINISHED);
        });
      }
      proof { WokenInv::lemma_popped(k, old_woken, *woken); }
      Some((TaskPtr { ptr }, Tracked(task)))
    },
  }
}

/// Swaps `empty` for the memory of an empty queue.
fn free_if_empty(
  cell: &PCell<VecDeque<TaskPtr>>,
  Tracked(woken): Tracked<&mut Woken>,
  Ghost(k): Ghost<WokenKey>,
  empty: VecDeque<TaskPtr>,
) -> VecDeque<TaskPtr>
  requires
    cell.id() == k.cell,
    WokenInv::inv(k, *old(woken)),
    empty@.len() == 0,
  ensures
    WokenInv::inv(k, *final(woken)),
  opens_invariants none
  no_unwind
{
  if cell.borrow(Tracked(&woken.perm)).len() == 0 {
    cell.replace(Tracked(&mut woken.perm), empty)
  } else {
    empty
  }
}

/// One of the two deques of a `SharedQueue`: which one, and the proof half of what is in it.
pub struct Side {
  is_b: bool,
  woken: Tracked<Woken>,
}

pub ghost struct SharedKey {
  pub a: WokenKey,
  pub b: WokenKey,
}

impl SharedKey {
  pub open spec fn side(self, is_b: bool) -> WokenKey {
    if is_b { self.b } else { self.a }
  }
}

impl Side {
  spec fn wf(self, k: SharedKey) -> bool {
    WokenInv::inv(k.side(self.is_b), self.woken@)
  }
}

impl Invariant for Side {
  type Constant = SharedKey;

  closed spec fn inv(self, k: SharedKey) -> bool {
    self.wf(k)
  }
}

pub struct SpareInv;

impl InvariantPredicate<(CellId, SharedKey), pcell::PointsTo<Side>> for SpareInv {
  closed spec fn inv(k: (CellId, SharedKey), v: pcell::PointsTo<Side>) -> bool {
    v.id() == k.0 && v.value().wf(k.1)
  }
}

/// Where other threads leave the tasks they wake. As a `WokenQueue`, it answers for every ticket
/// in it. It has two sides. Any thread may fill one, with the lock; whoever unlocks it must show
/// that the tasks it lists are in it. The executor empties the other without the lock, which it
/// takes only to swap them.
/// An executor that goes away first finishes its idle tasks, then empties this: later wakes find
/// no idle task, so nothing can be left behind here.
pub struct SharedQueue {
  a: PCell<VecDeque<TaskPtr>>,
  b: PCell<VecDeque<TaskPtr>>,
  /// The side that other threads fill.
  lock: Lock<Side>,
  /// The side that the executor empties, for its thread only.
  spare: PCell<Side>,
  spare_inv: Tracked<OwnerThreadOnly<(CellId, SharedKey), pcell::PointsTo<Side>, SpareInv>>,
}

impl SharedQueue {
  #[verifier::type_invariant]
  spec fn wf(self) -> bool {
    let k = self.key();
    &&& self.a.id() == k.a.cell && self.b.id() == k.b.cell
    &&& k.a.thread == k.b.thread && k.a.live == k.b.live && k.a.local == k.b.local
    &&& self.spare_inv@.constant() == (self.spare.id(), k)
    &&& self.spare_inv@.thread() == k.a.thread
    &&& self.spare_inv@.namespace() == 6
  }

  pub closed spec fn key(self) -> SharedKey {
    self.lock.constant()
  }

  pub fn new(thread: Ghost<ThreadId>, live: Ghost<Loc>, local: Ghost<Loc>) -> (r: Self)
    ensures
      r.key().a.thread == thread@ && r.key().b.thread == thread@,
      r.key().a.live == live@ && r.key().b.live == live@,
      r.key().a.local == local@ && r.key().b.local == local@,
  {
    let (a, Tracked(perm_a)) = PCell::new(VecDeque::new());
    let (b, Tracked(perm_b)) = PCell::new(VecDeque::new());
    let tracked (set_a, _) = TaskSet::new(Set::empty());
    let tracked (set_b, _) = TaskSet::new(Set::empty());
    let ghost k = SharedKey {
      a: WokenKey { cell: a.id(), set: set_a.id(), live: live@, local: local@, thread: thread@ },
      b: WokenKey { cell: b.id(), set: set_b.id(), live: live@, local: local@, thread: thread@ },
    };
    let tracked woken_a = Woken { perm: perm_a, set: set_a, entries: Map::tracked_empty() };
    let tracked woken_b = Woken { perm: perm_b, set: set_b, entries: Map::tracked_empty() };
    let (spare, Tracked(spare_perm)) = PCell::new(Side { is_b: true, woken: Tracked(woken_b) });
    let filling = Side { is_b: false, woken: Tracked(woken_a) };
    let tracked spare_inv = OwnerThreadOnly::new(thread@, (spare.id(), k), spare_perm, 6);
    SharedQueue {
      a, b, lock: Lock::new(filling, Ghost(k)), spare, spare_inv: Tracked(spare_inv),
    }
  }

  #[inline(always)]
  fn cell(&self, is_b: bool) -> (r: &PCell<VecDeque<TaskPtr>>)
    requires self.wf(),
    ensures r.id() == self.key().side(is_b).cell,
    opens_invariants none
    no_unwind
  {
    if is_b { &self.b } else { &self.a }
  }

  /// Lets the executor empty what was filled so far. Does nothing if it left something behind.
  fn swap_sides(&self, Tracked(here): Tracked<&IsThread>)
    requires here@ == self.key().a.thread,
  {
    proof { use_type_invariant(self); }
    let tracked spare_inv = self.spare_inv.borrow().borrow(here);
    let mut locked = self.lock.lock();
    let (cell, Tracked(inv)) = locked.open();
    open_local_invariant!(inv => perm => {
      open_local_invariant!(spare_inv => spare_perm => {
        let filling = cell.borrow_mut(Tracked(&mut perm));
        let spare = self.spare.borrow_mut(Tracked(&mut spare_perm));
        if self.cell(spare.is_b).borrow(Tracked(&spare.woken.borrow().perm)).len() == 0 {
          std::mem::swap(filling, spare);
        }
      });
    });
  }

  fn n_spare(&self, Tracked(here): Tracked<&IsThread>) -> usize
    requires
      self.wf(),
      here@ == self.key().a.thread,
  {
    let tracked inv = self.spare_inv.borrow().borrow(here);
    let n;
    open_local_invariant!(inv => perm => {
      let side = self.spare.borrow(Tracked(&perm));
      n = self.cell(side.is_b).borrow(Tracked(&side.woken.borrow().perm)).len();
    });
    n
  }

  /// Wakes a task of this executor, which this reference is to, from any thread. Returns whether
  /// it was idle and is in this queue now.
  pub(super) fn wake(&self, ptr: *mut TaskHeader, Tracked(task): Tracked<RefToken>)
    -> (r: (bool, Tracked<WakeNoted>))
    requires
      task.wf(ptr),
      self.key().a == task.header().ctx.ids().woken(WakeQueue::RemoteA),
      self.key().b == task.header().ctx.ids().woken(WakeQueue::RemoteB),
    ensures
      r.1@.sm_id() == task.token.instance_id(),
  {
    proof { use_type_invariant(self); }
    let step;
    {
      let mut locked = self.lock.lock();
      let (cell, Tracked(inv)) = locked.open();
      open_local_invariant!(inv => perm => {
        let side = cell.borrow_mut(Tracked(&mut perm));
        let to = if side.is_b { WakeQueue::RemoteB } else { WakeQueue::RemoteA };
        step = wake_into(ptr, Tracked(task), to, Tracked(side.woken.borrow_mut()));
      });
    }
    let (queued, Tracked(left), noted) = step;
    if !queued {
      drop_ref(ptr, Tracked(left.tracked_unwrap()));
    }
    (queued, noted)
  }

  /// As `WokenQueue::shut_down`. The executor's idle tasks must be finished already.
  pub fn shut_down(&self, Tracked(here): Tracked<&IsThread>, Tracked(live): Tracked<&mut TaskSet>)
    requires
      here@ == self.key().a.thread,
      old(live).id() == self.key().a.live,
    ensures
      final(live).id() == old(live).id(),
  {
    // The second round only frees the other side's memory.
    self.swap_sides(Tracked(here));
    self.shut_down_spare(Tracked(here), Tracked(live));
    self.swap_sides(Tracked(here));
    self.shut_down_spare(Tracked(here), Tracked(live));
  }

  fn shut_down_spare(&self, Tracked(here): Tracked<&IsThread>, Tracked(live): Tracked<&mut TaskSet>)
    requires
      here@ == self.key().a.thread,
      old(live).id() == self.key().a.live,
    ensures
      final(live).id() == old(live).id(),
  {
    proof { use_type_invariant(self); }
    let tracked inv = self.spare_inv.borrow().borrow(here);
    for _ in 0..self.n_spare(Tracked(here))
      invariant
        self.wf(),
        inv.constant() == (self.spare.id(), self.key()) && inv.namespace() == 6,
        live.id() == self.key().a.live,
        live.id() == old(live).id(),
    {
      let first;
      open_local_invariant!(inv => perm => {
        let side = self.spare.borrow_mut(Tracked(&mut perm));
        first = finish_first(self.cell(side.is_b), Tracked(side.woken.borrow_mut()), Ghost(self.key().side(side.is_b)), Tracked(live));
      });
      if let Some((TaskPtr { ptr }, task)) = first {
        drop_ref(ptr, task);
      }
    }
    let empty = VecDeque::new();
    let _memory;
    open_local_invariant!(inv => perm => {
      let side = self.spare.borrow_mut(Tracked(&mut perm));
      _memory = free_if_empty(self.cell(side.is_b), Tracked(side.woken.borrow_mut()), Ghost(self.key().side(side.is_b)), empty);
    });
  }
}

/// One wake, with the contents of queue `to` of the task's executor open. Returns whether the
/// task was idle; then it is queued there with this reference. Otherwise gives that back.
#[inline(always)]
pub(super) fn wake_into(
  ptr: *mut TaskHeader,
  Tracked(task): Tracked<RefToken>,
  to: WakeQueue,
  Tracked(woken): Tracked<&mut Woken>,
) -> (r: (bool, Tracked<Option<RefToken>>, Tracked<WakeNoted>))
  requires
    task.wf(ptr),
    WokenInv::inv(task.header().ctx.ids().woken(to), *old(woken)),
  ensures
    WokenInv::inv(task.header().ctx.ids().woken(to), *final(woken)),
    !r.0 ==> r.1@ == Some(task),
    final(woken).perm.value()@.len() == old(woken).perm.value()@.len() + if r.0 { 1int } else { 0 },
    r.2@.sm_id() == task.token.instance_id(),
  opens_invariants [ 3int ]
  no_unwind
{
  let ghost k = task.header().ctx.ids().woken(to);
  let tracked shared = task.shared.dup();
  assert(shared.wf(task.token.element()));
  let tracked mut noted = None;
  let tracked mut listed = None;
  let old;
  {
    let header = ptr_ref(ptr, Tracked(task.header_perm()));
    open_atomic_invariant!(shared.word.borrow() => word => {
      old = header.state.fetch_or(Tracked(&mut word.perm), WOKEN);
      proof {
        TaskState::lemma_woken(old);
        shared.sm.no_holder_without_ticket(&word.state, &word.holder);
        if old == 0 {
          let tracked ticket = shared.sm.wake(&mut word.state, &mut word.holder);
          listed = Some(woken.list(k, ptr, &task, ticket, &mut word));
        } else if word.state.value().has_ticket() {
          shared.sm.wake_again(&mut word.state);
        }
        noted = Some(word.noted());
      }
    });
  }
  if old == 0 {
    WokenQueue::push_listed(ptr, Tracked(WokenEntry { task, ticket: listed.tracked_unwrap() }), to, Tracked(woken));
    (true, Tracked(None), Tracked(noted.tracked_unwrap()))
  } else {
    (false, Tracked(Some(task)), Tracked(noted.tracked_unwrap()))
  }
}

}
