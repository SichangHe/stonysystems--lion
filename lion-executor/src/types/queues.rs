//! The queues of one executor: its local queue, in polling order, and the one for yields.
//! Both lie in the `WakeCtx`, so that a wake on the executor's thread queues its task at once.
//!
//! Each owns a `TaskSet` and answers for every ticket in it. While a task is polled, its
//! ticket is in the executor's own set instead.
//!
//! 🧑 "can we just put some guarantees on the thread local storage to make sure that only the
//! executor can shrink it?"
//! Anyone on the thread may add a task at the back, and the executor alone takes tasks out: see
//! `QueueSm`. So what the executor saw in the queue stays there in the same order, also while
//! it polls a future.

use verus_state_machines_macros::tokenized_state_machine;
use vstd::cell::pcell::{self, PCell};
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
use vstd::open_local_invariant;
use vstd::prelude::*;
use vstd::raw_ptr::ptr_ref;
use vstd::resource::Loc;
use vstd::resource::set::GhostSingleton;
use vstd::thread::{IsThread, ThreadId};
use vstd::tokens::{ElementToken, InstanceId, UniqueValueToken, ValueToken};
use super::task::{drop_ref, LiveTasks, RefToken, TaskRef, Turn};
#[cfg(verus_keep_ghost)]
use super::task_raw::same_address_same_task;
use super::task_raw::TaskHeader;
use super::task_state::*;
use super::waker::{CtxIds, WakeQueue};
use crate::collections::VecDeque;

verus! {

/// The tasks that ever joined a queue, by address, oldest first, and how many were taken out.
pub ghost struct Joins {
  pub history: Seq<nat>,
  pub taken: nat,
}

impl Joins {
  pub open spec fn empty() -> Joins {
    Joins { history: Seq::empty(), taken: 0 }
  }

  pub open spec fn queue(self) -> Seq<nat> {
    self.history.skip(self.taken as int)
  }

  pub open spec fn push(self, r: nat) -> Joins {
    Joins { history: self.history.push(r), taken: self.taken }
  }

  pub open spec fn pop(self) -> Joins {
    Joins { history: self.history, taken: self.taken + 1 }
  }

  /// The tasks that joined after `old`.
  pub open spec fn since(self, old: Joins) -> Seq<nat> {
    self.history.skip(old.history.len() as int)
  }

  /// `old`, and perhaps more tasks at the back.
  pub open spec fn extends(self, old: Joins) -> bool {
    &&& self.taken == old.taken <= old.history.len()
    &&& old.history.is_prefix_of(self.history)
    &&& self.queue() == old.queue() + self.since(old)
  }

  proof fn lemma_push(self, r: nat)
    requires
      self.taken <= self.history.len(),
    ensures
      self.push(r).queue() == self.queue().push(r),
  {
    assert(self.push(r).queue() =~= self.queue().push(r));
  }

  proof fn lemma_pop(self)
    requires
      self.taken < self.history.len(),
    ensures
      self.pop().queue() == self.queue().drop_first(),
      self.queue().len() > 0,
  {
    assert(self.pop().queue() =~= self.queue().drop_first());
  }
}

/// How far the executor is with a sleep in its park.
pub ghost enum SleepStage {
  /// It does not sleep, and it has looked at the queue since its last sleep.
  Awake,
  /// It may sleep, or did so and has done nothing about it yet.
  Asleep,
  /// It slept, and took the wakes that other threads sent.
  TookWakes,
}

pub ghost struct Sleep {
  pub stage: SleepStage,
  /// How many sleeps are over: the executor has looked at the queue after each.
  pub n_over: nat,
}

tokenized_state_machine! {
QueueSm {
  fields {
    /// The queue's own, in its invariant.
    #[sharding(variable)] pub now: Joins,
    /// The queue as the executor last saw it. Only with this token may a task be taken out.
    #[sharding(variable)] pub seen: Joins,
    /// Held by the executor. Each `Executor::park_action` goes through `fall_asleep`. The next one,
    /// and `Executor::inv`, need `take_wakes` and `look_after_sleep` first, in this order.
    #[sharding(variable)] pub sleep: Sleep,
  }

  #[invariant]
  pub fn only_joins_since(&self) -> bool {
    &&& self.now.taken == self.seen.taken
    &&& self.seen.taken <= self.seen.history.len()
    &&& self.seen.history.is_prefix_of(self.now.history)
  }

  init! {
    initialize() {
      init now = Joins::empty();
      init seen = Joins::empty();
      init sleep = Sleep { stage: SleepStage::Awake, n_over: 0 };
    }
  }

  transition! {
    join(r: nat) {
      update now = pre.now.push(r);
    }
  }

  transition! {
    look() {
      update seen = pre.now;
    }
  }

  transition! {
    fall_asleep() {
      require(pre.sleep.stage is Awake);
      update sleep = Sleep { stage: SleepStage::Asleep, ..pre.sleep };
    }
  }

  transition! {
    take_wakes() {
      require(pre.sleep.stage is Asleep);
      update sleep = Sleep { stage: SleepStage::TookWakes, ..pre.sleep };
    }
  }

  /// The only way to end a sleep. The executor sees all that is in the queue then.
  transition! {
    look_after_sleep() {
      require(pre.sleep.stage is TookWakes);
      update sleep = Sleep { stage: SleepStage::Awake, n_over: pre.sleep.n_over + 1 };
      update seen = pre.now;
    }
  }

  transition! {
    take_first() {
      require(pre.now.taken < pre.now.history.len());
      update now = pre.now.pop();
      update seen = pre.now.pop();
    }
  }

  property! {
    extends_seen() {
      assert(pre.now.taken == pre.seen.taken);
      assert(pre.seen.taken <= pre.seen.history.len());
      assert(pre.seen.history.is_prefix_of(pre.now.history));
    }
  }

  property! {
    taken_is_bounded() {
      assert(pre.now.taken <= pre.now.history.len());
    }
  }

  #[inductive(initialize)] fn initialize_inductive(post: Self) { }
  #[inductive(join)] fn join_inductive(pre: Self, post: Self, r: nat) { }
  #[inductive(look)] fn look_inductive(pre: Self, post: Self) { }
  #[inductive(fall_asleep)] fn fall_asleep_inductive(pre: Self, post: Self) { }
  #[inductive(take_wakes)] fn take_wakes_inductive(pre: Self, post: Self) { }
  #[inductive(look_after_sleep)] fn look_after_sleep_inductive(pre: Self, post: Self) { }
  #[inductive(take_first)] fn take_first_inductive(pre: Self, post: Self) { }
}
}

/// The executor's `QueueSm::sleep`, with what is needed to use it.
pub tracked struct SleepToken {
  tracked sm: QueueSm::Instance,
  tracked state: QueueSm::sleep,
}

impl View for SleepToken {
  type V = Sleep;

  closed spec fn view(&self) -> Sleep {
    self.state.value()
  }
}

impl SleepToken {
  #[verifier::type_invariant]
  spec fn wf(self) -> bool {
    self.state.instance_id() == self.sm.id()
  }

  pub closed spec fn id(self) -> InstanceId {
    self.sm.id()
  }

  pub proof fn fall_asleep(tracked &mut self)
    requires
      old(self)@.stage is Awake,
    ensures
      final(self).id() == old(self).id(),
      final(self)@ == (Sleep { stage: SleepStage::Asleep, ..old(self)@ }),
  {
    use_type_invariant(&*self);
    self.sm.fall_asleep(&mut self.state);
  }

  /// `last` is what came last out of the channel from other threads: nothing.
  pub proof fn take_wakes(tracked &mut self, last: Option<TaskRef>)
    requires
      last is None,
      old(self)@.stage is Asleep,
    ensures
      final(self).id() == old(self).id(),
      final(self)@ == (Sleep { stage: SleepStage::TookWakes, ..old(self)@ }),
  {
    use_type_invariant(&*self);
    self.sm.take_wakes(&mut self.state);
  }
}

pub ghost struct QueueIds {
  pub cell: CellId,
  /// The queue's `TaskSet`.
  pub set: Loc,
  pub sm: InstanceId,
}

pub ghost struct WokenKey {
  pub queue: QueueIds,
  /// The `TaskSet`s of its executor's live tasks and of the one being polled, and that
  /// executor's thread.
  pub live: Loc,
  pub members: Loc,
  pub turn: Loc,
  pub thread: ThreadId,
}

/// What the executor owns to go with its `WakeCtx`.
pub tracked struct ExecutorTokens {
  pub tracked here: IsThread,
  pub tracked turn: TaskSet,
  pub tracked live: TaskSet,
  pub tracked members: TaskSet,
  /// Without these, nobody takes a task out of a queue.
  pub tracked local: QueueSm::seen,
  /// Of the local queue.
  pub tracked sleep: SleepToken,
  pub tracked deferred: QueueSm::seen,
}

impl ExecutorTokens {
  pub open spec fn wf(self, ids: CtxIds) -> bool {
    &&& self.here@ == ids.thread
    &&& self.turn.id() == ids.turn && self.turn@ == Set::<nat>::empty()
    &&& self.live.id() == ids.live && self.live@ == Set::<nat>::empty()
    &&& self.members.id() == ids.members && self.members@ == Set::<nat>::empty()
    &&& self.local.instance_id() == ids.local.sm && self.local.value() == Joins::empty()
    &&& self.sleep.id() == ids.local.sm && self.sleep@ == (Sleep { stage: SleepStage::Awake, n_over: 0 })
    &&& self.deferred.instance_id() == ids.deferred.sm && self.deferred.value() == Joins::empty()
  }
}

/// A queue entry is a pointer. This is the reference and the ticket it stands for.
pub tracked struct WokenEntry {
  pub tracked task: RefToken,
  pub tracked ticket: TaskSm::ticket,
  pub tracked member: GhostSingleton<nat>,
}

impl WokenEntry {
  /// Neither queue nor turn lists the ticket yet.
  pub open spec fn unlisted(self, ptr: *mut TaskHeader) -> bool {
    &&& self.task.wf(ptr)
    &&& self.ticket.instance_id() == self.task.token.instance_id()
    &&& self.ticket.value() is None
    &&& self.member.id() == self.task.header().ctx.ids().members && self.member@ == ptr@.addr
  }

  pub open spec fn local_key(self) -> LocalInvKey {
    TaskShared::local_key(self.task.token.element(), self.task.token.instance_id())
  }

  pub open spec fn wf(self, k: WokenKey, ptr: *mut TaskHeader) -> bool {
    let h = self.task.token.element();
    &&& self.task.wf(ptr)
    &&& self.task.header().ctx.ids().thread == k.thread
    &&& self.task.header().ctx.ids().live == k.live
    &&& self.task.header().ctx.ids().turn == k.turn
    &&& self.task.header().ctx.ids().members == k.members
    &&& self.ticket.instance_id() == self.task.token.instance_id()
    &&& self.ticket.value() == Some(k.queue.set)
    &&& self.member.id() == k.members && self.member@ == ptr@.addr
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
  pub tracked sm: QueueSm::Instance,
  pub tracked now: QueueSm::now,
}

pub struct WokenInv;

impl InvariantPredicate<WokenKey, Woken> for WokenInv {
  open spec fn inv(k: WokenKey, v: Woken) -> bool {
    let queue = v.perm.value()@;
    &&& v.perm.id() == k.queue.cell
    &&& v.set.id() == k.queue.set
    &&& v.sm.id() == k.queue.sm && v.now.instance_id() == k.queue.sm
    &&& queue.len() == v.now.value().queue().len()
    &&& forall |i: int| 0 <= i < queue.len() ==> (#[trigger] queue[i])@.addr == v.now.value().queue()[i]
    &&& forall |i: int, j: int| 0 <= i < j < queue.len() ==>
          (#[trigger] queue[i])@.addr != (#[trigger] queue[j])@.addr
    &&& forall |i: int| 0 <= i < queue.len() ==> {
      let r = (#[trigger] queue[i])@.addr as nat;
      v.entries.contains_key(r) && v.entries[r].wf(k, queue[i])
    }
    &&& forall |r: nat| #[trigger] v.set@.contains(r) ==>
          exists |i: int| 0 <= i < queue.len() && (#[trigger] queue[i])@.addr == r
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
      new.sm == old.sm,
      new.now.instance_id() == old.now.instance_id(),
      new.now.value().queue() == old.now.value().queue().drop_first(),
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

  proof fn look(tracked live: &LiveTasks, k: WokenKey, tracked woken: &Woken, tracked seen: &mut QueueSm::seen)
    requires
      Self::inv(k, *woken),
      live.wf(),
      k.members == live.ids().members,
      old(seen).instance_id() == k.queue.sm,
    ensures
      final(seen).instance_id() == k.queue.sm,
      final(seen).value() == woken.now.value(),
      final(seen).value().extends(old(seen).value()),
      live.contains_all(final(seen).value().queue()),
  {
    woken.sm.extends_seen(&woken.now, seen);
    woken.sm.look(&woken.now, seen);
    let (now, before) = (seen.value(), old(seen).value());
    assert(now.queue() =~= before.queue() + now.since(before));
    Self::lemma_live(live.members(), k, woken, now.queue().len());
  }

  /// The first `n` tasks in the queue are live.
  proof fn lemma_live(tracked members: &TaskSet, k: WokenKey, tracked woken: &Woken, n: nat)
    requires
      Self::inv(k, *woken),
      k.members == members.id(),
      n <= woken.now.value().queue().len(),
    ensures
      forall |i: int| 0 <= i < n ==> members@.contains(#[trigger] woken.now.value().queue()[i]),
    decreases n,
  {
    if n > 0 {
      Self::lemma_live(members, k, woken, (n - 1) as nat);
      let ptr = woken.perm.value()@[n - 1];
      woken.entries.tracked_borrow(ptr@.addr as nat).member.agree(members);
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
    &&& self.cell.id() == self.key().queue.cell
    &&& self.inv@.thread() == self.key().thread
    &&& self.inv@.namespace() == 2
  }

  pub closed spec fn key(self) -> WokenKey {
    self.inv@.constant()
  }

  /// `k` says whose queue it is.
  pub fn new(k: Ghost<WokenKey>) -> (r: (Self, Tracked<QueueSm::seen>, Tracked<SleepToken>))
    ensures
      r.0.key() == (WokenKey { queue: r.0.key().queue, ..k@ }),
      r.1@.instance_id() == r.0.key().queue.sm,
      r.1@.value() == Joins::empty(),
      r.2@.id() == r.0.key().queue.sm,
      r.2@@ == (Sleep { stage: SleepStage::Awake, n_over: 0 }),
  {
    let (cell, Tracked(perm)) = PCell::new(VecDeque::new());
    let tracked (set, _) = TaskSet::new(Set::empty());
    let tracked (Tracked(sm), Tracked(now), Tracked(seen), Tracked(sleep)) = QueueSm::Instance::initialize();
    let tracked sleep = SleepToken { sm, state: sleep };
    let ghost k = WokenKey { queue: QueueIds { cell: cell.id(), set: set.id(), sm: sm.id() }, ..k@ };
    let tracked woken = Woken { perm, set, entries: Map::tracked_empty(), sm, now };
    (WokenQueue { cell, inv: Tracked(OwnerThreadOnly::new(k.thread, k, woken, 2)) }, Tracked(seen), Tracked(sleep))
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

  /// Looks at what joined the queue. Costs nothing at run time.
  #[inline(always)]
  pub fn look(&self, live: &LiveTasks, Tracked(seen): Tracked<&mut QueueSm::seen>)
    requires
      live.wf(),
      self.key().thread == live.ids().thread,
      self.key().members == live.ids().members,
      old(seen).instance_id() == self.key().queue.sm,
    ensures
      final(seen).instance_id() == old(seen).instance_id(),
      final(seen).value().extends(old(seen).value()),
      live.contains_all(final(seen).value().queue()),
  {
    proof { use_type_invariant(self); }
    let tracked inv = self.inv.borrow().borrow(live.here());
    open_local_invariant!(inv => woken => {
      proof { WokenInv::look(live, inv.constant(), &woken, seen); }
    });
  }

  /// `look` at the end of a sleep: sees all that joined the queue until now.
  #[inline(always)]
  pub fn look_after_sleep(
    &self,
    live: &LiveTasks,
    Tracked(seen): Tracked<&mut QueueSm::seen>,
    Tracked(sleep): Tracked<&mut SleepToken>,
  )
    requires
      live.wf(),
      self.key().thread == live.ids().thread,
      self.key().members == live.ids().members,
      old(seen).instance_id() == self.key().queue.sm,
      old(sleep).id() == self.key().queue.sm,
      old(sleep)@.stage is TookWakes,
    ensures
      final(seen).instance_id() == old(seen).instance_id(),
      final(seen).value().extends(old(seen).value()),
      live.contains_all(final(seen).value().queue()),
      final(sleep).id() == old(sleep).id(),
      final(sleep)@ == (Sleep { stage: SleepStage::Awake, n_over: old(sleep)@.n_over + 1 }),
  {
    proof { use_type_invariant(self); }
    let tracked inv = self.inv.borrow().borrow(live.here());
    open_local_invariant!(inv => woken => {
      proof {
        WokenInv::look(live, inv.constant(), &woken, seen);
        use_type_invariant(&*sleep);
        woken.sm.look_after_sleep(&woken.now, seen, &mut sleep.state);
      }
    });
  }

  /// Takes out the first task for a poll. `turn` lists its ticket from now on.
  pub fn pop_front(
    &self,
    live: &LiveTasks,
    Tracked(seen): Tracked<&mut QueueSm::seen>,
    Tracked(turn): Tracked<&mut TaskSet>,
  ) -> (r: Option<Turn>)
    requires
      live.wf(),
      self.key().thread == live.ids().thread,
      self.key().live == live.ids().live,
      self.key().members == live.ids().members,
      old(seen).instance_id() == self.key().queue.sm,
      old(turn).id() == self.key().turn,
      old(turn)@ == Set::<nat>::empty(),
    ensures
      final(turn).id() == old(turn).id(),
      final(seen).instance_id() == old(seen).instance_id(),
      ({
        // As the executor saw the queue just before.
        let now = match r {
          Some(_) => Joins { history: final(seen).value().history, taken: old(seen).value().taken },
          None => final(seen).value(),
        };
        &&& now.extends(old(seen).value())
        &&& live.contains_all(now.queue())
        &&& match r {
          Some(t) => now.queue().len() > 0 && now.queue()[0] == t@
            && final(seen).value() == now.pop() && final(seen).value().queue() == now.queue().drop_first(),
          None => now.queue().len() == 0,
        }
      }),
      match r {
        Some(t) => live@.contains(t@)
          && t.holder() == Some(final(turn).id())
          && t.thread() == live.ids().thread
          && final(turn)@ == old(turn)@.insert(t@),
        None => *final(turn) == *old(turn),
      },
  {
    proof { use_type_invariant(self); }
    let tracked here = live.here();
    let tracked inv = self.inv.borrow().borrow(here);
    let tracked mut entry = None;
    let popped;
    open_local_invariant!(inv => woken => {
      let ghost old_woken = woken;
      proof { WokenInv::look(live, inv.constant(), &woken, seen); }
      popped = self.cell.borrow_mut(Tracked(&mut woken.perm)).pop_front();
      if let Some(TaskPtr { ptr }) = popped {
        let ghost r = ptr@.addr as nat;
        assert(old_woken.perm.value()@[0] == ptr);
        let tracked WokenEntry { task, ticket, member } = woken.entries.tracked_remove(r);
        let ghost k = TaskShared::local_key(task.token.element(), task.shared.sm.id());
        let tracked shared = task.shared.dup();
        assert(shared.wf(task.token.element()));
        let tracked task_inv = shared.local.borrow(here);
        let tracked mut moved = None;
        open_local_invariant!(task_inv => local => {
          proof {
            shared.sm.ticket_means_woken(ticket.value(), &local.ghost_state, &ticket, &local.holder);
            live.lemma_is_live(local.live.tracked_borrow());
            live.lemma_same_token(&task, ptr);
            let tracked t = local.leave(k, &shared.sm, ticket, &mut woken.set);
            moved = Some(local.enter(k, &shared.sm, t, turn));
          }
        });
        proof {
          woken.now.value().lemma_pop();
          woken.sm.take_first(&mut woken.now, seen);
          WokenInv::lemma_popped(inv.constant(), old_woken, woken);
          entry = Some((task, moved.tracked_unwrap(), member));
        }
      }
    });
    let TaskPtr { ptr } = popped?;
    let tracked (task, ticket, member) = entry.tracked_unwrap();
    Some(Turn::new(TaskRef::from_raw(ptr, Tracked(task)), Tracked(ticket), Tracked(member)))
  }

  /// Queues a task that was just woken, as part of a step that has the task's own invariant
  /// open: no ticket is ever without a queue.
  #[inline(always)]
  pub(super) fn push(
    ptr: *mut TaskHeader,
    Tracked(entry): Tracked<WokenEntry>,
    Tracked(local): Tracked<&mut Local>,
    to: WakeQueue,
    Tracked(here): Tracked<&IsThread>,
  )
    requires
      entry.unlisted(ptr),
      here@ == entry.task.header().ctx.thread(),
      old(local).agrees(entry.local_key()),
    ensures
      final(local).agrees(entry.local_key()),
      final(local).state == old(local).state,
      final(local).ghost_state == old(local).ghost_state,
      final(local).live == old(local).live,
      final(local).member == old(local).member,
      final(local).holder.value() == Some(Some(entry.task.header().ctx.ids().woken(to).queue.set)),
    opens_invariants [2int]
    no_unwind
  {
    let tracked owner_only;
    {
      let queue = ptr_ref(ptr, Tracked(entry.task.header_perm())).ctx.queue(to);
      proof {
        use_type_invariant(queue);
        owner_only = queue.inv.borrow().dup();
      }
    }
    let tracked inv = owner_only.borrow(here);
    open_local_invariant!(inv => woken => {
      Self::push_open(ptr, Tracked(entry), Tracked(local), to, Tracked(&mut woken), Ghost(inv.constant()));
    });
  }

  /// `push` for the executor, which sees that the task comes last.
  #[inline(always)]
  pub(super) fn push_seen(
    ptr: *mut TaskHeader,
    Tracked(entry): Tracked<WokenEntry>,
    Tracked(local): Tracked<&mut Local>,
    Tracked(here): Tracked<&IsThread>,
    Tracked(seen): Tracked<&mut QueueSm::seen>,
    Tracked(members): Tracked<&TaskSet>,
  )
    requires
      entry.unlisted(ptr),
      members.id() == entry.task.header().ctx.ids().members,
      here@ == entry.task.header().ctx.thread(),
      old(local).agrees(entry.local_key()),
      old(seen).instance_id() == entry.task.header().ctx.ids().local.sm,
    ensures
      final(local).agrees(entry.local_key()),
      final(local).state == old(local).state,
      final(local).ghost_state == old(local).ghost_state,
      final(local).live == old(local).live,
      final(local).member == old(local).member,
      final(local).holder.value() == Some(Some(entry.task.header().ctx.ids().woken(WakeQueue::Local).queue.set)),
      final(seen).instance_id() == old(seen).instance_id(),
      final(seen).value().extends(old(seen).value()),
      final(seen).value().since(old(seen).value()).len() > 0,
      final(seen).value().history.last() == ptr@.addr,
      !final(seen).value().queue().drop_last().contains(ptr@.addr as nat),
      forall |i: int| 0 <= i < final(seen).value().queue().len() ==>
        members@.contains(#[trigger] final(seen).value().queue()[i]),
    opens_invariants [2int]
    no_unwind
  {
    let tracked owner_only;
    {
      let queue = ptr_ref(ptr, Tracked(entry.task.header_perm())).ctx.queue(WakeQueue::Local);
      proof {
        use_type_invariant(queue);
        owner_only = queue.inv.borrow().dup();
      }
    }
    let tracked inv = owner_only.borrow(here);
    open_local_invariant!(inv => woken => {
      proof { woken.sm.extends_seen(&woken.now, seen); }
      Self::push_open(ptr, Tracked(entry), Tracked(local), WakeQueue::Local, Tracked(&mut woken), Ghost(inv.constant()));
      proof {
        woken.sm.look(&woken.now, seen);
        assert(seen.value().queue() =~= old(seen).value().queue() + seen.value().since(old(seen).value()));
        WokenInv::lemma_live(members, inv.constant(), &woken, seen.value().queue().len());
        let queue = woken.perm.value()@;
        assert(queue[queue.len() - 1]@.addr == ptr@.addr);
        assert forall |i: int| 0 <= i < queue.len() - 1 implies seen.value().queue()[i] != ptr@.addr by {
          assert(queue[i]@.addr != queue[queue.len() - 1]@.addr);
        }
      }
    });
  }

  /// `push`, with the queue's invariant open too.
  #[inline(always)]
  fn push_open(
    ptr: *mut TaskHeader,
    Tracked(entry): Tracked<WokenEntry>,
    Tracked(local): Tracked<&mut Local>,
    to: WakeQueue,
    Tracked(woken): Tracked<&mut Woken>,
    Ghost(k): Ghost<WokenKey>,
  )
    requires
      entry.unlisted(ptr),
      k == entry.task.header().ctx.ids().woken(to),
      old(local).agrees(entry.local_key()),
      WokenInv::inv(k, *old(woken)),
    ensures
      final(local).agrees(entry.local_key()),
      final(local).state == old(local).state,
      final(local).ghost_state == old(local).ghost_state,
      final(local).live == old(local).live,
      final(local).member == old(local).member,
      final(local).holder.value() == Some(Some(k.queue.set)),
      WokenInv::inv(k, *final(woken)),
      final(woken).sm == old(woken).sm,
      final(woken).now.value() == old(woken).now.value().push(ptr@.addr as nat),
    opens_invariants none
    no_unwind
  {
    let ghost r = ptr@.addr as nat;
    let ghost old_queue = woken.perm.value()@;
    proof {
      let tracked WokenEntry { task, ticket, member } = entry;
      let tracked mut ticket = ticket;
      if exists |i: int| 0 <= i < old_queue.len() && (#[trigger] old_queue[i])@.addr == ptr@.addr {
        let tracked other = woken.entries.tracked_borrow(r);
        same_address_same_task(task.header_perm(), other.task.header_perm());
        ticket.unique(&other.ticket);
      }
      assert(!woken.set@.contains(r));
      let tracked sm = task.shared.sm.clone();
      let tracked ticket = local.enter(entry.local_key(), &sm, ticket, &mut woken.set);
      woken.entries.tracked_insert(r, WokenEntry { task, ticket, member });
      woken.sm.taken_is_bounded(&woken.now);
      woken.now.value().lemma_push(r);
      woken.sm.join(r, &mut woken.now);
    }
    let header = ptr_ref(ptr, Tracked(woken.entries.tracked_borrow(r).task.header_perm()));
    let queue = header.ctx.queue(to);
    proof { use_type_invariant(queue); }
    queue.cell.borrow_mut(Tracked(&mut woken.perm)).push_back(TaskPtr { ptr });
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
  pub fn shut_down(
    &self,
    Tracked(here): Tracked<&IsThread>,
    Tracked(seen): Tracked<&mut QueueSm::seen>,
    Tracked(live): Tracked<&mut TaskSet>,
    Tracked(members): Tracked<&mut TaskSet>,
  )
    requires
      here@ == self.key().thread,
      old(seen).instance_id() == self.key().queue.sm,
      old(live).id() == self.key().live,
      old(members).id() == self.key().members,
    ensures
      final(live).id() == old(live).id(),
      final(members).id() == old(members).id(),
  {
    proof { use_type_invariant(self); }
    for _ in 0..self.len(Tracked(here))
      invariant
        self.wf(),
        here@ == self.key().thread,
        live.id() == self.key().live,
        live.id() == old(live).id(),
        members.id() == self.key().members,
        members.id() == old(members).id(),
        seen.instance_id() == self.key().queue.sm,
    {
      let tracked inv = self.inv.borrow().borrow(here);
      let tracked mut dropped = None;
      let popped;
      open_local_invariant!(inv => woken => {
        let ghost old_woken = woken;
        popped = self.cell.borrow_mut(Tracked(&mut woken.perm)).pop_front();
        if let Some(TaskPtr { ptr }) = popped {
          let ghost r = ptr@.addr as nat;
          assert(old_woken.perm.value()@[0] == ptr);
          let tracked WokenEntry { task, ticket, member } = woken.entries.tracked_remove(r);
          let ghost k = TaskShared::local_key(task.token.element(), task.shared.sm.id());
          let tracked shared = task.shared.dup();
          assert(shared.wf(task.token.element()));
          let header = ptr_ref(ptr, Tracked(task.header_perm()));
          let tracked task_inv = shared.local.borrow(here);
          open_local_invariant!(task_inv => local => {
            proof {
              shared.sm.ticket_means_woken(ticket.value(), &local.ghost_state, &ticket, &local.holder);
              live.delete_singleton(local.live.tracked_take());
              let tracked ticket = local.leave(k, &shared.sm, ticket, &mut woken.set);
              shared.sm.use_up_ticket(TaskState::Finished, &mut local.ghost_state, ticket, &mut local.holder);
            }
            header.state.write(Tracked(&mut local.state), TaskState::Finished);
          });
          proof {
            members.delete_singleton(member);
            woken.sm.taken_is_bounded(&woken.now);
            woken.now.value().lemma_pop();
            woken.sm.look(&woken.now, seen);
            woken.sm.take_first(&mut woken.now, seen);
            WokenInv::lemma_popped(inv.constant(), old_woken, woken);
            dropped = Some(task);
          }
        }
      });
      if let Some(TaskPtr { ptr }) = popped {
        drop_ref(ptr, Tracked(dropped.tracked_unwrap()));
      }
    }
    let empty = VecDeque::new();
    let tracked inv = self.inv.borrow().borrow(here);
    let _memory;
    open_local_invariant!(inv => woken => {
      _memory = if self.cell.borrow(Tracked(&woken.perm)).len() == 0 {
        self.cell.replace(Tracked(&mut woken.perm), empty)
      } else {
        empty
      };
    });
  }
}

}
