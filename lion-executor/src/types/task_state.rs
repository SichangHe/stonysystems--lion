//! What the proofs know about one task: who refers to it, and who may poll it next.
//!
//! - The count equals the references held: one per `ref` token, plus one while the live set
//!   holds `owner`. Holding either keeps the allocation, so its address is not reused.
//! - A task has exactly one `ticket` while it is woken or being polled, and none otherwise.
//!   The ticket is a linear value: a single queue or the worker polling the task holds it.
//!   Nothing here depends on which thread that is, so that a ticket may later be stolen.
//! - No ticket of a live task gets lost. Verus lets code drop any proof value, so each queue
//!   also owns a `TaskSet`: the tasks whose tickets it must be able to show. While a live task
//!   has a ticket, one of its executor's queues lists the task there (`LocalInv`), and the
//!   membership is locked inside the task's own invariant. It comes out only when the ticket
//!   is used up or moves on. A dropped ticket leaves a set that names a task its queue does
//!   not have, which `Executor::inv` and `WokenInv` rule out.
//! - With the ticket goes a `member`, which shows that the task is live. So every task in a
//!   queue is live, and the log may name it.

use verus_state_machines_macros::tokenized_state_machine;
use vstd::cell::{pcell, CellId};
use vstd::invariant::{AtomicInvariant, InvariantPredicate, LocalInvariant};
use vstd::atomic::PermissionUsize;
use vstd::multiset::Multiset;
use vstd::prelude::*;
use vstd::raw_ptr::PointsTo;
use vstd::resource::Loc;
use vstd::resource::set::{GhostSetAuth, GhostSingleton};
use vstd::thread::{IsThread, ThreadId};
use vstd::tokens::InstanceId;
use super::task_raw::{FuturePerm, TaskHeader};
use super::waker::CtxIds;
#[cfg(verus_keep_ghost)]
use vstd::shared::Shared;
/// vstd leaves the ghost type out of plain builds, where only its name is needed.
#[cfg(not(verus_keep_ghost))]
pub struct Shared<T>(std::marker::PhantomData<T>);

verus! {

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum TaskState {
  /// Waiting for a wake.
  Idle,
  /// A queue holds the ticket.
  Queued,
  /// The worker polling the task holds the ticket, in this state and the next two.
  Running,
  /// Woken during this poll: queue the task again afterwards.
  RunningWoken,
  /// Yielded during this poll: queue the task again afterwards, behind the others.
  RunningDeferred,
  /// Also for a task whose executor is gone. Wakes do nothing.
  Finished,
  /// Stands in for `block_on`'s future, which no queue holds.
  BlockOn,
}

impl TaskState {
  pub open spec fn has_ticket(self) -> bool {
    self is Queued || self is Running || self is RunningWoken || self is RunningDeferred
  }
}

pub type HeaderPerm = PointsTo<TaskHeader>;

/// A set of tasks, by address. Its owner alone can change it, and removing a task takes the
/// task's `GhostSingleton`.
pub type TaskSet = GhostSetAuth<nat>;

/// The queue whose `TaskSet` lists a ticket. None only for a task that is not live yet.
pub type Holder = Option<Loc>;

tokenized_state_machine! {
TaskSm {
  fields {
    #[sharding(variable)] pub n_refs: nat,
    #[sharding(storage_option)] pub header: Option<HeaderPerm>,
    /// Stored unless the owner holds it.
    #[sharding(storage_option)] pub future: Option<FuturePerm>,
    #[sharding(multiset)] pub refs: Multiset<HeaderPerm>,
    /// The live set's reference, and the task's index there.
    #[sharding(option)] pub owner: Option<(HeaderPerm, usize)>,
    #[sharding(variable)] pub live_idx: usize,
    #[sharding(variable)] pub state: TaskState,
    #[sharding(option)] pub ticket: Option<Holder>,
    /// What the ticket says, for those who do not hold it.
    #[sharding(variable)] pub holder: Option<Holder>,
    /// How many polls were started.
    #[sharding(variable)] pub turn: nat,
  }

  #[invariant]
  pub fn refs_agree(&self) -> bool {
    forall |h: HeaderPerm| #[trigger] self.refs.count(h) > 0 ==> self.header == Some(h)
  }

  #[invariant]
  pub fn owner_agrees(&self) -> bool {
    self.owner matches Some((h, i)) ==> self.header == Some(h) && self.live_idx == i
  }

  #[invariant]
  pub fn count_equals_references(&self) -> bool {
    match self.header {
      Some(h) => self.n_refs > 0
        && self.n_refs == self.refs.count(h) + if self.owner is Some { 1nat } else { 0 },
      None => self.n_refs == 0,
    }
  }

  #[invariant]
  pub fn future_stored_unless_owned(&self) -> bool {
    &&& self.future is Some <==> self.header is Some && self.owner is None
    &&& self.future matches Some(f) ==> f.fits(self.header->0)
  }

  #[invariant]
  pub fn one_ticket_while_woken(&self) -> bool {
    &&& self.ticket is Some <==> self.state.has_ticket()
    &&& self.ticket == self.holder
  }

  init! {
    initialize() {
      init n_refs = 0;
      init header = None;
      init future = None;
      init refs = Multiset::empty();
      init owner = None;
      init live_idx = 0;
      init state = TaskState::Idle;
      init ticket = None;
      init holder = None;
      init turn = 0;
    }
  }

  transition! {
    allocate(h: HeaderPerm) {
      require(pre.n_refs == 0);
      require(pre.state is Idle);
      update n_refs = 2;
      update state = TaskState::Queued;
      deposit header += Some(h);
      add refs += {h};
      add owner += Some((h, pre.live_idx));
      add ticket += Some(None);
      update holder = Some(None);
    }
  }

  transition! {
    clone_ref(h: HeaderPerm) {
      have refs >= {h};
      add refs += {h};
      update n_refs = pre.n_refs + 1;
    }
  }

  transition! {
    drop_ref(h: HeaderPerm) {
      remove refs -= {h};
      require(pre.n_refs >= 2);
      update n_refs = (pre.n_refs - 1) as nat;
    }
  }

  transition! {
    drop_last_ref(h: HeaderPerm) {
      remove refs -= {h};
      require(pre.n_refs < 2);
      update n_refs = 0;
      withdraw header -= Some(h);
      withdraw future -= Some(let f);
      assert(f.fits(h));
    }
  }

  /// The live set gives up the task; its reference becomes an ordinary one.
  transition! {
    retire(h: HeaderPerm, i: usize, f: FuturePerm) {
      remove owner -= Some((h, i));
      require(f.fits(h));
      deposit future += Some(f);
      add refs += {h};
    }
  }

  transition! {
    set_live_idx(h: HeaderPerm, i: usize, j: usize) {
      remove owner -= Some((h, i));
      add owner += Some((h, j));
      update live_idx = j;
    }
  }

  transition! {
    wake() {
      require(pre.state is Idle);
      update state = TaskState::Queued;
      add ticket += Some(None);
      update holder = Some(None);
    }
  }

  /// The holder of the ticket is about to poll the task. This forgets earlier wakes, so only
  /// a poll that comes after it may end the turn.
  transition! {
    start_poll() {
      require(pre.state.has_ticket());
      update state = TaskState::Running;
      update turn = pre.turn + 1;
    }
  }

  /// The ticket stays where it is, and the task will be polled again.
  transition! {
    keep_ticket(s: TaskState) {
      require(pre.state.has_ticket() && s.has_ticket() && !(s is Running));
      update state = s;
    }
  }

  transition! {
    move_ticket(from: Holder, to: Holder) {
      remove ticket -= Some(from);
      add ticket += Some(to);
      update holder = Some(to);
    }
  }

  transition! {
    use_up_ticket(s: TaskState) {
      remove ticket -= Some(None);
      require(!s.has_ticket());
      // Not if it was woken since the poll started.
      require(s is Idle ==> pre.state is Running);
      update state = s;
      update holder = None;
    }
  }

  /// The task leaves the live set unfinished: no wake may bring back a ticket.
  transition! {
    cancel() {
      require(!pre.state.has_ticket());
      update state = TaskState::Finished;
    }
  }

  property! {
    ref_guards_header(h: HeaderPerm) {
      have refs >= {h};
      guard header >= Some(h);
    }
  }

  property! {
    ref_is_counted(h: HeaderPerm) {
      have refs >= {h};
      assert(pre.n_refs >= 1);
    }
  }

  property! {
    owner_guards_header(h: HeaderPerm, i: usize) {
      have owner >= Some((h, i));
      guard header >= Some(h);
    }
  }

  property! {
    owner_knows_live_idx(h: HeaderPerm, i: usize) {
      have owner >= Some((h, i));
      assert(pre.live_idx == i);
    }
  }

  property! {
    ticket_means_woken(holder: Holder) {
      have ticket >= Some(holder);
      assert(pre.state.has_ticket());
      assert(pre.holder == Some(holder));
    }
  }

  property! {
    no_holder_without_ticket() {
      assert(pre.holder is Some <==> pre.state.has_ticket());
    }
  }

  #[inductive(initialize)] fn initialize_inductive(post: Self) { }
  #[inductive(allocate)] fn allocate_inductive(pre: Self, post: Self, h: HeaderPerm) { }
  #[inductive(clone_ref)] fn clone_ref_inductive(pre: Self, post: Self, h: HeaderPerm) {
    assert(pre.refs.count(h) > 0);
  }
  #[inductive(drop_ref)] fn drop_ref_inductive(pre: Self, post: Self, h: HeaderPerm) {
    assert(pre.refs.count(h) > 0);
  }
  #[inductive(drop_last_ref)] fn drop_last_ref_inductive(pre: Self, post: Self, h: HeaderPerm) {
    assert(pre.refs.count(h) > 0);
  }
  #[inductive(retire)] fn retire_inductive(pre: Self, post: Self, h: HeaderPerm, i: usize, f: FuturePerm) { }
  #[inductive(set_live_idx)] fn set_live_idx_inductive(pre: Self, post: Self, h: HeaderPerm, i: usize, j: usize) { }
  #[inductive(wake)] fn wake_inductive(pre: Self, post: Self) { }
  #[inductive(start_poll)] fn start_poll_inductive(pre: Self, post: Self) { }
  #[inductive(keep_ticket)] fn keep_ticket_inductive(pre: Self, post: Self, s: TaskState) { }
  #[inductive(move_ticket)] fn move_ticket_inductive(pre: Self, post: Self, from: Holder, to: Holder) { }
  #[inductive(use_up_ticket)] fn use_up_ticket_inductive(pre: Self, post: Self, s: TaskState) { }
  #[inductive(cancel)] fn cancel_inductive(pre: Self, post: Self) { }
}
}

/// Ties the header's atomic count to the ghost count. Opened for one atomic step, by any thread.
pub tracked struct Count {
  pub tracked perm: PermissionUsize,
  pub tracked n_refs: TaskSm::n_refs,
}

pub struct CountInv;

impl InvariantPredicate<(int, InstanceId), Count> for CountInv {
  open spec fn inv(k: (int, InstanceId), v: Count) -> bool {
    &&& v.perm.id() == k.0
    &&& v.n_refs.instance_id() == k.1
    &&& v.perm.value() == v.n_refs.value()
  }
}

/// The header's plain cells and their ghost values, for the owner thread only.
pub tracked struct Local {
  pub tracked state: pcell::PointsTo<TaskState>,
  pub tracked ghost_state: TaskSm::state,
  pub tracked live_idx: pcell::PointsTo<usize>,
  pub tracked ghost_live_idx: TaskSm::live_idx,
  pub tracked holder: TaskSm::holder,
  /// The task's place in the `TaskSet` that `holder` names.
  pub tracked listed: Option<GhostSingleton<nat>>,
  /// The task's place in the `TaskSet` of its executor's `LiveTasks`.
  pub tracked live: Option<GhostSingleton<nat>>,
  /// The task's place in the second such set, while no ticket is out. It goes with the ticket,
  /// so that whoever holds that can show that the task is live.
  pub tracked member: Option<GhostSingleton<nat>>,
}

/// Shows that a wake of a task took effect: the task was seen queued, or due to be queued
/// after the poll that is running, or finished. `block_on`'s stand-in is polled when its
/// flag is set, which no proof covers. Only `Local::noted` and `WakeCtx::send` make one.
pub tracked struct WakeNoted {
  ghost sm_id: InstanceId,
}

impl WakeNoted {
  pub closed spec fn sm_id(self) -> InstanceId {
    self.sm_id
  }
}

pub struct LocalInv;

pub ghost struct LocalInvKey {
  pub state: CellId,
  pub live_idx: CellId,
  pub sm_id: InstanceId,
  pub addr: nat,
  pub ids: CtxIds,
}

impl InvariantPredicate<LocalInvKey, Local> for LocalInv {
  open spec fn inv(k: LocalInvKey, v: Local) -> bool {
    &&& v.agrees(k)
    &&& v.state.value() is Idle ==> v.live is Some && v.member is Some
    &&& v.state.value() is Finished || v.state.value() is BlockOn ==> v.live is None
    &&& v.listed is Some ==> v.live is Some
    &&& v.live is Some && v.state.value().has_ticket() ==>
          (v.holder.value() matches Some(Some(set)) && k.ids.has_queue(set))
  }
}

impl Local {
  /// The parts of `LocalInv` that hold at every step.
  pub open spec fn agrees(self, k: LocalInvKey) -> bool {
    let v = self;
    &&& v.state.id() == k.state
    &&& v.live_idx.id() == k.live_idx
    &&& v.ghost_state.instance_id() == k.sm_id
    &&& v.ghost_live_idx.instance_id() == k.sm_id
    &&& v.holder.instance_id() == k.sm_id
    &&& *v.state.value() == v.ghost_state.value()
    &&& *v.live_idx.value() == v.ghost_live_idx.value()
    &&& match v.listed {
      Some(m) => m@ == k.addr && v.holder.value() == Some(Some(m.id())),
      None => !(v.holder.value() matches Some(Some(_))),
    }
    &&& v.live matches Some(m) ==> m@ == k.addr && m.id() == k.ids.live
    &&& v.member matches Some(m) ==> m@ == k.addr && m.id() == k.ids.members
  }

  pub proof fn noted(tracked &self, k: LocalInvKey) -> (tracked r: WakeNoted)
    requires
      self.agrees(k),
      !(self.state.value() is Idle) && !(self.state.value() is Running),
    ensures
      r.sm_id() == k.sm_id,
  {
    WakeNoted { sm_id: k.sm_id }
  }

  /// Lists an unlisted ticket in `set`.
  pub proof fn enter(
    tracked &mut self,
    k: LocalInvKey,
    tracked sm: &TaskSm::Instance,
    tracked ticket: TaskSm::ticket,
    tracked set: &mut TaskSet,
  ) -> (tracked r: TaskSm::ticket)
    requires
      old(self).agrees(k),
      sm.id() == k.sm_id,
      ticket.instance_id() == k.sm_id,
      ticket.value() is None,
      !old(set)@.contains(k.addr),
    ensures
      final(self).agrees(k),
      final(self).state == old(self).state,
      final(self).ghost_state == old(self).ghost_state,
      final(self).live == old(self).live,
      final(self).member == old(self).member,
      final(self).holder.value() == Some(r.value()),
      r.instance_id() == k.sm_id,
      r.value() == Some(final(set).id()),
      final(set).id() == old(set).id(),
      final(set)@ == old(set)@.insert(k.addr),
  {
    self.listed = Some(set.insert(k.addr));
    sm.move_ticket(None, Some(set.id()), ticket, &mut self.holder)
  }

  /// Takes a ticket off `set`, which listed it.
  pub proof fn leave(
    tracked &mut self,
    k: LocalInvKey,
    tracked sm: &TaskSm::Instance,
    tracked ticket: TaskSm::ticket,
    tracked set: &mut TaskSet,
  ) -> (tracked r: TaskSm::ticket)
    requires
      old(self).agrees(k),
      sm.id() == k.sm_id,
      ticket.instance_id() == k.sm_id,
      ticket.value() == Some(old(set).id()),
    ensures
      final(self).agrees(k),
      final(self).state == old(self).state,
      final(self).ghost_state == old(self).ghost_state,
      final(self).live == old(self).live,
      final(self).member == old(self).member,
      final(self).holder.value() == Some(r.value()),
      r.instance_id() == k.sm_id,
      r.value() is None,
      final(set).id() == old(set).id(),
      final(set)@ == old(set)@.remove(k.addr),
  {
    sm.ticket_means_woken(ticket.value(), &self.ghost_state, &ticket, &self.holder);
    set.delete_singleton(self.listed.tracked_take());
    sm.move_ticket(ticket.value(), None, ticket, &mut self.holder)
  }
}

/// Yields the invariant for some plain cells only on their owner thread.
#[verifier::reject_recursive_types(K)]
#[verifier::reject_recursive_types(V)]
#[verifier::reject_recursive_types(P)]
pub tracked struct OwnerThreadOnly<K, V, P: InvariantPredicate<K, V>> {
  ghost thread: ThreadId,
  tracked inv: Shared<LocalInvariant<K, V, P>>,
}

impl<K, V, P: InvariantPredicate<K, V>> OwnerThreadOnly<K, V, P> {
  pub closed spec fn constant(self) -> K {
    self.inv@.constant()
  }

  /// The owner thread.
  pub closed spec fn thread(self) -> ThreadId {
    self.thread
  }

  pub proof fn borrow(tracked &self, tracked here: &IsThread)
    -> (tracked r: &LocalInvariant<K, V, P>)
    requires
      here@ == self.thread(),
    ensures
      r.constant() == self.constant(),
      r.namespace() == self.namespace(),
  {
    self.inv.borrow()
  }

  pub closed spec fn namespace(self) -> int {
    self.inv@.namespace()
  }

  pub proof fn new(thread: ThreadId, k: K, tracked v: V, namespace: int) -> (tracked r: Self)
    requires
      P::inv(k, v),
    ensures
      r.thread() == thread,
      r.constant() == k,
      r.namespace() == namespace,
  {
    OwnerThreadOnly { thread, inv: Shared::new(LocalInvariant::new(k, v, namespace)) }
  }

  pub proof fn dup(tracked &self) -> (tracked r: Self)
    ensures
      r.thread() == self.thread(),
      r.constant() == self.constant(),
      r.namespace() == self.namespace(),
  {
    OwnerThreadOnly { thread: self.thread, inv: self.inv.clone() }
  }
}

/// What every reference to a task shares.
pub tracked struct TaskShared {
  pub tracked sm: TaskSm::Instance,
  pub tracked count: Shared<AtomicInvariant<(int, InstanceId), Count, CountInv>>,
  pub tracked local: OwnerThreadOnly<LocalInvKey, Local, LocalInv>,
}

impl TaskShared {
  pub open spec fn wf(self, h: HeaderPerm) -> bool {
    &&& self.sm.id() == h.value().sm_id@
    &&& self.count@.constant() == (h.value().n_refs.id(), self.sm.id())
    &&& self.local.constant() == Self::local_key(h, self.sm.id())
    &&& self.local.thread() == h.value().ctx.thread()
    &&& self.local.namespace() == 1
  }

  pub open spec fn local_key(h: HeaderPerm, sm_id: InstanceId) -> LocalInvKey {
    LocalInvKey {
      state: h.value().state.id(),
      live_idx: h.value().live_idx.id(),
      sm_id,
      addr: h.ptr()@.addr as nat,
      ids: h.value().ctx.ids(),
    }
  }

  pub proof fn new(
    h: HeaderPerm,
    tracked sm: TaskSm::Instance,
    tracked count: Count,
    tracked local: Local,
  ) -> (tracked r: Self)
    requires
      sm.id() == h.value().sm_id@,
      CountInv::inv((h.value().n_refs.id(), sm.id()), count),
      LocalInv::inv(Self::local_key(h, sm.id()), local),
    ensures
      r.wf(h),
      r.sm == sm,
  {
    let tracked local = OwnerThreadOnly::new(h.value().ctx.thread(), Self::local_key(h, sm.id()), local, 1);
    TaskShared {
      sm,
      count: Shared::new(AtomicInvariant::new((h.value().n_refs.id(), sm.id()), count, 0)),
      local,
    }
  }

  pub proof fn dup(tracked &self) -> (tracked r: Self)
    ensures
      forall |h: HeaderPerm| self.wf(h) ==> #[trigger] r.wf(h),
      r.sm == self.sm,
  {
    TaskShared {
      sm: self.sm.clone(),
      count: self.count.clone(),
      local: self.local.dup(),
    }
  }
}

}
