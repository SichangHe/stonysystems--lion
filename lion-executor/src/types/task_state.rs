//! What the proofs know about one task: who refers to it, and who may poll it next.
//!
//! - The count equals the references held: one per `ref` token, plus one while the live set
//!   holds `owner`. Holding either keeps the allocation, so its address is not reused.
//! - A task has exactly one `ticket` while it is woken or being polled, and none otherwise.
//!   The ticket is a linear value: a single queue or the worker polling the task holds it.
//!   Nothing here depends on which thread that is, so that a ticket may later be stolen.

use verus_state_machines_macros::tokenized_state_machine;
use vstd::cell::{pcell, CellId};
use vstd::invariant::{AtomicInvariant, InvariantPredicate, LocalInvariant};
use vstd::atomic::PermissionUsize;
use vstd::multiset::Multiset;
use vstd::prelude::*;
use vstd::raw_ptr::PointsTo;
use vstd::thread::{IsThread, ThreadId};
use vstd::tokens::InstanceId;
use super::task_raw::{FuturePerm, TaskHeader};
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
    #[sharding(option)] pub ticket: Option<()>,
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
    self.ticket is Some <==> self.state.has_ticket()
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
      add ticket += Some(());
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
      add ticket += Some(());
    }
  }

  /// The ticket stays where it is.
  transition! {
    keep_ticket(s: TaskState) {
      require(pre.state.has_ticket() && s.has_ticket());
      update state = s;
    }
  }

  transition! {
    use_up_ticket(s: TaskState) {
      remove ticket -= Some(());
      require(!s.has_ticket());
      update state = s;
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
    ticket_means_woken() {
      have ticket >= Some(());
      assert(pre.state.has_ticket());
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
  #[inductive(keep_ticket)] fn keep_ticket_inductive(pre: Self, post: Self, s: TaskState) { }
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
}

pub struct LocalInv;

impl InvariantPredicate<(CellId, CellId, InstanceId), Local> for LocalInv {
  open spec fn inv(k: (CellId, CellId, InstanceId), v: Local) -> bool {
    &&& v.state.id() == k.0
    &&& v.live_idx.id() == k.1
    &&& v.ghost_state.instance_id() == k.2
    &&& v.ghost_live_idx.instance_id() == k.2
    &&& *v.state.value() == v.ghost_state.value()
    &&& *v.live_idx.value() == v.ghost_live_idx.value()
  }
}

pub type LocalInvKey = (CellId, CellId, InstanceId);

/// Yields the invariant for the plain cells only on the owner thread.
pub tracked struct OwnerThreadOnly {
  ghost thread: ThreadId,
  tracked inv: Shared<LocalInvariant<LocalInvKey, Local, LocalInv>>,
}

impl OwnerThreadOnly {
  pub closed spec fn constant(self) -> LocalInvKey {
    self.inv@.constant()
  }

  /// The owner thread.
  pub closed spec fn thread(self) -> ThreadId {
    self.thread
  }

  pub proof fn borrow(tracked &self, tracked here: &IsThread)
    -> (tracked r: &LocalInvariant<LocalInvKey, Local, LocalInv>)
    requires
      here@ == self.thread(),
    ensures
      r.constant() == self.constant(),
  {
    self.inv.borrow()
  }
}

/// What every reference to a task shares.
pub tracked struct TaskShared {
  pub tracked sm: TaskSm::Instance,
  pub tracked count: Shared<AtomicInvariant<(int, InstanceId), Count, CountInv>>,
  pub tracked local: OwnerThreadOnly,
}

impl TaskShared {
  pub open spec fn wf(self, header: TaskHeader) -> bool {
    &&& self.sm.id() == header.sm_id@
    &&& self.count@.constant() == (header.n_refs.id(), self.sm.id())
    &&& self.local.constant() == (header.state.id(), header.live_idx.id(), self.sm.id())
    &&& self.local.thread() == header.ctx.thread()
  }

  pub proof fn new(
    header: TaskHeader,
    tracked sm: TaskSm::Instance,
    tracked count: Count,
    tracked local: Local,
  ) -> (tracked r: Self)
    requires
      sm.id() == header.sm_id@,
      CountInv::inv((header.n_refs.id(), sm.id()), count),
      LocalInv::inv((header.state.id(), header.live_idx.id(), sm.id()), local),
    ensures
      r.wf(header),
      r.sm == sm,
  {
    let tracked local = LocalInvariant::new((header.state.id(), header.live_idx.id(), sm.id()), local, 1);
    TaskShared {
      sm,
      count: Shared::new(AtomicInvariant::new((header.n_refs.id(), sm.id()), count, 0)),
      local: OwnerThreadOnly { thread: header.ctx.thread(), inv: Shared::new(local) },
    }
  }

  pub proof fn dup(tracked &self) -> (tracked r: Self)
    ensures
      forall |h: TaskHeader| self.wf(h) ==> #[trigger] r.wf(h),
      r.sm == self.sm,
  {
    TaskShared {
      sm: self.sm.clone(),
      count: self.count.clone(),
      local: OwnerThreadOnly { thread: self.local.thread, inv: self.local.inv.clone() },
    }
  }
}

}
