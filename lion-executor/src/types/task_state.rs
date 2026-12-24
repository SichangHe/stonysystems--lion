//! What the proofs know about one task: who refers to it, and who may poll it next.
//!
//! - The count equals the references held: one per `ref` token, plus one while the live set
//!   holds `owner`. Holding either keeps the allocation, so its address is not reused.
//! - A task has exactly one `ticket` while it is woken or being polled, and none otherwise.
//!   The ticket is a linear value: a single queue or the worker polling the task holds it.
//!   Nothing here depends on which thread that is, so that a ticket may later be stolen.
//! - No ticket of a live task gets lost. Verus lets code drop any proof value, so each queue
//!   also owns a `TaskSet`: the tasks whose tickets it must be able to show. While a live task
//!   has a ticket, one of its executor's queues lists the task there (`BitsInv`), and the
//!   membership is locked inside the task's own invariant. It comes out only when the ticket
//!   is used up or moves on. A dropped ticket leaves a set that names a task its queue does
//!   not have, which `Executor::inv` and `WokenInv` rule out. A ticket in the global queue is in
//!   no such set: that the wake got there shows in the queue's log, see `WakeNoted`.
//! - With the ticket goes a `member`, which shows that the task is live. So every task in a
//!   queue is live, and the log may name it.

use verus_state_machines_macros::tokenized_state_machine;
use vstd::cell::{pcell, CellId};
use vstd::invariant::{AtomicInvariant, InvariantPredicate, LocalInvariant};
use vstd::atomic::{PermissionU8, PermissionUsize};
use vstd::multiset::Multiset;
use vstd::prelude::*;
use vstd::raw_ptr::PointsTo;
use vstd::resource::Loc;
use vstd::resource::set::{GhostSetAuth, GhostSingleton};
use vstd::thread::{IsThread, ThreadId};
use vstd::tokens::{ElementToken, InstanceId, KeyValueToken};
use super::task_raw::{FuturePerm, TaskHeader};
use super::global_queue::{GlobalSm, IdSm, LiveIds};
use super::task::TaskRef;
use lion_executor_spec::events::{How, Joined};
use super::waker::CtxIds;
use super::TID;
#[cfg(verus_keep_ghost)]
pub(super) use vstd::shared::Shared;
/// vstd leaves the ghost type out of plain builds, where only its name is needed.
#[cfg(not(verus_keep_ghost))]
pub struct Shared<T>(std::marker::PhantomData<T>);

verus! {

/// The task's state, in one atomic byte. Whoever sets this bit while no other is set has won the
/// wake, and must put the task into a queue. The worker clears it when it starts a poll.
pub const QUEUED: u8 = 1;
pub const RUNNING: u8 = 2;
/// Only together with the two above: when the poll ends, the task goes into the global queue.
pub const YIELDED: u8 = 4;
/// The task finished, or its executor went away before it did.
pub const DONE: u8 = 8;
/// The task is not yet among the live tasks.
pub const NEW: u8 = 16;
/// Stands in for `block_on`'s future.
pub const BLOCK_ON: u8 = 32;

/// What the bits say.
pub ghost enum TaskState {
  /// Spawned, and not yet among the live tasks. It waits in the local or the global queue.
  New,
  /// Waiting for a wake.
  Idle,
  /// Woken: the ticket is in a queue, with `Executor::take_one`, or with the thread that won the
  /// wake and is about to put it into the global queue.
  Queued,
  /// The worker polling the task holds the ticket, in this state and the next two.
  Running,
  /// Woken during this poll: queue the task again afterwards.
  RunningWoken,
  /// Yielded during this poll: afterwards the task goes into the global queue.
  RunningYielded,
  /// Wakes do nothing in this state. The task finished, or the executor went away before.
  Done,
  /// Stands in for `block_on`'s future, which no queue holds.
  BlockOn,
}

impl TaskState {
  pub open spec fn has_ticket(self) -> bool {
    self is Queued || self is Running || self is RunningWoken || self is RunningYielded
  }

  /// `bits` stand for this state. Late wakes may set `QUEUED` in the last two.
  pub open spec fn is(self, bits: u8) -> bool {
    match self {
      TaskState::New => bits == 16,
      TaskState::Idle => bits == 0,
      TaskState::Queued => bits == 1,
      TaskState::Running => bits == 2,
      TaskState::RunningWoken => bits == 3,
      TaskState::RunningYielded => bits == 7,
      TaskState::Done => bits == 8 || bits == 9,
      TaskState::BlockOn => bits == 32 || bits == 33,
    }
  }

  /// After a wake, which sets `QUEUED`.
  pub open spec fn woken(self) -> TaskState {
    match self {
      TaskState::Idle => TaskState::Queued,
      TaskState::Running => TaskState::RunningWoken,
      _ => self,
    }
  }

  proof fn lemma_woken(self, bits: u8)
    requires self.is(bits) && !(self is New),
    ensures self.woken().is(bits | QUEUED),
  {
    assert(0u8 | 1 == 1 && 1u8 | 1 == 1 && 2u8 | 1 == 3 && 3u8 | 1 == 3 && 7u8 | 1 == 7
      && 8u8 | 1 == 9 && 9u8 | 1 == 9 && 32u8 | 1 == 33 && 33u8 | 1 == 33) by (bit_vector);
  }
}

/// What is left of the bits after a poll.
pub proof fn lemma_after_poll()
  ensures
    1u8 & AFTER_POLL == 1 && 2u8 & AFTER_POLL == 0 && 3u8 & AFTER_POLL == 1 && 7u8 & AFTER_POLL == 1,
{
  assert(1u8 & 249 == 1 && 2u8 & 249 == 0 && 3u8 & 249 == 1 && 7u8 & 249 == 1) by (bit_vector);
}

/// `RUNNING` and `QUEUED`.
pub const RUNNING_WOKEN: u8 = 3;

/// `RUNNING`, `YIELDED` and `QUEUED`.
pub const RUNNING_YIELDED: u8 = 7;

/// All but `RUNNING` and `YIELDED`.
pub const AFTER_POLL: u8 = 249;

pub type HeaderPerm = PointsTo<TaskHeader>;

/// A set of tasks, by address. Its owner alone can change it, and removing a task takes the
/// task's `GhostSingleton`.
pub type TaskSet = GhostSetAuth<nat>;

/// Where a ticket is.
pub ghost enum Place {
  /// In a queue, or with a turn, whose `TaskSet` lists it.
  Listed(Loc),
  /// In the global queue, or with the thread that won the wake and is about to put it there.
  Sent,
  /// In the global queue, or on the way there, because the task yielded.
  Yielded,
}

/// None only on the way from one place to another.
pub type Holder = Option<Place>;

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
    /// Goes with a new task instead of a ticket. Whoever has it may make the task live.
    #[sharding(option)] pub newcomer: Option<()>,
    /// The task is no longer new.
    #[sharding(persistent_option)] pub accepted: Option<()>,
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

  #[invariant]
  pub fn newcomer_while_new(&self) -> bool {
    &&& self.newcomer is Some <==> self.state is New
    &&& self.accepted is Some ==> !(self.state is New)
  }

  init! {
    initialize() {
      init n_refs = 0;
      init header = None;
      init future = None;
      init refs = Multiset::empty();
      init owner = None;
      init live_idx = 0;
      init state = TaskState::New;
      init ticket = None;
      init newcomer = Some(());
      init accepted = None;
      init holder = None;
      init turn = 0;
    }
  }

  transition! {
    allocate(h: HeaderPerm) {
      require(pre.n_refs == 0);
      update n_refs = 2;
      deposit header += Some(h);
      add refs += {h};
      add owner += Some((h, pre.live_idx));
    }
  }

  /// A new task becomes live, and is woken.
  transition! {
    accept() {
      remove newcomer -= Some(());
      add accepted (union)= Some(());
      update state = TaskState::Queued;
      add ticket += Some(None);
      update holder = Some(None);
    }
  }

  /// A new task never becomes live.
  transition! {
    turn_away(s: TaskState) {
      remove newcomer -= Some(());
      require(!s.has_ticket() && !(s is New));
      add accepted (union)= Some(());
      update state = s;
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
      require(!s.has_ticket() && !(s is New));
      // Not if it was woken since the poll started.
      require(s is Idle ==> pre.state is Running);
      update state = s;
      update holder = None;
    }
  }

  /// The task leaves the live set unfinished: no wake may bring back a ticket.
  transition! {
    cancel() {
      require(!pre.state.has_ticket() && !(pre.state is New));
      update state = TaskState::Done;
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
    ticket_agrees(holder: Holder) {
      have ticket >= Some(holder);
      assert(pre.holder == Some(holder));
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
    newcomer_has_no_ticket(holder: Holder) {
      have newcomer >= Some(());
      have ticket >= Some(holder);
      assert(false);
    }
  }

  property! {
    newcomer_is_new() {
      have newcomer >= Some(());
      assert(pre.state is New);
    }
  }

  property! {
    accepted_is_not_new() {
      have accepted >= Some(());
      assert(!(pre.state is New));
    }
  }

  property! {
    no_holder_without_ticket() {
      assert(pre.holder is Some <==> pre.state.has_ticket());
    }
  }

  #[inductive(initialize)] fn initialize_inductive(post: Self) { }
  #[inductive(allocate)] fn allocate_inductive(pre: Self, post: Self, h: HeaderPerm) { }
  #[inductive(accept)] fn accept_inductive(pre: Self, post: Self) { }
  #[inductive(turn_away)] fn turn_away_inductive(pre: Self, post: Self, s: TaskState) { }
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

/// The task's bits and what goes with them. Opened for one atomic step, by any thread.
pub tracked struct Bits {
  pub tracked perm: PermissionU8,
  pub tracked state: TaskSm::state,
  pub tracked holder: TaskSm::holder,
  /// The task's place in the `TaskSet` that `holder` names.
  pub tracked listed: Option<GhostSingleton<nat>>,
  /// The task's place in the `TaskSet` of its executor's `LiveTasks`.
  pub tracked live: Option<GhostSingleton<nat>>,
  /// The task's place in the second such set, while no ticket is out. It goes with the ticket,
  /// so that whoever holds that can show that the task is live.
  pub tracked member: Option<GhostSingleton<nat>>,
  /// Of a task that yielded and is in the global queue.
  pub tracked slot: Option<IdSm::yield_slots>,
}

/// Shows that a wake of a task took effect: the task was seen queued, or due to be queued
/// after the poll that is running, or finished, or the wake is in the log of the global queue.
/// `block_on`'s stand-in is polled when its flag is set, which no proof covers. Only
/// `Bits::noted` and `WakeNoted::sent` make one.
pub tracked struct WakeNoted {
  ghost sm_id: InstanceId,
}

impl WakeNoted {
  /// From the wake's record in the global queue's log.
  pub proof fn sent(tracked sent: &GlobalSm::sent, task: &TaskRef) -> (tracked r: Self)
    requires
      sent.value() == (Joined { id: task.id(), how: How::Woken }),
      sent.instance_id() == task.ctx_ids().global,
    ensures
      r.sm_id() == task.sm_id(),
  {
    WakeNoted { sm_id: task.sm_id() }
  }

  pub closed spec fn sm_id(self) -> InstanceId {
    self.sm_id
  }
}

pub struct BitsInv;

pub ghost struct BitsKey {
  pub bits: int,
  pub sm_id: InstanceId,
  pub addr: nat,
  pub id: TID,
  pub ids: CtxIds,
}

impl InvariantPredicate<BitsKey, Bits> for BitsInv {
  open spec fn inv(k: BitsKey, v: Bits) -> bool {
    &&& v.agrees(k)
    &&& v.state.value() is Idle ==> v.live is Some && v.member is Some
    &&& v.state.value().has_ticket() ==>
          v.live is Some && match v.holder.value() {
            Some(Some(Place::Listed(set))) => set == k.ids.turn || set == k.ids.local.set,
            Some(Some(_)) => true,
            _ => false,
          }
  }
}

impl Bits {
  /// The parts of `BitsInv` that hold at every step.
  pub open spec fn agrees(self, k: BitsKey) -> bool {
    &&& self.state.value().is(self.perm.value())
    &&& self.agrees_but_state(k)
  }

  /// `agrees`, in the middle of a change to the bits.
  pub open spec fn agrees_but_state(self, k: BitsKey) -> bool {
    let v = self;
    &&& v.perm.id() == k.bits
    &&& v.state.instance_id() == k.sm_id
    &&& v.holder.instance_id() == k.sm_id
    &&& match v.listed {
      Some(m) => m@ == k.addr && v.holder.value() == Some(Some(Place::Listed(m.id()))),
      None => !(v.holder.value() matches Some(Some(Place::Listed(_)))),
    }
    &&& v.slot is Some <==> v.holder.value() == Some(Some(Place::Yielded))
    &&& v.slot matches Some(t) ==> t.element() == k.id && t.instance_id() == k.ids.tasks
    &&& v.live matches Some(m) ==> m@ == k.addr && m.id() == k.ids.live
    &&& v.member matches Some(m) ==> m@ == k.addr && m.id() == k.ids.members
  }

  /// All but the ticket's place is as in `old`.
  pub open spec fn keeps(self, old: Self) -> bool {
    &&& self.perm == old.perm
    &&& self.state == old.state
    &&& self.live == old.live
    &&& self.member == old.member
  }

  pub proof fn noted(tracked &self, k: BitsKey) -> (tracked r: WakeNoted)
    requires
      self.agrees(k),
      !(self.state.value() is Idle) && !(self.state.value() is Running),
    ensures
      r.sm_id() == k.sm_id,
  {
    WakeNoted { sm_id: k.sm_id }
  }

  /// The bit `QUEUED` was just set. If the task was idle, whoever did that has the ticket now,
  /// and must list it or `send` it in this same step.
  pub proof fn wake(tracked &mut self, k: BitsKey, tracked sm: &TaskSm::Instance, tracked accepted: &TaskSm::accepted, before: Bits)
    -> (tracked r: Option<(TaskSm::ticket, GhostSingleton<nat>)>)
    requires
      BitsInv::inv(k, before),
      sm.id() == k.sm_id && accepted.instance_id() == k.sm_id,
      *old(self) == (Bits { perm: old(self).perm, ..before }),
      old(self).perm.id() == before.perm.id(),
      old(self).perm.value() == before.perm.value() | QUEUED,
    ensures
      final(self).agrees(k),
      final(self).state.value() == before.state.value().woken(),
      r is Some <==> before.perm.value() == 0,
      match r {
        Some((ticket, member)) => {
          &&& final(self).state.value() is Queued && final(self).live is Some
          &&& ticket.instance_id() == k.sm_id && ticket.value() is None
          &&& final(self).holder.value() == Some(ticket.value())
          &&& member.id() == k.ids.members && member@ == k.addr
        },
        None => BitsInv::inv(k, *final(self)),
      },
  {
    sm.accepted_is_not_new(&self.state, accepted);
    before.state.value().lemma_woken(before.perm.value());
    if before.state.value() is Idle {
      sm.no_holder_without_ticket(&self.state, &self.holder);
      let tracked ticket = sm.wake(&mut self.state, &mut self.holder);
      Some((ticket, self.member.tracked_take()))
    } else {
      if before.state.value() is Running {
        sm.keep_ticket(TaskState::RunningWoken, &mut self.state);
      }
      None
    }
  }

  /// The ticket will go into the global queue. The log says already that it is on its way.
  pub proof fn send(
    tracked &mut self,
    k: BitsKey,
    tracked sm: &TaskSm::Instance,
    tracked ticket: TaskSm::ticket,
    tracked waking: &GlobalSm::waking,
  )
    -> (tracked r: TaskSm::ticket)
    requires
      old(self).agrees(k),
      sm.id() == k.sm_id,
      ticket.instance_id() == k.sm_id,
      ticket.value() is None,
      waking.instance_id() == k.ids.global && waking.value() == k.id,
    ensures
      final(self).agrees(k),
      final(self).keeps(*old(self)),
      final(self).holder.value() == Some(r.value()),
      r.instance_id() == k.sm_id,
      r.value() == Some(Place::Sent),
  {
    sm.ticket_agrees(None, &ticket, &self.holder);
    sm.move_ticket(None, Some(Place::Sent), ticket, &mut self.holder)
  }

  /// The worker took it out of the global queue.
  pub proof fn arrive(tracked &mut self, k: BitsKey, tracked sm: &TaskSm::Instance, tracked ticket: TaskSm::ticket)
    -> (tracked r: TaskSm::ticket)
    requires
      old(self).agrees(k),
      sm.id() == k.sm_id,
      ticket.instance_id() == k.sm_id,
      ticket.value() == Some(Place::Sent),
    ensures
      final(self).agrees(k),
      final(self).keeps(*old(self)),
      final(self).holder.value() == Some(r.value()),
      r.instance_id() == k.sm_id,
      r.value() is None,
  {
    sm.ticket_agrees(ticket.value(), &ticket, &self.holder);
    sm.move_ticket(ticket.value(), None, ticket, &mut self.holder)
  }

  /// Lists an unlisted ticket in `set`.
  pub proof fn enter(
    tracked &mut self,
    k: BitsKey,
    tracked sm: &TaskSm::Instance,
    tracked ticket: TaskSm::ticket,
    tracked set: &mut TaskSet,
  ) -> (tracked r: TaskSm::ticket)
    requires
      old(self).agrees_but_state(k),
      sm.id() == k.sm_id,
      ticket.instance_id() == k.sm_id,
      ticket.value() is None,
      !old(set)@.contains(k.addr),
    ensures
      final(self).agrees_but_state(k),
      final(self).keeps(*old(self)),
      final(self).holder.value() == Some(r.value()),
      r.instance_id() == k.sm_id,
      r.value() == Some(Place::Listed(final(set).id())),
      final(set).id() == old(set).id(),
      final(set)@ == old(set)@.insert(k.addr),
  {
    sm.ticket_agrees(None, &ticket, &self.holder);
    self.listed = Some(set.insert(k.addr));
    sm.move_ticket(None, Some(Place::Listed(set.id())), ticket, &mut self.holder)
  }

  /// Takes a ticket off `set`, which listed it.
  pub proof fn leave(
    tracked &mut self,
    k: BitsKey,
    tracked sm: &TaskSm::Instance,
    tracked ticket: TaskSm::ticket,
    tracked set: &mut TaskSet,
  ) -> (tracked r: TaskSm::ticket)
    requires
      old(self).agrees_but_state(k),
      sm.id() == k.sm_id,
      ticket.instance_id() == k.sm_id,
      ticket.value() == Some(Place::Listed(old(set).id())),
    ensures
      final(self).agrees_but_state(k),
      final(self).keeps(*old(self)),
      final(self).holder.value() == Some(r.value()),
      r.instance_id() == k.sm_id,
      r.value() is None,
      final(set).id() == old(set).id(),
      final(set)@ == old(set)@.remove(k.addr),
  {
    sm.ticket_agrees(ticket.value(), &ticket, &self.holder);
    set.delete_singleton(self.listed.tracked_take());
    sm.move_ticket(ticket.value(), None, ticket, &mut self.holder)
  }

  /// The ticket goes into the global queue.
  pub proof fn begin_yield(
    tracked &mut self,
    k: BitsKey,
    tracked sm: &TaskSm::Instance,
    tracked ticket: TaskSm::ticket,
    tracked ids: &mut LiveIds,
  ) -> (tracked r: TaskSm::ticket)
    requires
      old(self).agrees_but_state(k),
      sm.id() == k.sm_id,
      ticket.instance_id() == k.sm_id,
      ticket.value() is None,
      old(ids).wf() && old(ids).id() == k.ids.tasks,
    ensures
      final(self).agrees_but_state(k),
      final(self).keeps(*old(self)),
      final(self).holder.value() == Some(r.value()),
      r.instance_id() == k.sm_id,
      r.value() == Some(Place::Yielded),
      final(ids).wf() && final(ids).id() == old(ids).id() && final(ids)@ == old(ids)@,
      final(ids).yielded() == old(ids).yielded().insert(k.id),
  {
    sm.ticket_agrees(None, &ticket, &self.holder);
    self.slot = Some(ids.begin_yield(k.id));
    sm.move_ticket(None, Some(Place::Yielded), ticket, &mut self.holder)
  }

  /// And comes out again.
  pub proof fn end_yield(
    tracked &mut self,
    k: BitsKey,
    tracked sm: &TaskSm::Instance,
    tracked ticket: TaskSm::ticket,
    tracked ids: &mut LiveIds,
  ) -> (tracked r: TaskSm::ticket)
    requires
      old(self).agrees_but_state(k),
      sm.id() == k.sm_id,
      ticket.instance_id() == k.sm_id,
      ticket.value() == Some(Place::Yielded),
      old(ids).wf() && old(ids).id() == k.ids.tasks,
    ensures
      final(self).agrees_but_state(k),
      final(self).keeps(*old(self)),
      final(self).holder.value() == Some(r.value()),
      r.instance_id() == k.sm_id,
      r.value() is None,
      final(ids).wf() && final(ids).id() == old(ids).id() && final(ids)@ == old(ids)@,
      old(ids).yielded().count(k.id) > 0,
      final(ids).yielded() == old(ids).yielded().remove(k.id),
  {
    sm.ticket_agrees(ticket.value(), &ticket, &self.holder);
    ids.end_yield(self.slot.tracked_take());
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

/// The header's `live_idx`, for the owner thread only.
pub tracked struct LiveIdx {
  pub tracked cell: pcell::PointsTo<usize>,
  pub tracked idx: TaskSm::live_idx,
}

pub struct LiveIdxInv;

impl InvariantPredicate<(CellId, InstanceId), LiveIdx> for LiveIdxInv {
  open spec fn inv(k: (CellId, InstanceId), v: LiveIdx) -> bool {
    &&& v.cell.id() == k.0
    &&& v.idx.instance_id() == k.1
    &&& *v.cell.value() == v.idx.value()
  }
}

/// What every reference to a task shares.
pub tracked struct TaskShared {
  pub tracked sm: TaskSm::Instance,
  pub tracked count: Shared<AtomicInvariant<(int, InstanceId), Count, CountInv>>,
  pub tracked bits: Shared<AtomicInvariant<BitsKey, Bits, BitsInv>>,
  pub tracked live_idx: OwnerThreadOnly<(CellId, InstanceId), LiveIdx, LiveIdxInv>,
}

impl TaskShared {
  pub open spec fn wf(self, h: HeaderPerm) -> bool {
    &&& self.sm.id() == h.value().sm_id@
    &&& self.count@.constant() == (h.value().n_refs.id(), self.sm.id())
    &&& self.count@.namespace() == 0
    &&& self.bits@.constant() == Self::bits_key(h, self.sm.id())
    &&& self.bits@.namespace() == 1
    &&& self.live_idx.constant() == (h.value().live_idx.id(), self.sm.id())
    &&& self.live_idx.thread() == h.value().ctx.thread()
    &&& self.live_idx.namespace() == 4
  }

  pub open spec fn bits_key(h: HeaderPerm, sm_id: InstanceId) -> BitsKey {
    BitsKey {
      bits: h.value().bits.id(),
      sm_id,
      addr: h.ptr()@.addr as nat,
      id: h.value().id@,
      ids: h.value().ctx.ids(),
    }
  }

  pub proof fn new(
    h: HeaderPerm,
    tracked sm: TaskSm::Instance,
    tracked count: Count,
    tracked bits: Bits,
    tracked live_idx: LiveIdx,
  ) -> (tracked r: Self)
    requires
      sm.id() == h.value().sm_id@,
      CountInv::inv((h.value().n_refs.id(), sm.id()), count),
      BitsInv::inv(Self::bits_key(h, sm.id()), bits),
      LiveIdxInv::inv((h.value().live_idx.id(), sm.id()), live_idx),
    ensures
      r.wf(h),
      r.sm == sm,
  {
    let id = sm.id();
    TaskShared {
      sm,
      count: Shared::new(AtomicInvariant::new((h.value().n_refs.id(), id), count, 0)),
      bits: Shared::new(AtomicInvariant::new(Self::bits_key(h, id), bits, 1)),
      live_idx: OwnerThreadOnly::new(h.value().ctx.thread(), (h.value().live_idx.id(), id), live_idx, 4),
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
      bits: self.bits.clone(),
      live_idx: self.live_idx.dup(),
    }
  }
}

}
