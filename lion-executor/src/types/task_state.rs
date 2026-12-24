//! What the proofs know about one task: who refers to it, and who may poll it next.
//!
//! - The count equals the references held: one per `ref` token, plus one while the live task list
//!   holds `owner`. Holding either keeps the allocation, so its address is not reused.
//! - A task has exactly one `ticket` while it is woken or being polled, and none otherwise.
//!   The ticket is a linear value: a single queue or the worker polling the task holds it.
//!   Nothing here depends on which thread that is, so that a ticket may later be stolen.
//! - No ticket of a live task gets lost. Verus lets code drop any proof value, so each queue
//!   also owns a `TaskSet`: the tasks whose tickets it must be able to show. While a live task
//!   has a ticket, one of its executor's queues lists the task there (`WordInv`), and the
//!   membership is locked inside the task's own invariant. It comes out only when the ticket
//!   is used up or moves on. A dropped ticket leaves a set that names a task its queue does
//!   not have, which `Executor::inv` and `WokenInv` rule out. While the
//!   thread that won a wake waits for the lock of the queue, its ticket is in no such set: see
//!   `WakeNoted`.
//! - With the ticket goes a `member`, which shows that the task is live. So every task in a
//!   queue is live, and the log may name it.

use verus_state_machines_macros::tokenized_state_machine;
use vstd::cell::{pcell, CellId};
use vstd::invariant::{AtomicInvariant, InvariantPredicate, LocalInvariant};
use vstd::atomic::PermissionU64;
use vstd::multiset::Multiset;
use vstd::prelude::*;
use vstd::raw_ptr::PointsTo;
use vstd::resource::Loc;
use vstd::resource::set::{GhostSetAuth, GhostSingleton};
use vstd::thread::{IsThread, ThreadId};
use vstd::tokens::{ElementToken, InstanceId, KeyValueToken};
use super::task_raw::{FuturePerm, TaskHeader};
pub(super) use super::task_word::*;
use super::queue_state::QueueSm;
use super::queues::Gone;
use super::task::TaskRef;
use lion_executor_spec::events::{How, Joined};
use super::waker::{CtxIds, Told};
use super::TID;
#[cfg(verus_keep_ghost)]
pub(super) use vstd::shared::Shared;
/// vstd leaves the ghost type out of plain builds, where only its name is needed.
#[cfg(not(verus_keep_ghost))]
pub struct Shared<T>(std::marker::PhantomData<T>);

verus! {

/// What the flags say.
pub ghost enum TaskState {
  /// Spawned, and not yet among the live tasks. It waits in the queue.
  New,
  /// Waiting for a wake.
  Idle,
  /// Woken: the ticket is in the queue, or with the thread that won the wake and is about to put
  /// it there, or with the worker, which is about to poll the task or to queue it again.
  Queued,
  /// The worker polling the task holds the ticket, in this state and the next.
  Running,
  /// Woken during this poll, perhaps by itself, which is how it yields: queue it again afterwards.
  RunningWoken,
  /// Wakes do nothing in this state. The task finished, or the executor went away before.
  Done,
  /// Stands in for `block_on`'s future, which no queue holds.
  BlockOn,
}

impl TaskState {
  pub open spec fn has_ticket(self) -> bool {
    self is Queued || self is Running || self is RunningWoken
  }

  /// `flags` stand for this state. Late wakes may set `QUEUED` in the last two, and `DONE` is set on top of what was there.
  pub open spec fn is(self, flags: u64) -> bool {
    match self {
      TaskState::New => flags == 16,
      TaskState::Idle => flags == 0,
      TaskState::Queued => flags == 1,
      TaskState::Running => flags == 2,
      TaskState::RunningWoken => flags == 3,
      TaskState::Done => flags & DONE != 0,
      TaskState::BlockOn => flags == 32 || flags == 33,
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

  proof fn lemma_woken(self, flags: u64)
    requires self.is(flags) && !(self is New),
    ensures self.woken().is(flags | QUEUED),
  {
    assert(0u64 | 1 == 1 && 1u64 | 1 == 1 && 2u64 | 1 == 3 && 3u64 | 1 == 3 && 32u64 | 1 == 33 && 33u64 | 1 == 33) by (bit_vector);
    assert(flags & 8 != 0 ==> (flags | 1) & 8 != 0) by (bit_vector);
  }

  /// A task that is new, or idle, is something else.
  pub proof fn lemma_done()
    ensures
      forall |flags: u64| TaskState::Done.is(#[trigger] (flags | DONE)),
      !TaskState::Done.is(0) && !TaskState::Done.is(NEW),
  {
    assert(forall |flags: u64| #[trigger] (flags | 8) & 8 != 0) by (bit_vector);
    assert(0u64 & 8 == 0 && 16u64 & 8 == 0) by (bit_vector);
  }
}

/// What is left of the flags after a poll.
pub proof fn lemma_after_poll()
  ensures
    QUEUED & !RUNNING == QUEUED && RUNNING & !RUNNING == 0 && 3u64 & !RUNNING == QUEUED,
{
  assert(1u64 & !2u64 == 1 && 2u64 & !2u64 == 0 && 3u64 & !2u64 == 1) by (bit_vector);
}

pub type HeaderPerm = PointsTo<TaskHeader>;

/// A set of tasks, by address. Its owner alone can change it, and removing a task takes the
/// task's `GhostSingleton`.
pub type TaskSet = GhostSetAuth<nat>;

/// Where a ticket is.
pub ghost enum Place {
  /// In the queue, or with a turn, whose `TaskSet` lists it.
  Listed(Loc),
  /// With the thread that won the wake and is about to put it into the queue.
  Sent,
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
    /// The live task list's reference, and the task's index there.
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
    /// Its owner knows that no poll is running, unless one is.
    #[sharding(variable)] pub in_poll: bool,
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

  #[invariant]
  pub fn running_in_poll(&self) -> bool {
    self.state is Running || self.state is RunningWoken ==> self.in_poll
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
      init in_poll = false;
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

  /// The live task list gives up the task; its reference becomes an ordinary one.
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
      require(!pre.in_poll);
      update state = TaskState::Running;
      update turn = pre.turn + 1;
      update in_poll = true;
    }
  }

  /// The ticket stays where it is in this step and the next, and the task will be polled again.
  transition! {
    wake_in_poll() {
      require(pre.state is Running);
      update state = TaskState::RunningWoken;
    }
  }

  transition! {
    end_poll_woken() {
      require(pre.state.has_ticket());
      update state = TaskState::Queued;
      update in_poll = false;
    }
  }

  transition! {
    move_ticket(from: Holder, to: Holder) {
      remove ticket -= Some(from);
      add ticket += Some(to);
      update holder = Some(to);
    }
  }

  /// After a poll in which nobody woke the task.
  transition! {
    end_poll() {
      remove ticket -= Some(None);
      require(pre.state is Running);
      update state = TaskState::Idle;
      update holder = None;
      update in_poll = false;
    }
  }

  /// After the last poll.
  transition! {
    finish() {
      remove ticket -= Some(None);
      update state = TaskState::Done;
      update holder = None;
      update in_poll = false;
    }
  }

  /// The task leaves the queue of an executor that goes away.
  transition! {
    cancel() {
      remove ticket -= Some(None);
      update state = TaskState::Done;
      update holder = None;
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
    ticket_means_queued_out_of_a_poll(holder: Holder) {
      have ticket >= Some(holder);
      require(!pre.in_poll);
      assert(pre.state is Queued);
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
  #[inductive(wake_in_poll)] fn wake_in_poll_inductive(pre: Self, post: Self) { }
  #[inductive(end_poll_woken)] fn end_poll_woken_inductive(pre: Self, post: Self) { }
  #[inductive(move_ticket)] fn move_ticket_inductive(pre: Self, post: Self, from: Holder, to: Holder) { }
  #[inductive(end_poll)] fn end_poll_inductive(pre: Self, post: Self) { }
  #[inductive(finish)] fn finish_inductive(pre: Self, post: Self) { }
  #[inductive(cancel)] fn cancel_inductive(pre: Self, post: Self) { }
}
}

/// The task's word and what goes with it. Opened for one atomic step, by any thread.
pub tracked struct Word {
  pub tracked perm: PermissionU64,
  pub tracked n_refs: TaskSm::n_refs,
  pub tracked state: TaskSm::state,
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
/// after the poll that is running, or finished, or whoever won the wake put it into the queue and
/// told the worker. If the executor is gone, nothing is left to do. `block_on`'s stand-in is
/// polled when its flag is set, which no proof covers. Only the functions below, `Word::noted`
/// and `Word::wake` make one.
pub tracked struct WakeNoted {
  ghost ticket_issuer: InstanceId,
}

/// One call of a waker. It is used up by the look at the flags that finds the task woken already, or by the step that
/// wins the wake. So whoever won cannot say afterwards that the task was woken already: only adding the
/// task to the queue gives them a `WakeNoted`. Trusted: the waker's plain Rust makes one per call,
/// and nobody else does.
pub tracked struct OneWake {
  ghost private: (),
}

impl WakeNoted {
  /// The task joined, and the worker was told.
  pub proof fn told(tracked told: &Told, task: &TaskRef) -> (tracked r: Self)
    requires
      told.joined() == (Joined { id: task.id(), how: How::Woken }),
      told.queue() == task.ctx_ids().queue.sm,
    ensures
      r.ticket_issuer() == task.ticket_issuer(),
  {
    WakeNoted { ticket_issuer: task.ticket_issuer() }
  }

  pub proof fn gone(tracked gone: &Gone, task: &TaskRef) -> (tracked r: Self)
    requires gone.queue() == task.ctx_ids().queue.sm,
    ensures r.ticket_issuer() == task.ticket_issuer(),
  {
    WakeNoted { ticket_issuer: task.ticket_issuer() }
  }

  /// The task joined, on the worker's own thread.
  pub proof fn joined_here(tracked joined: &QueueSm::joined, tracked here: &IsThread, task: &TaskRef) -> (tracked r: Self)
    requires
      joined.value() == (Joined { id: task.id(), how: How::Woken }),
      joined.instance_id() == task.ctx_ids().queue.sm,
      here@ == task.ctx_ids().thread,
    ensures
      r.ticket_issuer() == task.ticket_issuer(),
  {
    WakeNoted { ticket_issuer: task.ticket_issuer() }
  }

  pub closed spec fn ticket_issuer(self) -> InstanceId {
    self.ticket_issuer
  }
}

pub struct WordInv;

pub ghost struct WordKey {
  pub word: int,
  pub ticket_issuer: InstanceId,
  pub addr: nat,
  pub id: TID,
  pub ids: CtxIds,
}

impl InvariantPredicate<WordKey, Word> for WordInv {
  open spec fn inv(k: WordKey, v: Word) -> bool {
    &&& v.agrees(k)
    &&& v.state.value() is Idle ==> v.live is Some && v.member is Some
    &&& v.state.value().has_ticket() ==>
          v.live is Some && match v.holder.value() {
            Some(Some(Place::Listed(set))) => set == k.ids.turn || set == k.ids.queue.set,
            Some(Some(_)) => true,
            _ => false,
          }
  }
}

impl Word {
  /// The parts of `WordInv` that hold at every step.
  pub open spec fn agrees(self, k: WordKey) -> bool {
    &&& self.state.value().is(flags_in(self.perm.value()))
    &&& self.agrees_but_state(k)
  }

  /// `agrees`, in the middle of a change to the word.
  pub open spec fn agrees_but_state(self, k: WordKey) -> bool {
    let v = self;
    &&& v.perm.id() == k.word
    &&& v.n_refs.instance_id() == k.ticket_issuer
    &&& v.n_refs.value() == n_refs_in(v.perm.value())
    &&& v.state.instance_id() == k.ticket_issuer
    &&& v.holder.instance_id() == k.ticket_issuer
    &&& match v.listed {
      Some(m) => m@ == k.addr && v.holder.value() == Some(Some(Place::Listed(m.id()))),
      None => !(v.holder.value() matches Some(Some(Place::Listed(_)))),
    }
    &&& v.live matches Some(m) ==> m@ == k.addr && m.id() == k.ids.live
    &&& v.member matches Some(m) ==> m@ == k.addr && m.id() == k.ids.members
  }

  /// All but the ticket's place is as in `old`.
  pub open spec fn keeps(self, old: Self) -> bool {
    &&& self.perm == old.perm
    &&& self.n_refs == old.n_refs
    &&& self.state == old.state
    &&& self.live == old.live
    &&& self.member == old.member
  }

  /// The task was woken already, or is done.
  pub proof fn noted(tracked &self, k: WordKey, tracked one: OneWake) -> (tracked r: WakeNoted)
    requires
      self.agrees(k),
      !(self.state.value() is Idle) && !(self.state.value() is Running),
    ensures
      r.ticket_issuer() == k.ticket_issuer,
  {
    WakeNoted { ticket_issuer: k.ticket_issuer }
  }

  /// The flag `QUEUED` was just set. If the task was idle, whoever did that has the ticket now,
  /// and must `send` it in this same step.
  pub proof fn wake(
    tracked &mut self,
    k: WordKey,
    tracked sm: &TaskSm::Instance,
    tracked accepted: &TaskSm::accepted,
    before: Word,
    tracked one: OneWake,
  )
    -> (tracked r: Result<(TaskSm::ticket, GhostSingleton<nat>), WakeNoted>)
    requires
      WordInv::inv(k, before),
      sm.id() == k.ticket_issuer && accepted.instance_id() == k.ticket_issuer,
      *old(self) == (Word { perm: old(self).perm, ..before }),
      old(self).perm.id() == before.perm.id(),
      old(self).perm.value() == before.perm.value() | QUEUED,
    ensures
      final(self).agrees(k),
      final(self).state.value() == before.state.value().woken(),
      r is Ok <==> flags_in(before.perm.value()) == 0,
      match r {
        Ok((ticket, member)) => {
          &&& final(self).state.value() is Queued && final(self).live is Some
          &&& ticket.instance_id() == k.ticket_issuer && ticket.value() is None
          &&& final(self).holder.value() == Some(ticket.value())
          &&& member.id() == k.ids.members && member@ == k.addr
        },
        Err(noted) => WordInv::inv(k, *final(self)) && noted.ticket_issuer() == k.ticket_issuer,
      },
  {
    sm.accepted_is_not_new(&self.state, accepted);
    lemma_flags();
    lemma_set_flags(before.perm.value(), QUEUED);
    before.state.value().lemma_woken(flags_in(before.perm.value()));
    TaskState::lemma_done();
    if before.state.value() is Idle {
      sm.no_holder_without_ticket(&self.state, &self.holder);
      let tracked ticket = sm.wake(&mut self.state, &mut self.holder);
      Ok((ticket, self.member.tracked_take()))
    } else {
      if before.state.value() is Running {
        sm.wake_in_poll(&mut self.state);
      }
      Err(WakeNoted { ticket_issuer: k.ticket_issuer })
    }
  }

  /// Whoever won the wake keeps the ticket until it has the lock of the queue. The queue's log says
  /// already that the task is on its way.
  pub proof fn send(
    tracked &mut self,
    k: WordKey,
    tracked sm: &TaskSm::Instance,
    tracked ticket: TaskSm::ticket,
    tracked waking: &QueueSm::on_the_way,
  )
    -> (tracked r: TaskSm::ticket)
    requires
      old(self).agrees(k),
      sm.id() == k.ticket_issuer,
      ticket.instance_id() == k.ticket_issuer,
      ticket.value() is None,
      waking.instance_id() == k.ids.queue.sm && waking.value() == k.id,
    ensures
      final(self).agrees(k),
      final(self).keeps(*old(self)),
      final(self).holder.value() == Some(r.value()),
      r.instance_id() == k.ticket_issuer,
      r.value() == Some(Place::Sent),
  {
    sm.ticket_agrees(None, &ticket, &self.holder);
    sm.move_ticket(None, Some(Place::Sent), ticket, &mut self.holder)
  }

  /// It has the lock.
  pub proof fn arrive(tracked &mut self, k: WordKey, tracked sm: &TaskSm::Instance, tracked ticket: TaskSm::ticket)
    -> (tracked r: TaskSm::ticket)
    requires
      old(self).agrees(k),
      sm.id() == k.ticket_issuer,
      ticket.instance_id() == k.ticket_issuer,
      ticket.value() == Some(Place::Sent),
    ensures
      final(self).agrees(k),
      final(self).keeps(*old(self)),
      final(self).holder.value() == Some(r.value()),
      r.instance_id() == k.ticket_issuer,
      r.value() is None,
  {
    sm.ticket_agrees(ticket.value(), &ticket, &self.holder);
    sm.move_ticket(ticket.value(), None, ticket, &mut self.holder)
  }

  /// Lists an unlisted ticket in `set`.
  pub proof fn enter(
    tracked &mut self,
    k: WordKey,
    tracked sm: &TaskSm::Instance,
    tracked ticket: TaskSm::ticket,
    tracked set: &mut TaskSet,
  ) -> (tracked r: TaskSm::ticket)
    requires
      old(self).agrees_but_state(k),
      sm.id() == k.ticket_issuer,
      ticket.instance_id() == k.ticket_issuer,
      ticket.value() is None,
      !old(set)@.contains(k.addr),
    ensures
      final(self).agrees_but_state(k),
      final(self).keeps(*old(self)),
      final(self).holder.value() == Some(r.value()),
      r.instance_id() == k.ticket_issuer,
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
    k: WordKey,
    tracked sm: &TaskSm::Instance,
    tracked ticket: TaskSm::ticket,
    tracked set: &mut TaskSet,
  ) -> (tracked r: TaskSm::ticket)
    requires
      old(self).agrees_but_state(k),
      sm.id() == k.ticket_issuer,
      ticket.instance_id() == k.ticket_issuer,
      ticket.value() == Some(Place::Listed(old(set).id())),
    ensures
      final(self).agrees_but_state(k),
      final(self).keeps(*old(self)),
      final(self).holder.value() == Some(r.value()),
      r.instance_id() == k.ticket_issuer,
      r.value() is None,
      final(set).id() == old(set).id(),
      final(set)@ == old(set)@.remove(k.addr),
  {
    sm.ticket_agrees(ticket.value(), &ticket, &self.holder);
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
  pub tracked word: Shared<AtomicInvariant<WordKey, Word, WordInv>>,
  pub tracked live_idx: OwnerThreadOnly<(CellId, InstanceId), LiveIdx, LiveIdxInv>,
}

impl TaskShared {
  pub open spec fn wf(self, h: HeaderPerm) -> bool {
    &&& self.sm.id() == h.value().ticket_issuer@
    &&& self.word@.constant() == Self::word_key(h, self.sm.id())
    &&& self.word@.namespace() == 1
    &&& self.live_idx.constant() == (h.value().live_idx.id(), self.sm.id())
    &&& self.live_idx.thread() == h.value().ctx.thread()
    &&& self.live_idx.namespace() == 4
  }

  pub open spec fn word_key(h: HeaderPerm, ticket_issuer: InstanceId) -> WordKey {
    WordKey {
      word: h.value().word.id(),
      ticket_issuer,
      addr: h.ptr()@.addr as nat,
      id: h.value().id@,
      ids: h.value().ctx.ids(),
    }
  }

  pub proof fn new(
    h: HeaderPerm,
    tracked sm: TaskSm::Instance,
    tracked word: Word,
    tracked live_idx: LiveIdx,
  ) -> (tracked r: Self)
    requires
      sm.id() == h.value().ticket_issuer@,
      WordInv::inv(Self::word_key(h, sm.id()), word),
      LiveIdxInv::inv((h.value().live_idx.id(), sm.id()), live_idx),
    ensures
      r.wf(h),
      r.sm == sm,
  {
    let id = sm.id();
    TaskShared {
      sm,
      word: Shared::new(AtomicInvariant::new(Self::word_key(h, id), word, 1)),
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
      word: self.word.clone(),
      live_idx: self.live_idx.dup(),
    }
  }
}

}
