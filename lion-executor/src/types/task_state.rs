//! What the proofs know about one task: who refers to it, whether its worker's list has it, and what
//! its flags may become.
//!
//! - The count equals the references held: one per `ref` token, plus one for the live task list, which has
//!   `owner`. Holding either keeps the allocation, so its address is not reused.
//! - The word is atomic, and any thread may read it at any time. It changes only under the lock of the
//!   worker's queue. It names the owner: the worker whose list has the task. `WordInv` holds the proof. If the owner has the
//!   mark `moving`, it stole the task and carries it to its list.
//! - The flags are plain. The permission to use them lies in the task's `Listed`, under that lock. They change only
//!   as `TaskSm` allows. So no step turns a task that was woken during its poll into an idle one.
//! - Whoever has the flags may read the header (`flags_guard_header`), also while the worker polls the task and so has
//!   `owner`: a task that leaves the list gives its index to the last one, which may be that task.

use verus_state_machines_macros::tokenized_state_machine;
use vstd::atomic::{PermissionU64, PermissionUsize};
use vstd::invariant::{AtomicInvariant, InvariantPredicate};
use vstd::multiset::Multiset;
use vstd::prelude::*;
use vstd::raw_ptr::PointsTo;
use vstd::resource::set::{GhostSetAuth, GhostSingleton};
use vstd::tokens::{InstanceId, KeyValueToken, ValueToken};
use super::task_raw::{FuturePerm, TaskHeader};
use super::task::TaskRef;
use lion_executor_spec::events::{How, Joined};
use super::waker::Told;
use super::WorkerId;
#[cfg(verus_keep_ghost)]
pub(super) use vstd::shared::Shared;
/// vstd leaves the ghost type out of plain builds, where only its name is needed.
#[cfg(not(verus_keep_ghost))]
pub struct Shared<T>(std::marker::PhantomData<T>);

verus! {

/// The task's flags.
#[derive(Clone, Copy)]
pub enum Flags {
  /// Waiting for a wake.
  Idle,
  /// Woken or new: the task is in the queue.
  Queued,
  /// The worker polls it.
  Running,
  /// Woken during this poll, perhaps by itself, which is how it yields: queue it again afterwards.
  RunningWoken,
}

impl Flags {
  pub open spec fn runs(self) -> bool {
    self is Running || self is RunningWoken
  }

  pub open spec fn woken(self) -> Flags {
    match self {
      Flags::Idle => Flags::Queued,
      Flags::Running => Flags::RunningWoken,
      _ => self,
    }
  }
}

/// Which worker's live task list has a task.
pub ghost struct Place {
  pub owner: WorkerId,
  /// The owner stole the task, and has not put it into its list yet.
  pub moving: bool,
  pub n_steals: nat,
}

/// What the word says. In memory a `Place` is: 16 bits for the owner, one for the mark, two that are 0, and the number of
/// steals.
pub ghost enum Word {
  /// Spawned, and not yet in the live task list. Nobody wakes it. It says already where it will be.
  New(Place),
  At(Place),
  Done,
  /// Stands in for the future of the `block_on` on this worker's thread.
  BlockOn(WorkerId),
}

const MOVING: u64 = 0x1_0000;
/// The task finished, or its executor went away before it did. Wakes do nothing.
pub const DONE: u64 = 0x2_0000;
/// The task stands in for `block_on`'s future, which no queue holds. 16 bits name the worker, as above.
const BLOCK_ON: u64 = 0x4_0000;
pub const MAX_STEALS: u64 = 0x1fff_ffff_ffff;

pub open spec fn place_in(word: u64) -> Place {
  Place { owner: (word & 0xffff) as WorkerId, moving: word & 0x1_0000 != 0, n_steals: (word >> 19) as nat }
}

impl Word {
  pub open spec fn is(self, word: u64) -> bool {
    match self {
      Word::New(p) | Word::At(p) => word & 0x6_0000 == 0 && place_in(word) == p,
      Word::Done => word == DONE,
      Word::BlockOn(w) => word & 0x6_0000 == 0x4_0000 && place_in(word).owner == w,
    }
  }
}

/// The word of a new task.
pub fn new_word(owner: u16) -> (r: u64)
  ensures Word::New(Place { owner: owner as WorkerId, moving: false, n_steals: 0 }).is(r),
{
  let r = owner as u64;
  assert(r & 0xffff == r && r & 0x6_0000 == 0 && r & 0x1_0000 == 0 && r >> 19 == 0) by (bit_vector) requires r <= 0xffff;
  r
}

/// The word of a stand-in for `block_on`'s future.
pub fn block_on_word(worker: u16) -> (r: u64)
  ensures Word::BlockOn(worker as WorkerId).is(r),
{
  let w = worker as u64;
  assert((w | 0x4_0000) & 0xffff == w && (w | 0x4_0000) & 0x6_0000 == 0x4_0000) by (bit_vector) requires w <= 0xffff;
  w | BLOCK_ON
}

/// The word of a task that `thief` has just taken from its owner, whose word it was. `None`: it was stolen too often.
pub fn stolen_word(word: u64, thief: u16) -> (r: Option<u64>)
  requires
    word & 0x6_0000 == 0,
  ensures
    r is Some <==> place_in(word).n_steals < MAX_STEALS,
    r matches Some(w) ==> Word::At(Place { owner: thief as WorkerId, moving: true, n_steals: place_in(word).n_steals + 1 }).is(w),
{
  let n = word >> 19;
  if n >= MAX_STEALS { return None; }
  let t = thief as u64;
  let w = ((n + 1) << 19) | MOVING | t;
  assert(w & 0xffff == t && w & 0x6_0000 == 0 && w & 0x1_0000 != 0 && w >> 19 == n + 1) by (bit_vector)
    requires n < 0x1fff_ffff_ffff, t <= 0xffff, w == (add(n, 1) << 19) | 0x1_0000 | t;
  Some(w)
}

/// The same place, without the mark.
pub fn arrived_word(word: u64) -> (r: u64)
  requires word & 0x6_0000 == 0,
  ensures Word::At(Place { moving: false, ..place_in(word) }).is(r),
{
  let r = word & !MOVING;
  assert(r & 0xffff == word & 0xffff && r & 0x6_0000 == 0 && r & 0x1_0000 == 0 && r >> 19 == word >> 19) by (bit_vector)
    requires r == word & !0x1_0000u64, word & 0x6_0000 == 0;
  r
}

/// Whether the word names a place.
#[inline(always)]
pub fn has_place(word: u64) -> (r: bool)
  ensures
    r == (word & 0x6_0000 == 0),
    word == DONE || word & 0x6_0000 == 0x4_0000 ==> !r,
    r ==> place_in(word).n_steals <= MAX_STEALS,
{
  assert(0x2_0000u64 & 0x6_0000 != 0 && word >> 19 <= 0x1fff_ffff_ffff) by (bit_vector);
  word & 0x6_0000 == 0
}

#[inline(always)]
pub fn owner_in(word: u64) -> (r: u16)
  ensures r as WorkerId == place_in(word).owner,
{
  assert(word & 0xffff <= 0xffff) by (bit_vector);
  (word & 0xffff) as u16
}

#[inline(always)]
pub fn is_moving(word: u64) -> (r: bool)
  ensures r == place_in(word).moving,
{
  word & MOVING != 0
}

pub type HeaderPerm = PointsTo<TaskHeader>;

/// The tasks of a live task list.
pub type TaskSet = GhostSetAuth<HeaderPerm>;

tokenized_state_machine! {
TaskSm {
  fields {
    #[sharding(variable)] pub n_refs: nat,
    #[sharding(storage_option)] pub header: Option<HeaderPerm>,
    /// Stored unless the live task list, or the worker for a poll, holds it.
    #[sharding(storage_option)] pub future: Option<FuturePerm>,
    #[sharding(multiset)] pub refs: Multiset<HeaderPerm>,
    /// The live task list's reference.
    #[sharding(option)] pub owner: Option<HeaderPerm>,
    #[sharding(variable)] pub word: Word,
    /// Goes with a new task, and names its worker. Whoever has it may make the task live.
    #[sharding(option)] pub newcomer: Option<WorkerId>,
    /// The task is no longer new, and whether it stands in for `block_on`'s future.
    #[sharding(persistent_option)] pub accepted: Option<bool>,
    /// The header of a task that is or was live.
    #[sharding(persistent_option)] pub named: Option<HeaderPerm>,
    /// No live task list has the task: it is new, turned away or done.
    #[sharding(option)] pub unlisted: Option<()>,
    /// Lies beside the flags, under the lock, and is as they are. Whoever has it may end the task.
    #[sharding(option)] pub flags: Option<Flags>,
    /// Goes with the flags: what the word says, as long as it says a place.
    #[sharding(option)] pub place: Option<Place>,
    /// Who owned the task after so many steals.
    #[sharding(persistent_map)] pub owners: Map<nat, WorkerId>,
    /// How many polls were started.
    #[sharding(variable)] pub turn: nat,
  }

  #[invariant]
  pub fn refs_agree(&self) -> bool {
    forall |h: HeaderPerm| #[trigger] self.refs.count(h) > 0 ==> self.header == Some(h)
  }

  #[invariant]
  pub fn owner_agrees(&self) -> bool {
    &&& self.owner matches Some(h) ==> self.header == Some(h)
    &&& self.named is Some && self.header is Some ==> self.named == self.header
    &&& self.newcomer is Some ==> self.named is None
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
  pub fn word_agrees(&self) -> bool {
    &&& self.newcomer == match self.word { Word::New(p) => Some(p.owner), _ => None }
    &&& self.accepted matches Some(b) ==> !(self.word is New) && (b <==> self.word is BlockOn)
    &&& self.flags is Some <==> self.word is At
    &&& self.place == match self.word { Word::At(p) => Some(p), _ => None }
    &&& self.flags is Some <==> self.unlisted is None
    // The list's reference keeps the memory.
    &&& self.flags is Some ==> self.owner is Some
  }

  #[invariant]
  pub fn steals_are_counted(&self) -> bool {
    match self.word {
      Word::New(_) => self.owners == Map::<nat, WorkerId>::empty(),
      Word::At(p) => {
        &&& p.moving ==> self.flags == Some(Flags::Queued)
        &&& forall |n: nat| #[trigger] self.owners.dom().contains(n) ==>
              n <= p.n_steals && (n == p.n_steals ==> self.owners[n] == p.owner)
      },
      _ => true,
    }
  }

  init! {
    initialize(owner: WorkerId) {
      init n_refs = 0;
      init header = None;
      init future = None;
      init refs = Multiset::empty();
      init owner = None;
      init word = Word::New(Place { owner, moving: false, n_steals: 0 });
      init newcomer = Some(owner);
      init accepted = None;
      init named = None;
      init unlisted = Some(());
      init flags = None;
      init place = None;
      init owners = Map::empty();
      init turn = 0;
    }
  }

  transition! {
    allocate(h: HeaderPerm) {
      require(pre.n_refs == 0);
      have newcomer >= Some(let _);
      update n_refs = 1;
      deposit header += Some(h);
      add owner += Some(h);
    }
  }

  /// A new task becomes live, and is woken.
  transition! {
    accept(h: HeaderPerm) {
      remove newcomer -= Some(let _);
      remove unlisted -= Some(());
      have owner >= Some(h);
      add named (union)= Some(h);
      add accepted (union)= Some(false);
      require let Word::New(p) = pre.word;
      update word = Word::At(p);
      add place += Some(p);
      add flags += Some(Flags::Queued);
    }
  }

  /// A new task never becomes live.
  transition! {
    turn_away(w: Word) {
      remove newcomer -= Some(let owner);
      require(w is Done || w == Word::BlockOn(owner));
      add accepted (union)= Some(w is BlockOn);
      update word = w;
    }
  }

  transition! {
    clone_ref(h: HeaderPerm) {
      have refs >= {h};
      add refs += {h};
      update n_refs = pre.n_refs + 1;
    }
  }

  /// Another reference beside that of the live task list.
  transition! {
    clone_owner(h: HeaderPerm) {
      have owner >= Some(h);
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
    retire(h: HeaderPerm, f: FuturePerm) {
      remove owner -= Some(h);
      have unlisted >= Some(());
      require(f.fits(h));
      deposit future += Some(f);
      add refs += {h};
    }
  }

  transition! {
    wake() {
      remove flags -= Some(let f);
      add flags += Some(f.woken());
    }
  }

  transition! {
    start_poll() {
      remove flags -= Some(Flags::Queued);
      have place >= Some(let p);
      require(!p.moving);
      add flags += Some(Flags::Running);
      update turn = pre.turn + 1;
    }
  }

  /// Not if it was woken since the poll started.
  transition! {
    wait_for_wake() {
      remove flags -= Some(Flags::Running);
      add flags += Some(Flags::Idle);
    }
  }

  transition! {
    queue_again() {
      remove flags -= Some(Flags::RunningWoken);
      add flags += Some(Flags::Queued);
    }
  }

  /// The task leaves the live task list.
  transition! {
    end() {
      remove flags -= Some(let _);
      remove place -= Some(let _);
      add unlisted += Some(());
      update word = Word::Done;
    }
  }

  /// Another worker steals it: it takes the task out of its owner's list. Only a task that waits in the queue.
  transition! {
    leave(thief: WorkerId) {
      have flags >= Some(Flags::Queued);
      remove place -= Some(let p);
      let now = Place { owner: thief, moving: true, n_steals: p.n_steals + 1 };
      update word = Word::At(now);
      add place += Some(now);
    }
  }

  /// The thief puts it into its own list.
  transition! {
    arrive() {
      remove place -= Some(let p);
      let now = Place { moving: false, ..p };
      update word = Word::At(now);
      add place += Some(now);
    }
  }

  transition! {
    see_owner() {
      require let Word::At(p) = pre.word;
      add owners (union)= [p.n_steals => p.owner];
    }
  }

  /// So another owner means more steals.
  property! {
    steals_grow(n: nat, owner: WorkerId) {
      have owners >= [n => owner];
      require let Word::At(p) = pre.word;
      assert(n <= p.n_steals && (n == p.n_steals ==> owner == p.owner));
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
    owner_guards_header(h: HeaderPerm) {
      have owner >= Some(h);
      guard header >= Some(h);
    }
  }

  /// Also while another thread has the list's reference, for a poll.
  property! {
    flags_guard_header(h: HeaderPerm, f: Flags) {
      have flags >= Some(f);
      have named >= Some(h);
      guard header >= Some(h);
    }
  }

  property! {
    word_says_place(p: Place) {
      have place >= Some(p);
      assert(pre.word == Word::At(p));
    }
  }

  property! {
    newcomer_is_new(owner: WorkerId) {
      have newcomer >= Some(owner);
      assert(pre.word matches Word::New(p) && p.owner == owner);
    }
  }

  property! {
    accepted_is_not_new(b: bool) {
      have accepted >= Some(b);
      assert(!(pre.word is New) && (b <==> pre.word is BlockOn));
    }
  }

  #[inductive(initialize)] fn initialize_inductive(post: Self, owner: WorkerId) { }
  #[inductive(allocate)] fn allocate_inductive(pre: Self, post: Self, h: HeaderPerm) { }
  #[inductive(accept)] fn accept_inductive(pre: Self, post: Self, h: HeaderPerm) { }
  #[inductive(turn_away)] fn turn_away_inductive(pre: Self, post: Self, w: Word) { }
  #[inductive(clone_ref)] fn clone_ref_inductive(pre: Self, post: Self, h: HeaderPerm) {
    assert(pre.refs.count(h) > 0);
  }
  #[inductive(clone_owner)] fn clone_owner_inductive(pre: Self, post: Self, h: HeaderPerm) { }
  #[inductive(drop_ref)] fn drop_ref_inductive(pre: Self, post: Self, h: HeaderPerm) {
    assert(pre.refs.count(h) > 0);
  }
  #[inductive(drop_last_ref)] fn drop_last_ref_inductive(pre: Self, post: Self, h: HeaderPerm) {
    assert(pre.refs.count(h) > 0);
  }
  #[inductive(retire)] fn retire_inductive(pre: Self, post: Self, h: HeaderPerm, f: FuturePerm) { }
  #[inductive(wake)] fn wake_inductive(pre: Self, post: Self) { }
  #[inductive(start_poll)] fn start_poll_inductive(pre: Self, post: Self) { }
  #[inductive(wait_for_wake)] fn wait_for_wake_inductive(pre: Self, post: Self) { }
  #[inductive(queue_again)] fn queue_again_inductive(pre: Self, post: Self) { }
  #[inductive(end)] fn end_inductive(pre: Self, post: Self) { }
  #[inductive(leave)] fn leave_inductive(pre: Self, post: Self, thief: WorkerId) { }
  #[inductive(arrive)] fn arrive_inductive(pre: Self, post: Self) { }
  #[inductive(see_owner)] fn see_owner_inductive(pre: Self, post: Self) { }
}
}

/// Ties the header's atomic count to the ghost count. Opened for one atomic step, by any thread.
pub tracked struct Count {
  pub tracked perm: PermissionUsize,
  pub tracked n_refs: TaskSm::n_refs,
}

pub struct CountInv;

impl InvariantPredicate<HeaderPerm, Count> for CountInv {
  open spec fn inv(h: HeaderPerm, v: Count) -> bool {
    &&& v.perm.id() == h.value().n_refs.id()
    &&& v.n_refs.instance_id() == h.value().ticket_issuer@
    &&& v.perm.value() == v.n_refs.value()
  }
}

/// The task's word and what goes with it. Opened for one atomic step, by any thread.
pub tracked struct WordHeld {
  pub tracked perm: PermissionU64,
  pub tracked word: TaskSm::word,
  /// The task's place among the `names` of its owner's queue, unless it is on its way.
  pub tracked member: Option<GhostSingleton<HeaderPerm>>,
}

pub struct WordInv;

impl InvariantPredicate<HeaderPerm, WordHeld> for WordInv {
  open spec fn inv(h: HeaderPerm, v: WordHeld) -> bool {
    &&& v.perm.id() == h.value().word.id()
    &&& v.word.instance_id() == h.value().ticket_issuer@
    &&& v.word.value().is(v.perm.value())
    &&& v.word.value() matches Word::New(p) ==> h.value().ctx.ids().of(p.owner) is Some && !p.moving
    &&& v.word.value() matches Word::BlockOn(w) ==> h.value().ctx.ids().of(w) is Some
    &&& v.word.value() matches Word::At(p) ==> {
      &&& h.value().ctx.ids().of(p.owner) matches Some(k)
        && (!p.moving ==> (v.member matches Some(m) && m@ == h && m.id() == k.queue.names))
    }
  }
}

/// Shows that a wake of a task took effect: the task was seen queued, or due to be queued
/// after the poll that is running, or done, or this wake put it into the queue and
/// told the worker. `block_on`'s stand-in is
/// polled when its flag is set, which no proof covers. Only the functions below make one.
pub tracked struct WakeNoted {
  ghost ticket_issuer: InstanceId,
}

/// One call of a waker. It is used up by the look that finds the task woken already or done, or by the step that
/// queues the task. So whoever queued it cannot say afterwards that it was woken already: only telling the
/// worker gives them a `WakeNoted`. Trusted: the waker's plain Rust makes one per call,
/// and nobody else does.
pub tracked struct OneWake {
  ghost private: (),
}

impl WakeNoted {
  /// The task joined, and the worker was told.
  pub proof fn told(tracked told: &Told, task: &TaskRef) -> (tracked r: Self)
    requires
      told.joined() == (Joined { id: task.id(), how: How::Woken }),
      exists |w: WorkerId| #[trigger] task.ctx_ids().of(w) matches Some(k) && told.queue() == k.queue.sm,
    ensures
      r.ticket_issuer() == task.ticket_issuer(),
  {
    WakeNoted { ticket_issuer: task.ticket_issuer() }
  }

  /// The task is on its way into its owner's queue. Its flags say `Queued`.
  pub proof fn moving(tracked word: &TaskSm::word, tracked one: OneWake) -> (tracked r: Self)
    requires word.value() matches Word::At(p) && p.moving,
    ensures r.ticket_issuer() == word.instance_id(),
  {
    WakeNoted { ticket_issuer: word.instance_id() }
  }

  /// The word says that no queue is to have the task.
  pub proof fn not_live(tracked word: &TaskSm::word, tracked one: OneWake) -> (tracked r: Self)
    requires word.value() is Done || word.value() is BlockOn,
    ensures r.ticket_issuer() == word.instance_id(),
  {
    WakeNoted { ticket_issuer: word.instance_id() }
  }

  pub closed spec fn ticket_issuer(self) -> InstanceId {
    self.ticket_issuer
  }
}

/// A wake, under the lock of the queue. If the task was idle, the caller must put it into the queue.
pub proof fn wake(tracked sm: &TaskSm::Instance, tracked flags: TaskSm::flags, tracked one: OneWake)
  -> (tracked r: (TaskSm::flags, Option<WakeNoted>))
  requires
    flags.instance_id() == sm.id(),
  ensures
    r.0.instance_id() == sm.id(),
    r.0.value() == flags.value().woken(),
    r.1 is None <==> flags.value() is Idle,
    r.1 matches Some(noted) ==> noted.ticket_issuer() == sm.id(),
{
  let is_idle = flags.value() is Idle;
  let tracked flags = sm.wake(flags);
  (flags, if is_idle { None } else { Some(WakeNoted { ticket_issuer: sm.id() }) })
}

/// What every reference to a task shares.
pub tracked struct TaskShared {
  pub tracked sm: TaskSm::Instance,
  pub tracked count: Shared<AtomicInvariant<HeaderPerm, Count, CountInv>>,
  pub tracked word: Shared<AtomicInvariant<HeaderPerm, WordHeld, WordInv>>,
}

impl TaskShared {
  pub open spec fn wf(self, h: HeaderPerm) -> bool {
    &&& h.is_init()
    &&& self.sm.id() == h.value().ticket_issuer@
    &&& self.count@.constant() == h
    &&& self.count@.namespace() == 0
    &&& self.word@.constant() == h
    &&& self.word@.namespace() == 1
  }

  pub proof fn new(h: HeaderPerm, tracked sm: TaskSm::Instance, tracked count: Count, tracked word: WordHeld)
    -> (tracked r: Self)
    requires
      h.is_init(),
      sm.id() == h.value().ticket_issuer@,
      CountInv::inv(h, count),
      WordInv::inv(h, word),
    ensures
      r.wf(h),
      r.sm == sm,
  {
    TaskShared {
      sm,
      count: Shared::new(AtomicInvariant::new(h, count, 0)),
      word: Shared::new(AtomicInvariant::new(h, word, 1)),
    }
  }

  pub proof fn dup(tracked &self) -> (tracked r: Self)
    ensures
      forall |h: HeaderPerm| self.wf(h) ==> #[trigger] r.wf(h),
      r.sm == self.sm,
  {
    TaskShared { sm: self.sm.clone(), count: self.count.clone(), word: self.word.clone() }
  }
}

}
