//! What the proofs know about one task: who refers to it, and who may poll it next.
//!
//! - The count equals the references held: one per `ref` token, plus one while the live set
//!   holds `owner`. Holding either keeps the allocation.
//! - A task has exactly one `ticket` while it is woken or being polled, and none otherwise.
//!   The ticket is a linear value: a single queue or the worker polling the task holds it.
//!   Nothing here depends on which thread that is, so that a ticket may later be stolen.
//! - No ticket of a live task gets lost. Verus lets code drop any proof value, so each queue
//!   also owns a `TaskSet`: the tasks whose tickets it must be able to show. While a live task
//!   has a ticket, one of its executor's queues lists the task there (`WordInv`), and the
//!   membership is locked inside the task's own invariant. It comes out only when the ticket
//!   is used up or moves on. A dropped ticket leaves a set that names a task its queue does
//!   not have, which `LocalQueue::no_turn` and `WokenInv` rule out.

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
use vstd::tokens::InstanceId;
use super::task_raw::{FuturePerm, TaskHeader};
use super::waker::{CtxIds, WakeQueue};
#[cfg(verus_keep_ghost)]
use vstd::shared::Shared;
/// vstd leaves the ghost type out of plain builds, where only its name is needed.
#[cfg(not(verus_keep_ghost))]
pub struct Shared<T>(std::marker::PhantomData<T>);

verus! {

/// The bits of a task's state word. A wake sets `WOKEN`; whoever sets it on a word that was 0
/// must queue the task. `RUNNING` stays while a task that was woken or yielded during its poll
/// waits in a queue again, which saves a write; the next poll clears `WOKEN`.
pub const WOKEN: u8 = 1;
pub const RUNNING: u8 = 2;
pub const RUNNING_WOKEN: u8 = 3;
pub const FINISHED: u8 = 4;
pub const BLOCK_ON: u8 = 8;

/// What the state word means.
pub ghost enum TaskState {
  /// Waiting for a wake.
  Idle,
  /// A queue holds the ticket.
  Queued,
  /// The worker polling the task holds the ticket, or a queue if the task asked for another
  /// poll.
  Running,
  /// Woken since the poll started, and not only through the plain flag. A queue holds the
  /// ticket, or gets it after the poll.
  RunningWoken,
  /// Also for a task whose executor is gone. Wakes do nothing.
  Finished,
  /// Stands in for `block_on`'s future, which no queue holds.
  BlockOn,
}

impl TaskState {
  pub open spec fn has_ticket(self) -> bool {
    self is Queued || self is Running || self is RunningWoken
  }

  pub open spec fn of(word: u8) -> Self {
    if word == 0 {
      TaskState::Idle
    } else if word == WOKEN {
      TaskState::Queued
    } else if word == RUNNING {
      TaskState::Running
    } else if word == RUNNING_WOKEN {
      TaskState::RunningWoken
    } else if word == BLOCK_ON || word == 9 {
      TaskState::BlockOn
    } else {
      TaskState::Finished
    }
  }

  /// After a wake.
  pub open spec fn woken(self) -> Self {
    match self {
      TaskState::Idle => TaskState::Queued,
      TaskState::Running => TaskState::RunningWoken,
      s => s,
    }
  }

  pub proof fn lemma_woken(word: u8)
    ensures
      Self::of(word | WOKEN) == Self::of(word).woken(),
  {
    let w = word | 1;
    assert(w != 0 && w != 2 && w != 8 && (w == 1 <==> word == 0 || word == 1)
      && (w == 3 <==> word == 2 || word == 3) && (w == 9 <==> word == 8 || word == 9)) by (bit_vector)
      requires w == word | 1;
  }
}

pub type HeaderPerm = PointsTo<TaskHeader>;

/// Which task: the ID of its proof state, never reused. An address would not do: vstd does not
/// let us prove that two tasks differ in it when both are only shared.
pub type TaskKey = InstanceId;

/// A set of tasks. Its owner alone can change it, and removing a task takes the
/// task's `GhostSingleton`.
pub type TaskSet = GhostSetAuth<TaskKey>;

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
    /// The task yielded, or was woken on its own thread, since its last poll started.
    #[sharding(variable)] pub again: bool,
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
    &&& self.future matches Some(f) ==> f.fits(self.header->0) && f.dropped()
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
      init again = false;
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
      assert(f.fits(h) && f.dropped());
    }
  }

  /// The live set gives up the task; its reference becomes an ordinary one.
  transition! {
    retire(h: HeaderPerm, i: usize, f: FuturePerm) {
      remove owner -= Some((h, i));
      require(f.fits(h) && f.dropped());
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
      update again = false;
    }
  }

  /// A wake of a task that has a ticket already. It will be polled again.
  transition! {
    wake_again() {
      require(pre.state.has_ticket());
      update state = pre.state.woken();
    }
  }

  /// The task yields, or is woken on its own thread.
  transition! {
    ask_again() {
      update again = true;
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
      require(s is Finished || s is BlockOn);
      update state = s;
      update holder = None;
    }
  }

  /// The task waits for its next wake.
  transition! {
    go_idle() {
      remove ticket -= Some(None);
      // Not if it was woken or yielded since the poll started.
      require(pre.state is Running && !pre.again);
      update state = TaskState::Idle;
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
    one_header(h: HeaderPerm, owned: HeaderPerm, i: usize) {
      have refs >= {h};
      have owner >= Some((owned, i));
      assert(h == owned);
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
  #[inductive(wake_again)] fn wake_again_inductive(pre: Self, post: Self) { }
  #[inductive(ask_again)] fn ask_again_inductive(pre: Self, post: Self) { }
  #[inductive(go_idle)] fn go_idle_inductive(pre: Self, post: Self) { }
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

/// Ties the header's state word to the ghost state, and says who holds the ticket. Opened for
/// one atomic step.
pub tracked struct Word {
  pub tracked perm: PermissionU8,
  pub tracked state: TaskSm::state,
  pub tracked holder: TaskSm::holder,
  /// The task's place in the `TaskSet` that `holder` names.
  pub tracked listed: Option<GhostSingleton<TaskKey>>,
  /// The task's place in the `TaskSet` of its executor's `LiveTasks`.
  pub tracked live: Option<GhostSingleton<TaskKey>>,
}

/// The header's plain cells and their ghost values, for the owner thread only.
pub tracked struct Local {
  pub tracked live_idx: pcell::PointsTo<usize>,
  pub tracked ghost_live_idx: TaskSm::live_idx,
  pub tracked again: pcell::PointsTo<Option<WakeQueue>>,
  pub tracked ghost_again: TaskSm::again,
}

/// Shows that a wake of a task took effect: the task was seen queued, or due to be queued
/// after the poll that is running, or finished. `block_on`'s stand-in is polled when its
/// flag is set or its park interrupted, which no proof covers. Only `Word` makes one.
pub tracked struct WakeNoted {
  ghost sm_id: InstanceId,
}

impl WakeNoted {
  pub closed spec fn sm_id(self) -> InstanceId {
    self.sm_id
  }
}

pub struct WordInv;

pub ghost struct WordKey {
  pub word: int,
  pub sm_id: InstanceId,
  pub ids: CtxIds,
}

impl InvariantPredicate<WordKey, Word> for WordInv {
  open spec fn inv(k: WordKey, v: Word) -> bool {
    &&& v.lists(k)
    &&& v.perm.id() == k.word
    &&& TaskState::of(v.perm.value()) == v.state.value()
    &&& v.state.value() is Idle ==> v.live is Some
    &&& v.state.value() is Finished || v.state.value() is BlockOn ==> v.live is None
    &&& v.listed is Some ==> v.live is Some
    &&& v.live is Some && v.state.value().has_ticket() ==>
          (v.holder.value() matches Some(Some(set)) && k.ids.has_queue(set))
  }
}

pub struct LocalInv;

pub ghost struct LocalKey {
  pub live_idx: CellId,
  pub again: CellId,
  pub sm_id: InstanceId,
}

impl InvariantPredicate<LocalKey, Local> for LocalInv {
  open spec fn inv(k: LocalKey, v: Local) -> bool {
    &&& v.live_idx.id() == k.live_idx
    &&& v.again.id() == k.again
    &&& v.ghost_live_idx.instance_id() == k.sm_id
    &&& v.ghost_again.instance_id() == k.sm_id
    &&& *v.live_idx.value() == v.ghost_live_idx.value()
    &&& v.again.value() is Some == v.ghost_again.value()
    &&& v.again.value() matches Some(to) ==> !to.is_remote()
  }
}

impl Word {
  /// The parts of `WordInv` that hold at every step.
  pub open spec fn lists(self, k: WordKey) -> bool {
    let v = self;
    &&& v.state.instance_id() == k.sm_id
    &&& v.holder.instance_id() == k.sm_id
    &&& match v.listed {
      Some(m) => m@ == k.sm_id && v.holder.value() == Some(Some(m.id())),
      None => !(v.holder.value() matches Some(Some(_))),
    }
    &&& v.live matches Some(m) ==> m@ == k.sm_id && m.id() == k.ids.live
  }

  pub proof fn noted(tracked &self) -> (tracked r: WakeNoted)
    requires
      !(self.state.value() is Idle) && !(self.state.value() is Running),
    ensures
      r.sm_id() == self.state.instance_id(),
  {
    WakeNoted { sm_id: self.state.instance_id() }
  }

  /// The flag counts as a wake while the task has a ticket.
  pub proof fn noted_again(tracked &self, tracked again: &TaskSm::again) -> (tracked r: WakeNoted)
    requires
      self.state.value().has_ticket(),
      again.instance_id() == self.state.instance_id() && again.value(),
    ensures
      r.sm_id() == self.state.instance_id(),
  {
    WakeNoted { sm_id: self.state.instance_id() }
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
      old(self).lists(k),
      sm.id() == k.sm_id,
      ticket.instance_id() == k.sm_id,
      ticket.value() is None,
      !old(set)@.contains(k.sm_id),
    ensures
      final(self).lists(k),
      final(self).perm == old(self).perm,
      final(self).state == old(self).state,
      final(self).live == old(self).live,
      final(self).holder.value() == Some(r.value()),
      r.instance_id() == k.sm_id,
      r.value() == Some(final(set).id()),
      final(set).id() == old(set).id(),
      final(set)@ == old(set)@.insert(k.sm_id),
  {
    self.listed = Some(set.insert(k.sm_id));
    sm.move_ticket(None, Some(set.id()), ticket, &mut self.holder)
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
      old(self).lists(k),
      sm.id() == k.sm_id,
      ticket.instance_id() == k.sm_id,
      ticket.value() == Some(old(set).id()),
    ensures
      final(self).lists(k),
      final(self).perm == old(self).perm,
      final(self).state == old(self).state,
      final(self).live == old(self).live,
      final(self).holder.value() == Some(r.value()),
      r.instance_id() == k.sm_id,
      r.value() is None,
      final(set).id() == old(set).id(),
      final(set)@ == old(set)@.remove(k.sm_id),
  {
    sm.ticket_means_woken(ticket.value(), &self.state, &ticket, &self.holder);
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
  pub tracked word: Shared<AtomicInvariant<WordKey, Word, WordInv>>,
  pub tracked local: OwnerThreadOnly<LocalKey, Local, LocalInv>,
}

impl TaskShared {
  pub open spec fn wf(self, h: HeaderPerm) -> bool {
    &&& self.sm.id() == h.value().sm_id@
    &&& self.count@.constant() == (h.value().n_refs.id(), self.sm.id())
    &&& self.word@.constant() == Self::word_key(h, self.sm.id())
    &&& self.word@.namespace() == 3
    &&& self.local.constant() == Self::local_key(h, self.sm.id())
    &&& self.local.thread() == h.value().ctx.thread()
    &&& self.local.namespace() == 1
  }

  pub open spec fn word_key(h: HeaderPerm, sm_id: InstanceId) -> WordKey {
    WordKey { word: h.value().state.id(), sm_id, ids: h.value().ctx.ids() }
  }

  pub open spec fn local_key(h: HeaderPerm, sm_id: InstanceId) -> LocalKey {
    LocalKey { live_idx: h.value().live_idx.id(), again: h.value().again.id(), sm_id }
  }

  pub proof fn new(
    h: HeaderPerm,
    tracked sm: TaskSm::Instance,
    tracked count: Count,
    tracked word: Word,
    tracked local: Local,
  ) -> (tracked r: Self)
    requires
      sm.id() == h.value().sm_id@,
      CountInv::inv((h.value().n_refs.id(), sm.id()), count),
      WordInv::inv(Self::word_key(h, sm.id()), word),
      LocalInv::inv(Self::local_key(h, sm.id()), local),
    ensures
      r.wf(h),
      r.sm == sm,
  {
    let tracked local = OwnerThreadOnly::new(h.value().ctx.thread(), Self::local_key(h, sm.id()), local, 1);
    TaskShared {
      sm,
      count: Shared::new(AtomicInvariant::new((h.value().n_refs.id(), sm.id()), count, 0)),
      word: Shared::new(AtomicInvariant::new(Self::word_key(h, sm.id()), word, 3)),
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
      word: self.word.clone(),
      local: self.local.dup(),
    }
  }
}

}
