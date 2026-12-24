//! The local queue of one executor, in polling order. It lies in the `WakeCtx`, so that a wake on
//! the executor's thread queues its task at once.
//!
//! It owns a `TaskSet` and answers for every ticket in it. While a task is polled, its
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
use vstd::multiset::Multiset;
use vstd::{open_atomic_invariant, open_local_invariant};
use vstd::prelude::*;
use vstd::raw_ptr::ptr_ref;
use vstd::resource::Loc;
use vstd::resource::set::GhostSingleton;
use vstd::thread::{IsThread, ThreadId};
use vstd::tokens::{ElementToken, InstanceId, UniqueElementToken, UniqueValueToken, ValueToken};
use super::task::{drop_ref, LiveTask, LiveTasks, NewParts, NewTask, OwnerToken, RefToken, TaskRef, Turn};
#[cfg(verus_keep_ghost)]
use super::task_raw::same_address_same_task;
use super::task_raw::TaskHeader;
use super::task_state::*;
use super::global_queue::{GlobalView, WakeLog, IdLog, IdSm, IdSource, LiveIds};
use lion_executor_spec::events::{How, Joined};
use lion_executor_spec::global_log::GlobalLog;
use super::TID;
use super::waker::CtxIds;
use crate::collections::VecDeque;

verus! {

/// A task that joined a queue.
pub ghost struct Entry {
  pub addr: nat,
  pub id: TID,
  /// It was new then, and does not become live before it leaves the queue.
  pub spawned: bool,
}

impl Entry {
  /// It is of another task, by address or, for new tasks, by ID.
  pub open spec fn differs(self, other: Self) -> bool {
    self.addr != other.addr && (self.spawned && other.spawned ==> self.id != other.id)
  }
}

/// How the log names them.
pub open spec fn joined_of(entries: Seq<Entry>) -> Seq<Joined> {
  entries.map_values(|e: Entry| Joined { id: e.id, how: if e.spawned { How::Spawned } else { How::Woken } })
}

pub open spec fn has_id(entries: Seq<Entry>, id: TID) -> bool {
  exists |i: int| 0 <= i < entries.len() && (#[trigger] entries[i]).id == id
}

/// id is a new task there.
pub open spec fn spawned_in(entries: Seq<Entry>, id: TID) -> bool {
  exists |i: int| 0 <= i < entries.len() && (#[trigger] entries[i]).spawned && entries[i].id == id
}

/// The tasks that ever joined a queue, oldest first, and how many were taken out.
pub ghost struct Joins {
  pub history: Seq<Entry>,
  pub taken: nat,
}

impl Joins {
  pub open spec fn empty() -> Joins {
    Joins { history: Seq::empty(), taken: 0 }
  }

  pub open spec fn queue(self) -> Seq<Entry> {
    self.history.skip(self.taken as int)
  }

  pub open spec fn push(self, r: Entry) -> Joins {
    Joins { history: self.history.push(r), taken: self.taken }
  }

  pub open spec fn pop(self) -> Joins {
    Joins { history: self.history, taken: self.taken + 1 }
  }

  /// The tasks that joined after `old`.
  pub open spec fn since(self, old: Joins) -> Seq<Entry> {
    self.history.skip(old.history.len() as int)
  }

  /// `old`, and perhaps more tasks at the back.
  pub open spec fn extends(self, old: Joins) -> bool {
    &&& self.taken == old.taken <= old.history.len()
    &&& old.history.is_prefix_of(self.history)
    &&& self.queue() == old.queue() + self.since(old)
  }

  pub proof fn lemma_extends_self(self)
    requires self.taken <= self.history.len(),
    ensures self.extends(self),
  {
    assert(self.queue() =~= self.queue() + self.since(self));
  }

  /// If more tasks joined after `old`, so did all but the last.
  pub proof fn lemma_without_last(self, old: Joins)
    requires
      self.extends(old),
      self.since(old).len() > 0,
    ensures
      ({
        let rest = Joins { history: self.history.drop_last(), taken: self.taken };
        &&& rest.extends(old)
        &&& self == rest.push(self.history.last())
        &&& rest.queue() == self.queue().drop_last()
      }),
  {
    let rest = Joins { history: self.history.drop_last(), taken: self.taken };
    assert(rest.push(self.history.last()).history =~= self.history);
    assert(rest.queue() =~= old.queue() + rest.since(old));
    assert(rest.queue() =~= self.queue().drop_last());
    assert(old.history.is_prefix_of(rest.history));
  }

  pub proof fn lemma_extends_trans(self, mid: Joins, old: Joins)
    requires
      self.extends(mid),
      mid.extends(old),
    ensures
      self.extends(old),
  {
    assert forall |i: int| 0 <= i < old.history.len() implies old.history[i] == self.history[i] by {
      assert(old.history[i] == mid.history[i]);
    }
    assert(self.queue() =~= old.queue() + self.since(old));
  }

  proof fn lemma_push(self, r: Entry)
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
    /// How long the history was then. In the queue's invariant too: see `WokenEntry::New`.
    #[sharding(variable)] pub n_seen: nat,
    /// Held by the executor. Each `Executor::park_action` goes through `fall_asleep`. The next one,
    /// and `Executor::inv`, need `look_after_sleep` first.
    #[sharding(variable)] pub sleep: Sleep,
  }

  #[invariant]
  pub fn only_joins_since(&self) -> bool {
    &&& self.now.taken == self.seen.taken
    &&& self.seen.taken <= self.seen.history.len()
    &&& self.seen.history.is_prefix_of(self.now.history)
    &&& self.n_seen == self.seen.history.len()
  }

  init! {
    initialize() {
      init now = Joins::empty();
      init seen = Joins::empty();
      init n_seen = 0;
      init sleep = Sleep { stage: SleepStage::Awake, n_over: 0 };
    }
  }

  transition! {
    join(r: Entry) {
      update now = pre.now.push(r);
    }
  }

  transition! {
    look() {
      update seen = pre.now;
      update n_seen = pre.now.history.len();
    }
  }

  transition! {
    fall_asleep() {
      require(pre.sleep.stage is Awake);
      update sleep = Sleep { stage: SleepStage::Asleep, ..pre.sleep };
    }
  }

  /// The only way to end a sleep. The executor sees all that is in the queue then.
  transition! {
    look_after_sleep() {
      require(pre.sleep.stage is Asleep);
      update sleep = Sleep { stage: SleepStage::Awake, n_over: pre.sleep.n_over + 1 };
      update seen = pre.now;
      update n_seen = pre.now.history.len();
    }
  }

  transition! {
    take_first() {
      require(pre.now.taken < pre.now.history.len());
      update now = pre.now.pop();
      let n = if pre.n_seen > pre.now.taken { pre.n_seen } else { pre.now.taken + 1 };
      update seen = Joins { history: pre.now.history.take(n as int), taken: pre.now.taken + 1 };
      update n_seen = n;
    }
  }

  property! {
    extends_seen() {
      assert(pre.now.taken == pre.seen.taken);
      assert(pre.seen.taken <= pre.seen.history.len());
      assert(pre.seen.history.is_prefix_of(pre.now.history));
      assert(pre.n_seen == pre.seen.history.len());
    }
  }

  property! {
    taken_is_bounded() {
      assert(pre.now.taken <= pre.now.history.len());
      assert(pre.n_seen <= pre.now.history.len());
    }
  }

  #[inductive(initialize)] fn initialize_inductive(post: Self) { }
  #[inductive(join)] fn join_inductive(pre: Self, post: Self, r: Entry) { }
  #[inductive(look)] fn look_inductive(pre: Self, post: Self) { }
  #[inductive(fall_asleep)] fn fall_asleep_inductive(pre: Self, post: Self) { }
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
}

pub ghost struct QueueIds {
  pub cell: CellId,
  /// Whether the executor went away.
  pub closed: CellId,
  /// The queue's `TaskSet`.
  pub set: Loc,
  pub sm: InstanceId,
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
  pub tracked global: GlobalView,
  pub tracked ids: IdLog,
  pub tracked live_ids: LiveIds,
}

impl ExecutorTokens {
  pub open spec fn wf(self, ids: CtxIds) -> bool {
    &&& self.here@ == ids.thread
    &&& self.turn.id() == ids.turn && self.turn@ == Set::<nat>::empty()
    &&& self.live.id() == ids.live && self.live@ == Set::<nat>::empty()
    &&& self.members.id() == ids.members && self.members@ == Set::<nat>::empty()
    &&& self.local.instance_id() == ids.local.sm && self.local.value() == Joins::empty()
    &&& self.sleep.id() == ids.local.sm && self.sleep@ == (Sleep { stage: SleepStage::Awake, n_over: 0 })
    &&& self.global.id() == ids.global && self.global@ == GlobalLog::empty()
    &&& self.ids.id() == ids.tasks && self.ids@ == Set::<TID>::empty()
    &&& self.live_ids.wf() && self.live_ids.id() == ids.tasks && self.live_ids@ == Set::<TID>::empty()
    &&& self.live_ids.yielded() == Multiset::<TID>::empty()
  }
}

/// A queue entry is a pointer. This is the reference and the ticket it stands for.
pub tracked struct WokenEntry {
  pub tracked task: RefToken,
  pub tracked ticket: TaskSm::ticket,
  pub tracked member: GhostSingleton<nat>,
}

impl WokenEntry {
  /// The queue lists the ticket already, but does not have the entry yet.
  pub open spec fn listed(self, ptr: *mut TaskHeader) -> bool {
    &&& self.task.wf(ptr)
    &&& self.ticket.instance_id() == self.task.token.instance_id()
    &&& self.ticket.value() == Some(Place::Listed(self.task.header().ctx.ids().local.set))
    &&& self.task.accepted is Some
    &&& self.member.id() == self.task.header().ctx.ids().members && self.member@ == ptr@.addr
  }
}

/// Whether the executor's log names a new task yet.
pub tracked enum NewId {
  Fresh(IdSm::fresh),
  Waiting(IdSm::waiting),
}

impl NewId {
  pub open spec fn names(self, sm: InstanceId, id: TID) -> bool {
    match self {
      NewId::Fresh(t) => t.instance_id() == sm && t.element() == id,
      NewId::Waiting(t) => t.instance_id() == sm && t.element() == id,
    }
  }
}

/// What a queue entry brings besides the reference.
pub tracked enum Claim {
  Woken { ticket: TaskSm::ticket, member: GhostSingleton<nat> },
  /// All that `LiveTasks` needs to take in a new task.
  New { owner: OwnerToken, newcomer: TaskSm::newcomer, id: NewId },
}

/// A queue entry is a pointer. This is what it stands for.
pub tracked struct QueueEntry {
  pub tracked task: RefToken,
  pub tracked claim: Claim,
}

impl QueueEntry {
  /// It is what the history of the queue names `entry`.
  pub open spec fn wf(self, k: CtxIds, ptr: *mut TaskHeader, entry: Entry) -> bool {
    let sm_id = self.task.token.instance_id();
    &&& entry == (Entry { addr: ptr@.addr as nat, id: self.task.header().id@, spawned: self.claim is New })
    &&& self.task.wf(ptr)
    &&& self.task.header().ctx.ids() == k
    &&& self.task.accepted is Some <==> self.claim is Woken
    &&& match self.claim {
      Claim::Woken { ticket, member } => {
        &&& ticket.instance_id() == sm_id && ticket.value() == Some(Place::Listed(k.local.set))
        &&& member.id() == k.members && member@ == ptr@.addr
      },
      Claim::New { owner, newcomer, id } => {
        &&& owner.wf(ptr) && owner.future.pollable()
        &&& owner.header().ctx == self.task.header().ctx
        &&& owner.header().id == self.task.header().id
        &&& owner.sm_id() == sm_id && newcomer.instance_id() == sm_id
        &&& id.names(k.tasks, entry.id)
      },
    }
  }
}

/// What the executor took out of a queue for a poll.
pub enum Popped {
  Woken(Turn),
  /// `LiveTasks::accept` makes it a `Turn`.
  New(NewParts),
}

impl Popped {
  pub open spec fn entry(self) -> Entry {
    match self {
      Popped::Woken(t) => Entry { addr: t@, id: t.id(), spawned: false },
      Popped::New(new) => Entry { addr: new@, id: new.id(), spawned: true },
    }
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
  pub tracked entries: Map<nat, QueueEntry>,
  pub tracked sm: QueueSm::Instance,
  pub tracked now: QueueSm::now,
  /// The log names the new tasks up to here.
  pub tracked n_seen: QueueSm::n_seen,
  pub tracked closed: pcell::PointsTo<bool>,
}

impl Woken {
  pub open spec fn queue(self) -> Seq<*mut TaskHeader> {
    self.perm.value()@
  }

  pub open spec fn joins(self) -> Joins {
    self.now.value()
  }

  /// `WokenInv` for the entry at i.
  pub open spec fn entry_ok(self, k: CtxIds, i: int) -> bool {
    let r = self.queue()[i]@.addr as nat;
    &&& self.entries.contains_key(r)
    &&& self.entries[r].wf(k, self.queue()[i], self.joins().queue()[i])
    &&& self.entries[r].claim matches Claim::New { id, .. } ==>
          (id is Waiting <==> self.joins().taken + i < self.n_seen.value())
  }

  pub open spec fn differ(self, i: int, j: int) -> bool {
    self.joins().queue()[i].differs(self.joins().queue()[j])
  }
}

pub struct WokenInv;

impl InvariantPredicate<CtxIds, Woken> for WokenInv {
  open spec fn inv(k: CtxIds, v: Woken) -> bool {
    let queue = v.queue();
    &&& v.perm.id() == k.local.cell
    &&& v.closed.id() == k.local.closed
    &&& v.set.id() == k.local.set
    &&& v.sm.id() == k.local.sm && v.now.instance_id() == k.local.sm && v.n_seen.instance_id() == k.local.sm
    &&& v.joins().taken + queue.len() == v.joins().history.len()
    &&& forall |i: int| 0 <= i < queue.len() ==> #[trigger] v.entry_ok(k, i)
    &&& forall |i: int, j: int| 0 <= i < j < queue.len() ==> #[trigger] v.differ(i, j)
    &&& forall |r: nat| #[trigger] v.set@.contains(r) ==>
          exists |i: int| 0 <= i < queue.len() && (#[trigger] v.joins().queue()[i]).addr == r
            && !v.joins().queue()[i].spawned
  }
}

impl WokenInv {
  proof fn lemma_popped(k: CtxIds, old: Woken, new: Woken)
    requires
      Self::inv(k, old),
      old.queue().len() > 0,
      new.perm.id() == old.perm.id(),
      new.closed == old.closed,
      new.queue() == old.queue().subrange(1, old.queue().len() as int),
      new.set.id() == old.set.id(),
      new.set@ == if old.joins().queue()[0].spawned { old.set@ } else { old.set@.remove(old.queue()[0]@.addr as nat) },
      new.entries == old.entries.remove(old.queue()[0]@.addr as nat),
      new.sm == old.sm,
      new.now.instance_id() == old.now.instance_id(),
      new.n_seen.instance_id() == old.n_seen.instance_id(),
      new.n_seen.value() == if old.n_seen.value() > old.joins().taken { old.n_seen.value() } else { old.joins().taken + 1 },
      new.joins() == old.joins().pop(),
    ensures
      Self::inv(k, new),
  {
    let (q0, q) = (old.queue(), new.queue());
    assert(old.entry_ok(k, 0));
    assert forall |i: int| 0 <= i < q.len() implies #[trigger] new.entry_ok(k, i) by {
      assert(q[i] == q0[i + 1]);
      assert(new.joins().queue()[i] == old.joins().queue()[i + 1]);
      assert(old.entry_ok(k, i + 1));
      assert(old.differ(0, i + 1));
    }
    assert forall |i: int, j: int| 0 <= i < j < q.len() implies #[trigger] new.differ(i, j) by {
      assert(old.differ(i + 1, j + 1));
      assert(new.joins().queue()[i] == old.joins().queue()[i + 1]);
      assert(new.joins().queue()[j] == old.joins().queue()[j + 1]);
    }
    assert forall |r: nat| #[trigger] new.set@.contains(r) implies
      exists |i: int| 0 <= i < q.len() && (#[trigger] new.joins().queue()[i]).addr == r
        && !new.joins().queue()[i].spawned by {
      let i = choose |i: int| 0 <= i < q0.len() && (#[trigger] old.joins().queue()[i]).addr == r
        && !old.joins().queue()[i].spawned;
      if i > 0 { assert(old.differ(0, i)); }
      assert(new.joins().queue()[i - 1] == old.joins().queue()[i]);
    }
  }

  /// Logs the new tasks among the entries from `n_seen` up to `n`, by place in the history.
  proof fn log_new(k: CtxIds, tracked woken: &mut Woken, tracked ids: &mut IdLog, n: nat)
    requires
      Self::inv(k, *old(woken)),
      old(ids).id() == k.tasks,
      old(woken).joins().taken <= old(woken).n_seen.value() <= n <= old(woken).joins().history.len(),
    ensures
      final(ids).id() == old(ids).id(),
      forall |id: TID| #[trigger] final(ids)@.contains(id) <==> old(ids)@.contains(id)
        || spawned_in(old(woken).joins().history.subrange(old(woken).n_seen.value() as int, n as int), id),
      forall |id: TID| #[trigger] spawned_in(
        old(woken).joins().history.subrange(old(woken).n_seen.value() as int, n as int), id) ==> !old(ids)@.contains(id),
      *final(woken) == (Woken { entries: final(woken).entries, ..*old(woken) }),
      forall |i: int| 0 <= i < final(woken).queue().len() ==> #[trigger] final(woken).logged_up_to(k, i, n),
    decreases n - old(woken).n_seen.value(),
  {
    let start = woken.n_seen.value();
    let joins = woken.joins();
    if n == start {
      assert forall |i: int| 0 <= i < woken.queue().len() implies #[trigger] woken.logged_up_to(k, i, n) by {
        assert(woken.entry_ok(k, i));
      }
    } else {
      Self::log_new(k, woken, ids, (n - 1) as nat);
      let i = n - 1 - joins.taken;
      let entry = joins.queue()[i];
      let r = woken.queue()[i]@.addr as nat;
      let before = *woken;
      let logged = ids@;
      assert(woken.logged_up_to(k, i, (n - 1) as nat));
      let (s0, s1) = (joins.history.subrange(start as int, n - 1), joins.history.subrange(start as int, n as int));
      assert(s1 =~= s0.push(entry));
      let tracked QueueEntry { task, claim } = woken.entries.tracked_remove(r);
      let tracked claim = match claim {
        Claim::New { owner, newcomer, id: NewId::Fresh(fresh) } => {
          Claim::New { owner, newcomer, id: NewId::Waiting(ids.log_spawn(fresh)) }
        },
        claim => claim,
      };
      woken.entries.tracked_insert(r, QueueEntry { task, claim });
      assert forall |j: int| 0 <= j < woken.queue().len() implies #[trigger] woken.logged_up_to(k, j, n) by {
        assert(before.logged_up_to(k, j, (n - 1) as nat));
        if j < i { assert(old(woken).differ(j, i)); }
        if j > i { assert(old(woken).differ(i, j)); }
      }
      assert forall |id: TID| spawned_in(s1, id) <==> spawned_in(s0, id) || (entry.spawned && entry.id == id) by {
        if spawned_in(s0, id) {
          let m = choose |m: int| 0 <= m < s0.len() && (#[trigger] s0[m]).spawned && s0[m].id == id;
          assert(s1[m] == s0[m]);
        }
        if spawned_in(s1, id) {
          let m = choose |m: int| 0 <= m < s1.len() && (#[trigger] s1[m]).spawned && s1[m].id == id;
          if m < s0.len() { assert(s1[m] == s0[m]); }
        }
        if entry.spawned && entry.id == id { assert(s1[s0.len() as int] == entry); }
      }
    }
  }

  /// The executor sees all that is in the queue, and names the new tasks to its log.
  proof fn look(
    tracked live: &LiveTasks,
    k: CtxIds,
    tracked woken: &mut Woken,
    tracked seen: &mut QueueSm::seen,
    tracked ids: &mut IdLog,
  )
    requires
      Self::inv(k, *old(woken)),
      live.wf(),
      k == live.ids(),
      old(ids).id() == k.tasks,
      old(seen).instance_id() == k.local.sm,
    ensures
      Self::inv(k, *final(woken)),
      final(woken).same_but_seen(*old(woken)),
      final(woken).n_seen.value() == final(woken).joins().history.len(),
      final(seen).instance_id() == k.local.sm,
      final(seen).value() == final(woken).joins(),
      seen_ok(live, k, *old(seen), *old(ids), final(seen).value(), *final(ids)),
  {
    woken.sm.extends_seen(&woken.now, seen, &woken.n_seen);
    let (before, now) = (seen.value(), woken.joins());
    let start = *woken;
    Self::log_new(k, woken, ids, now.history.len());
    let mid = *woken;
    woken.sm.look(&woken.now, seen, &mut woken.n_seen);
    assert(now.history.subrange(before.history.len() as int, now.history.len() as int) =~= now.since(before));
    assert(now.queue() =~= before.queue() + now.since(before));
    assert forall |i: int| 0 <= i < woken.queue().len() implies #[trigger] woken.entry_ok(k, i) by {
      assert(mid.logged_up_to(k, i, now.history.len()));
    }
    assert forall |i: int, j: int| 0 <= i < j < woken.queue().len() implies #[trigger] woken.differ(i, j) by {
      assert(start.differ(i, j));
    }
    Self::lemma_names(live, k, woken);
  }

  /// Nothing that the invariant reads changed.
  proof fn lemma_same(k: CtxIds, old: Woken, new: Woken)
    requires
      Self::inv(k, old),
      new == (Woken { n_seen: new.n_seen, closed: new.closed, ..old }),
      new.n_seen.instance_id() == old.n_seen.instance_id() && new.n_seen.value() == old.n_seen.value(),
      new.closed.id() == old.closed.id(),
    ensures
      Self::inv(k, new),
  {
    assert forall |i: int| 0 <= i < new.queue().len() implies #[trigger] new.entry_ok(k, i) by {
      assert(old.entry_ok(k, i));
    }
    assert forall |i: int, j: int| 0 <= i < j < new.queue().len() implies #[trigger] new.differ(i, j) by {
      assert(old.differ(i, j));
    }
  }

  /// All entries that the executor has seen are of live tasks or of logged new ones.
  proof fn lemma_names(tracked live: &LiveTasks, k: CtxIds, tracked woken: &Woken)
    requires
      Self::inv(k, *woken),
      live.wf(),
      k == live.ids(),
      woken.n_seen.value() == woken.joins().history.len(),
    ensures
      live.names(woken.joins().queue()),
  {
    let queue = woken.joins().queue();
    Self::lemma_names_up_to(live, k, woken, queue.len());
    assert forall |i: int, j: int| 0 <= i < j < queue.len() implies (#[trigger] queue[i]).differs(#[trigger] queue[j]) by {
      assert(woken.differ(i, j));
    }
  }

  proof fn lemma_names_up_to(tracked live: &LiveTasks, k: CtxIds, tracked woken: &Woken, n: nat)
    requires
      Self::inv(k, *woken),
      live.wf(),
      k == live.ids(),
      woken.n_seen.value() == woken.joins().history.len(),
      n <= woken.queue().len(),
    ensures
      forall |i: int| 0 <= i < n ==> live.names_one(#[trigger] woken.joins().queue()[i]),
    decreases n,
  {
    if n > 0 {
      Self::lemma_names_up_to(live, k, woken, (n - 1) as nat);
      Self::lemma_names_one(live, k, woken, n - 1);
    }
  }

  proof fn lemma_names_one(tracked live: &LiveTasks, k: CtxIds, tracked woken: &Woken, i: int)
    requires
      Self::inv(k, *woken),
      live.wf(),
      k == live.ids(),
      woken.n_seen.value() == woken.joins().history.len(),
      0 <= i < woken.queue().len(),
    ensures
      live.names_one(woken.joins().queue()[i]),
  {
    assert(woken.entry_ok(k, i));
    let ptr = woken.queue()[i];
    let tracked e = woken.entries.tracked_borrow(ptr@.addr as nat);
    match &e.claim {
      Claim::Woken { member, .. } => {
        member.agree(live.members());
        live.lemma_same_token(&e.task, ptr);
      },
      Claim::New { id: NewId::Waiting(waiting), .. } => { live.lemma_waiting(waiting); },
      _ => { },
    }
  }

  /// A task that is not in the queue yet joins at the back.
  proof fn lemma_pushed(k: CtxIds, old: Woken, new: Woken, ptr: *mut TaskHeader, e: QueueEntry)
    requires
      Self::inv(k, old),
      forall |i: int| 0 <= i < old.queue().len() ==> {
        let other = #[trigger] old.joins().queue()[i];
        other.addr != ptr@.addr && (e.claim is New && other.spawned ==> other.id != e.task.header().id@)
      },
      old.n_seen.value() <= old.joins().history.len(),
      e.claim matches Claim::New { id, .. } ==> id is Fresh,
      e.wf(k, ptr, Entry { addr: ptr@.addr as nat, id: e.task.header().id@, spawned: e.claim is New }),
      new.perm.id() == old.perm.id(),
      new.closed == old.closed,
      new.queue() == old.queue().push(ptr),
      new.set.id() == old.set.id(),
      forall |r: nat| #[trigger] new.set@.contains(r) ==> old.set@.contains(r) || r == ptr@.addr && !(e.claim is New),
      new.entries == old.entries.insert(ptr@.addr as nat, e),
      new.sm == old.sm,
      new.now.instance_id() == old.now.instance_id(),
      new.n_seen == old.n_seen,
      new.joins() == old.joins().push(Entry { addr: ptr@.addr as nat, id: e.task.header().id@, spawned: e.claim is New }),
    ensures
      Self::inv(k, new),
  {
    let n = old.queue().len() as int;
    let (q0, q) = (old.joins().queue(), new.joins().queue());
    assert forall |i: int| 0 <= i < n implies #[trigger] q[i] == q0[i] by { }
    assert(q[n] == new.joins().history.last());
    assert forall |i: int| 0 <= i < new.queue().len() implies #[trigger] new.entry_ok(k, i) by {
      if i < n {
        assert(old.entry_ok(k, i));
        assert(q0[i].addr != ptr@.addr);
      }
    }
    assert forall |i: int, j: int| 0 <= i < j < new.queue().len() implies #[trigger] new.differ(i, j) by {
      if j < n { assert(old.differ(i, j)); } else { assert(q[i] == q0[i]); }
    }
    assert forall |r: nat| #[trigger] new.set@.contains(r) implies
      exists |i: int| 0 <= i < new.queue().len() && (#[trigger] q[i]).addr == r && !q[i].spawned by {
      if r == ptr@.addr && !(e.claim is New) {
        assert(q[n].addr == r);
      } else {
        let i = choose |i: int| 0 <= i < n && (#[trigger] q0[i]).addr == r && !q0[i].spawned;
        assert(q[i].addr == r);
      }
    }
  }

  /// If the task at `ptr` is in the queue, its entry names it.
  proof fn lemma_entry_of(tracked woken: &Woken, k: CtxIds, tracked task: &RefToken, ptr: *mut TaskHeader, i: int)
    requires
      Self::inv(k, *woken),
      task.wf(ptr),
      0 <= i < woken.queue().len(),
      woken.joins().queue()[i].addr == ptr@.addr,
    ensures
      woken.joins().queue()[i].id == task.header().id@,
      woken.entries.contains_key(ptr@.addr as nat),
      woken.entries[ptr@.addr as nat].wf(k, ptr, woken.joins().queue()[i]),
      woken.entries[ptr@.addr as nat].task.token.instance_id() == task.token.instance_id(),
  {
    assert(woken.entry_ok(k, i));
    let tracked other = woken.entries.tracked_borrow(ptr@.addr as nat);
    same_address_same_task(task.header_perm(), other.task.header_perm());
  }
}

impl Woken {
  /// The queue without the task at `r`, which is listed already.
  pub open spec fn lists_more(self, k: CtxIds, before: Woken, r: nat) -> bool {
    &&& WokenInv::inv(k, before)
    &&& self == (Woken { set: self.set, ..before })
    &&& self.set.id() == before.set.id() && self.set@ == before.set@.insert(r)
    &&& forall |i: int| 0 <= i < before.queue().len() ==> (#[trigger] before.joins().queue()[i]).addr != r
  }

  /// Whoever has the ticket of a task knows that the task is not in the queue. Lists it there,
  /// in the same step in which the task's bits change. The entry must follow.
  pub(super) proof fn list(
    tracked &mut self,
    k: CtxIds,
    tracked bits: &mut Bits,
    tracked task: &RefToken,
    ptr: *mut TaskHeader,
    tracked ticket: TaskSm::ticket,
  ) -> (tracked r: TaskSm::ticket)
    requires
      WokenInv::inv(k, *old(self)),
      task.wf(ptr),
      k == task.header().ctx.ids(),
      ticket.instance_id() == task.token.instance_id(),
      ticket.value() is None,
      old(bits).agrees_but_state(task.bits_key()),
    ensures
      final(self).lists_more(k, *old(self), ptr@.addr as nat),
      final(bits).agrees_but_state(task.bits_key()),
      final(bits).keeps(*old(bits)),
      final(bits).holder.value() == Some(r.value()),
      r.instance_id() == task.token.instance_id(),
      r.value() == Some(Place::Listed(k.local.set)),
  {
    let tracked mut ticket = ticket;
    let r = ptr@.addr as nat;
    let queue = self.joins().queue();
    if exists |i: int| 0 <= i < queue.len() && (#[trigger] queue[i]).addr == r {
      let i = choose |i: int| 0 <= i < queue.len() && (#[trigger] queue[i]).addr == r;
      WokenInv::lemma_entry_of(self, k, task, ptr, i);
      match &self.entries.tracked_borrow(r).claim {
        Claim::Woken { ticket: other, .. } => { ticket.unique(other); },
        Claim::New { newcomer, .. } => { task.shared.sm.newcomer_has_no_ticket(ticket.value(), &ticket, newcomer); },
      }
      assert(false);
    }
    assert(!self.set@.contains(r));
    bits.enter(task.bits_key(), &task.shared.sm, ticket, &mut self.set)
  }

  pub open spec fn logged_up_to(self, k: CtxIds, i: int, n: nat) -> bool {
    let r = self.queue()[i]@.addr as nat;
    &&& self.entries.contains_key(r)
    &&& self.entries[r].wf(k, self.queue()[i], self.joins().queue()[i])
    &&& self.entries[r].claim matches Claim::New { id, .. } ==>
          (id is Waiting <==> self.joins().taken + i < n)
  }

  pub open spec fn same_but_seen(self, old: Self) -> bool {
    &&& self.perm == old.perm && self.set == old.set && self.sm == old.sm && self.now == old.now
    &&& self.closed == old.closed
    &&& self.n_seen.instance_id() == old.n_seen.instance_id()
  }
}

/// After a look the executor knows all entries up to `now`, and its log may name the new tasks.
pub open spec fn seen_ok(
  live: &LiveTasks, k: CtxIds, old_seen: QueueSm::seen, old_ids: IdLog, now: Joins, ids: IdLog,
) -> bool {
  let old = old_seen.value();
  &&& now.extends(old)
  &&& live.names(now.queue())
  &&& logs_new(old_ids, ids, now.since(old))
}

/// One look after another is as one.
pub proof fn seen_ok_trans(
  live: &LiveTasks, k: CtxIds, seen0: QueueSm::seen, ids0: IdLog, seen1: QueueSm::seen, ids1: IdLog, now: Joins, ids: IdLog,
)
  requires
    seen_ok(live, k, seen0, ids0, seen1.value(), ids1),
    seen_ok(live, k, seen1, ids1, now, ids),
  ensures
    seen_ok(live, k, seen0, ids0, now, ids),
{
  let (a, b) = (seen0.value(), seen1.value());
  now.lemma_extends_trans(b, a);
  let (s1, s2, s) = (b.since(a), now.since(b), now.since(a));
  assert forall |i: int| 0 <= i < b.history.len() implies b.history[i] == now.history[i] by { }
  assert(s =~= s1 + s2);
  assert forall |id: TID| #[trigger] spawned_in(s, id) <==> spawned_in(s1, id) || spawned_in(s2, id) by {
    if spawned_in(s1, id) {
      let i = choose |i: int| 0 <= i < s1.len() && (#[trigger] s1[i]).spawned && s1[i].id == id;
      assert(s[i] == s1[i]);
    }
    if spawned_in(s2, id) {
      let i = choose |i: int| 0 <= i < s2.len() && (#[trigger] s2[i]).spawned && s2[i].id == id;
      assert(s[s1.len() + i] == s2[i]);
    }
    if spawned_in(s, id) {
      let i = choose |i: int| 0 <= i < s.len() && (#[trigger] s[i]).spawned && s[i].id == id;
      if i < s1.len() { assert(s1[i] == s[i]); } else { assert(s2[i - s1.len()] == s[i]); }
    }
  }
}

/// `ids` has the new tasks among `joined` too.
pub open spec fn logs_new(old: IdLog, ids: IdLog, joined: Seq<Entry>) -> bool {
  &&& ids.id() == old.id()
  &&& forall |id: TID| #[trigger] ids@.contains(id) <==> old@.contains(id) || spawned_in(joined, id)
  &&& forall |id: TID| #[trigger] spawned_in(joined, id) ==> !old@.contains(id)
}

/// A new, empty queue that no executor has yet.
pub struct QueueParts {
  cell: PCell<VecDeque<TaskPtr>>,
  closed: PCell<bool>,
  tokens: Tracked<Woken>,
}

impl QueueParts {
  pub closed spec fn ids(self) -> QueueIds {
    let t = self.tokens@;
    QueueIds { cell: self.cell.id(), closed: self.closed.id(), set: t.set.id(), sm: t.sm.id() }
  }

  pub closed spec fn wf(self) -> bool {
    let t = self.tokens@;
    &&& forall |k: CtxIds| k.local == self.ids() ==> #[trigger] WokenInv::inv(k, t)
  }

  pub fn new() -> (r: (Self, Tracked<QueueSm::seen>, Tracked<SleepToken>))
    ensures
      r.0.wf(),
      r.1@.instance_id() == r.0.ids().sm,
      r.1@.value() == Joins::empty(),
      r.2@.id() == r.0.ids().sm,
      r.2@@ == (Sleep { stage: SleepStage::Awake, n_over: 0 }),
  {
    let (cell, Tracked(perm)) = PCell::new(VecDeque::new());
    let (closed, Tracked(closed_perm)) = PCell::new(false);
    let tracked (set, _) = TaskSet::new(Set::empty());
    let tracked (Tracked(sm), Tracked(now), Tracked(seen), Tracked(n_seen), Tracked(sleep)) = QueueSm::Instance::initialize();
    let tracked sleep = SleepToken { sm, state: sleep };
    let tracked tokens = Woken { perm, set, entries: Map::tracked_empty(), sm, now, n_seen, closed: closed_perm };
    (QueueParts { cell, closed, tokens: Tracked(tokens) }, Tracked(seen), Tracked(sleep))
  }
}

pub struct WokenQueue {
  cell: PCell<VecDeque<TaskPtr>>,
  /// Set when the executor goes away. A new task in the queue would then never be dropped.
  closed: PCell<bool>,
  inv: Tracked<OwnerThreadOnly<CtxIds, Woken, WokenInv>>,
  /// Here because a `WakeCtx`, which every task has, gives access to this struct.
  ids: Tracked<IdSource>,
  /// So is this.
  wake_log: Tracked<WakeLog>,
}

impl WokenQueue {
  #[verifier::type_invariant]
  spec fn wf(self) -> bool {
    &&& self.cell.id() == self.key().local.cell
    &&& self.closed.id() == self.key().local.closed
    &&& self.inv@.thread() == self.key().thread
    &&& self.inv@.namespace() == 2
    &&& self.ids@.id() == self.key().tasks
    &&& self.wake_log@.id() == self.key().global
  }

  /// Where a wake from another thread is logged.
  #[inline(always)]
  pub(super) fn wake_log(&self) -> (r: Tracked<&WakeLog>)
    ensures r@.id() == self.key().global,
  {
    proof { use_type_invariant(self); }
    Tracked(self.wake_log.borrow())
  }

  /// Where a new task gets its ID.
  #[inline(always)]
  pub(super) fn ids(&self) -> (r: Tracked<&IdSource>)
    ensures r@.id() == self.key().tasks,
  {
    proof { use_type_invariant(self); }
    Tracked(self.ids.borrow())
  }

  pub closed spec fn key(self) -> CtxIds {
    self.inv@.constant()
  }

  /// `k` says whose queue it is.
  pub fn new(k: Ghost<CtxIds>, parts: QueueParts, ids: Tracked<IdSource>, wake_log: Tracked<WakeLog>) -> (r: Self)
    requires
      parts.wf(),
      parts.ids() == k@.local,
      ids@.id() == k@.tasks,
      wake_log@.id() == k@.global,
    ensures
      r.key() == k@,
  {
    let QueueParts { cell, closed, tokens: Tracked(tokens) } = parts;
    let ghost k = k@;
    WokenQueue { cell, closed, inv: Tracked(OwnerThreadOnly::new(k.thread, k, tokens, 2)), ids, wake_log }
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

  /// Looks at what joined the queue. The log may name the new tasks from now on. All it costs at
  /// run time is reading the length.
  #[inline(always)]
  pub fn look(
    &self,
    live: &LiveTasks,
    Tracked(seen): Tracked<&mut QueueSm::seen>,
    Tracked(ids): Tracked<&mut IdLog>,
  ) -> (n: usize)
    requires
      live.wf(),
      self.key() == live.ids(),
      old(ids).id() == self.key().tasks,
      old(seen).instance_id() == self.key().local.sm,
    ensures
      final(seen).instance_id() == old(seen).instance_id(),
      seen_ok(live, self.key(), *old(seen), *old(ids), final(seen).value(), *final(ids)),
      n == final(seen).value().queue().len(),
  {
    proof { use_type_invariant(self); }
    let tracked inv = self.inv.borrow().borrow(live.here());
    let n;
    open_local_invariant!(inv => woken => {
      proof { WokenInv::look(live, inv.constant(), &mut woken, seen, ids); }
      n = self.cell.borrow(Tracked(&woken.perm)).len();
    });
    n
  }

  /// `look` at the end of a sleep: sees all that joined the queue until now.
  #[inline(always)]
  pub fn look_after_sleep(
    &self,
    live: &LiveTasks,
    Tracked(seen): Tracked<&mut QueueSm::seen>,
    Tracked(ids): Tracked<&mut IdLog>,
    Tracked(sleep): Tracked<&mut SleepToken>,
  )
    requires
      live.wf(),
      self.key() == live.ids(),
      old(ids).id() == self.key().tasks,
      old(seen).instance_id() == self.key().local.sm,
      old(sleep).id() == self.key().local.sm,
      old(sleep)@.stage is Asleep,
    ensures
      final(seen).instance_id() == old(seen).instance_id(),
      seen_ok(live, self.key(), *old(seen), *old(ids), final(seen).value(), *final(ids)),
      final(sleep).id() == old(sleep).id(),
      final(sleep)@ == (Sleep { stage: SleepStage::Awake, n_over: old(sleep)@.n_over + 1 }),
  {
    proof { use_type_invariant(self); }
    let tracked inv = self.inv.borrow().borrow(live.here());
    open_local_invariant!(inv => woken => {
      proof {
        WokenInv::look(live, inv.constant(), &mut woken, seen, ids);
        use_type_invariant(&*sleep);
        let ghost looked = woken;
        woken.sm.look_after_sleep(&woken.now, seen, &mut woken.n_seen, &mut sleep.state);
        WokenInv::lemma_same(inv.constant(), looked, woken);
      }
    });
  }

  /// Takes out the first task for a poll. `turn` lists its ticket from now on, unless it is new.
  pub fn pop_front(
    &self,
    live: &LiveTasks,
    Tracked(seen): Tracked<&mut QueueSm::seen>,
    Tracked(ids): Tracked<&mut IdLog>,
    Tracked(turn): Tracked<&mut TaskSet>,
  ) -> (r: Option<Popped>)
    requires
      live.wf(),
      self.key() == live.ids(),
      old(ids).id() == self.key().tasks,
      old(seen).instance_id() == self.key().local.sm,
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
        &&& seen_ok(live, self.key(), *old(seen), *old(ids), now, *final(ids))
        &&& match r {
          Some(p) => now.queue().len() > 0 && now.queue()[0] == p.entry()
            && final(seen).value() == now.pop() && final(seen).value().queue() == now.queue().drop_first(),
          None => now.queue().len() == 0,
        }
      }),
      match r {
        Some(Popped::Woken(t)) => t.ctx_ids() == live.ids()
          && t.holder() == Some(Place::Listed(final(turn).id()))
          && t.thread() == live.ids().thread
          && final(turn)@ == old(turn)@.insert(t@),
        Some(Popped::New(new)) => new.ctx_ids() == live.ids() && *final(turn) == *old(turn),
        None => *final(turn) == *old(turn),
      },
  {
    proof { use_type_invariant(self); }
    let tracked here = live.here();
    let tracked inv = self.inv.borrow().borrow(here);
    let tracked mut task_ref = None;
    let tracked mut woken_parts = None;
    let tracked mut new_parts = None;
    let popped;
    let mut is_new = false;
    open_local_invariant!(inv => woken => {
      proof { WokenInv::look(live, inv.constant(), &mut woken, seen, ids); }
      let ghost old_woken = woken;
      popped = self.cell.borrow_mut(Tracked(&mut woken.perm)).pop_front();
      if let Some(TaskPtr { ptr }) = popped {
        let ghost r = ptr@.addr as nat;
        assert(old_woken.entry_ok(inv.constant(), 0));
        assert(old_woken.queue()[0] == ptr);
        assert(live.names_one(old_woken.joins().queue()[0]));
        let tracked QueueEntry { task, claim } = woken.entries.tracked_remove(r);
        let tracked shared = task.shared.dup();
        let ghost k = TaskShared::bits_key(task.token.element(), shared.sm.id());
        assert(shared.wf(task.token.element()));
        let header = ptr_ref(ptr, Tracked(task.header_perm()));
        let bits;
        open_atomic_invariant!(shared.bits.borrow() => local => {
          bits = header.bits.load(Tracked(&local.perm));
          proof {
            match claim {
              Claim::Woken { ticket, member } => {
                shared.sm.ticket_means_woken(ticket.value(), &local.state, &ticket, &local.holder);
                live.lemma_same_token(&task, ptr);
                let tracked t = local.leave(k, &shared.sm, ticket, &mut woken.set);
                let tracked ticket = local.enter(k, &shared.sm, t, turn);
                woken_parts = Some((ticket, member));
              },
              Claim::New { owner, newcomer, id } => {
                shared.sm.newcomer_is_new(&local.state, &newcomer);
                match id {
                  NewId::Waiting(waiting) => { new_parts = Some((owner, newcomer, waiting)); },
                  NewId::Fresh(_) => { },
                }
              },
            }
          }
        });
        is_new = bits == NEW;
        proof {
          woken.now.value().lemma_pop();
          woken.sm.take_first(&mut woken.now, seen, &mut woken.n_seen);
          assert(old_woken.joins().history.take(old_woken.joins().history.len() as int) =~= old_woken.joins().history);
          WokenInv::lemma_popped(inv.constant(), old_woken, woken);
          task_ref = Some(task);
        }
      }
    });
    let TaskPtr { ptr } = popped?;
    let tracked task = task_ref.tracked_unwrap();
    if is_new {
      let tracked (owner, newcomer, waiting) = new_parts.tracked_unwrap();
      Some(Popped::New(NewParts::from_entry(ptr, Tracked(task), Tracked(owner), Tracked(newcomer), Tracked(waiting))))
    } else {
      let tracked (ticket, member) = woken_parts.tracked_unwrap();
      Some(Popped::Woken(Turn::new(TaskRef::from_raw(ptr, Tracked(task)), Tracked(ticket), Tracked(member))))
    }
  }

  /// Puts a new task at the back of the local queue. Gives it back if the executor is gone.
  pub fn push_new(&self, new: NewTask, Tracked(here): Tracked<&IsThread>) -> (r: Option<NewTask>)
    requires
      self.key() == new.ctx_ids(),
      here@ == self.key().thread,
    ensures
      r matches Some(back) ==> back == new,
  {
    proof { use_type_invariant(self); }
    let tracked inv = self.inv.borrow().borrow(here);
    let is_closed;
    open_local_invariant!(inv => woken => { is_closed = *self.closed.borrow(Tracked(&woken.closed)); });
    if is_closed {
      return Some(new);
    }
    let (ptr, Tracked(task), Tracked(owner), Tracked(newcomer), Tracked(fresh)) = new.into_parts();
    let tracked mut fresh = fresh;
    let tracked mut newcomer = newcomer;
    open_local_invariant!(inv => woken => {
      let ghost old_woken = woken;
      let ghost k = inv.constant();
      let ghost r = ptr@.addr as nat;
      let ghost id = task.header().id@;
      let ghost queue = woken.joins().queue();
      proof {
        if exists |i: int| 0 <= i < queue.len() && (#[trigger] queue[i]).addr == r {
          let i = choose |i: int| 0 <= i < queue.len() && (#[trigger] queue[i]).addr == r;
          WokenInv::lemma_entry_of(&woken, k, &task, ptr, i);
          match &woken.entries.tracked_borrow(r).claim {
            Claim::Woken { ticket, .. } => { task.shared.sm.newcomer_has_no_ticket(ticket.value(), ticket, &newcomer); },
            Claim::New { newcomer: other, .. } => { newcomer.unique(other); },
          }
          assert(false);
        }
        if exists |i: int| 0 <= i < queue.len() && (#[trigger] queue[i]).spawned && queue[i].id == id {
          let i = choose |i: int| 0 <= i < queue.len() && (#[trigger] queue[i]).spawned && queue[i].id == id;
          assert(woken.entry_ok(k, i));
          match &woken.entries.tracked_borrow(queue[i].addr).claim {
            Claim::New { id, .. } => {
              match id {
                NewId::Fresh(other) => { fresh.unique(other); },
                NewId::Waiting(other) => { self.ids.borrow().lemma_fresh_is_not_waiting(&fresh, other); },
              }
            },
            Claim::Woken { .. } => { },
          }
          assert(false);
        }
      }
      self.cell.borrow_mut(Tracked(&mut woken.perm)).push_back(TaskPtr { ptr });
      proof {
        let tracked entry = QueueEntry { task, claim: Claim::New { owner, newcomer, id: NewId::Fresh(fresh) } };
        let ghost joined = Entry { addr: r, id, spawned: true };
        let ghost e = entry;
        woken.entries.tracked_insert(r, entry);
        woken.sm.taken_is_bounded(&woken.now, &woken.n_seen);
        woken.sm.join(joined, &mut woken.now);
        WokenInv::lemma_pushed(k, old_woken, woken, ptr, e);
      }
    });
    None
  }

  /// The invariant of the queue that the task at `ptr` belongs to.
  #[inline(always)]
  pub(super) fn inv_of(ptr: *mut TaskHeader, Tracked(task): Tracked<&RefToken>)
    -> (r: Tracked<OwnerThreadOnly<CtxIds, Woken, WokenInv>>)
    requires
      task.wf(ptr),
    ensures
      r@.constant() == task.header().ctx.ids(),
      r@.thread() == task.header().ctx.thread(),
      r@.namespace() == 2,
    opens_invariants none
    no_unwind
  {
    let queue = ptr_ref(ptr, Tracked(task.header_perm())).ctx.local();
    proof { use_type_invariant(queue); }
    Tracked(queue.inv.borrow().dup())
  }

  /// Puts a task at the back of the queue, which lists its ticket already.
  #[inline(always)]
  pub(super) fn push(
    ptr: *mut TaskHeader,
    Tracked(entry): Tracked<WokenEntry>,
    Tracked(woken): Tracked<&mut Woken>,
    Ghost(k): Ghost<CtxIds>,
    Ghost(before): Ghost<Woken>,
  )
    requires
      entry.listed(ptr),
      k == entry.task.header().ctx.ids(),
      old(woken).lists_more(k, before, ptr@.addr as nat),
    ensures
      WokenInv::inv(k, *final(woken)),
      final(woken).sm == before.sm,
      final(woken).joins() == before.joins().push(
        Entry { addr: ptr@.addr as nat, id: entry.task.header().id@, spawned: false }),
    opens_invariants none
    no_unwind
  {
    let ghost r = ptr@.addr as nat;
    let ghost joined = Entry { addr: r, id: entry.task.header().id@, spawned: false };
    proof {
      let tracked WokenEntry { task, ticket, member } = entry;
      woken.entries.tracked_insert(r, QueueEntry { task, claim: Claim::Woken { ticket, member } });
      woken.sm.taken_is_bounded(&woken.now, &woken.n_seen);
      woken.sm.join(joined, &mut woken.now);
    }
    let header = ptr_ref(ptr, Tracked(woken.entries.tracked_borrow(r).task.header_perm()));
    let queue = header.ctx.local();
    proof { use_type_invariant(queue); }
    queue.cell.borrow_mut(Tracked(&mut woken.perm)).push_back(TaskPtr { ptr });
    proof { WokenInv::lemma_pushed(k, before, *woken, ptr, woken.entries[r]); }
  }

  /// `push` for the executor, which sees that the task comes last. `turn` listed the ticket.
  pub(super) fn push_seen(
    ptr: *mut TaskHeader,
    Tracked(task): Tracked<RefToken>,
    Tracked(ticket): Tracked<TaskSm::ticket>,
    Tracked(member): Tracked<GhostSingleton<nat>>,
    Tracked(turn): Tracked<&mut TaskSet>,
    live: &LiveTasks,
    Tracked(seen): Tracked<&mut QueueSm::seen>,
    Tracked(ids): Tracked<&mut IdLog>,
  )
    requires
      task.wf(ptr) && task.accepted is Some,
      ticket.instance_id() == task.token.instance_id(),
      ticket.value() == Some(Place::Listed(old(turn).id())),
      member.id() == live.ids().members && member@ == ptr@.addr,
      live.wf(),
      live.ids() == task.header().ctx.ids(),
      old(ids).id() == live.ids().tasks,
      old(seen).instance_id() == live.ids().local.sm,
    ensures
      final(turn).id() == old(turn).id(),
      final(turn)@ == old(turn)@.remove(ptr@.addr as nat),
      final(seen).instance_id() == old(seen).instance_id(),
      seen_ok(live, live.ids(), *old(seen), *old(ids), final(seen).value(), *final(ids)),
      final(seen).value().since(old(seen).value()).len() > 0,
      final(seen).value().history.last()
        == (Entry { addr: ptr@.addr as nat, id: task.header().id@, spawned: false }),
  {
    let tracked shared = task.shared.dup();
    assert(shared.wf(task.token.element()));
    let Tracked(queue) = Self::inv_of(ptr, Tracked(&task));
    let tracked inv = queue.borrow(live.here());
    open_local_invariant!(inv => woken => {
      proof { woken.sm.extends_seen(&woken.now, seen, &woken.n_seen); }
      let ghost before = woken;
      let tracked mut entry = None;
      open_atomic_invariant!(shared.bits.borrow() => bits => {
        proof {
          shared.sm.ticket_means_woken(ticket.value(), &bits.state, &ticket, &bits.holder);
          let tracked ticket = bits.leave(task.bits_key(), &shared.sm, ticket, turn);
          let tracked ticket = woken.list(inv.constant(), &mut bits, &task, ptr, ticket);
          entry = Some(WokenEntry { task, ticket, member });
        }
      });
      Self::push(ptr, Tracked(entry.tracked_unwrap()), Tracked(&mut woken), Ghost(inv.constant()), Ghost(before));
      proof {
        woken.sm.extends_seen(&woken.now, seen, &woken.n_seen);
        WokenInv::look(live, inv.constant(), &mut woken, seen, ids);
      }
    });
  }

  /// No new task joins from now on.
  fn close(&self, Tracked(here): Tracked<&IsThread>)
    requires
      here@ == self.key().thread,
  {
    proof { use_type_invariant(self); }
    let tracked inv = self.inv.borrow().borrow(here);
    open_local_invariant!(inv => woken => {
      let ghost open = woken;
      self.closed.write(Tracked(&mut woken.closed), true);
      proof { WokenInv::lemma_same(inv.constant(), open, woken); }
    });
  }

  /// Closes and empties the queue of an executor that goes away. Its tasks are cancelled and
  /// leave `live`; new ones come back, for the caller to drop. Frees the queue's memory too,
  /// which a `PCell` does not.
  pub fn shut_down(
    &self,
    Tracked(here): Tracked<&IsThread>,
    Tracked(seen): Tracked<&mut QueueSm::seen>,
    Tracked(live): Tracked<&mut TaskSet>,
    Tracked(members): Tracked<&mut TaskSet>,
    new: &mut Vec<LiveTask>,
  )
    requires
      here@ == self.key().thread,
      old(seen).instance_id() == self.key().local.sm,
      old(live).id() == self.key().live,
      old(members).id() == self.key().members,
    ensures
      final(live).id() == old(live).id(),
      final(members).id() == old(members).id(),
  {
    proof { use_type_invariant(self); }
    self.close(Tracked(here));
    for _ in 0..self.len(Tracked(here))
      invariant
        self.wf(),
        here@ == self.key().thread,
        live.id() == self.key().live,
        live.id() == old(live).id(),
        members.id() == self.key().members,
        members.id() == old(members).id(),
        seen.instance_id() == self.key().local.sm,
    {
      let tracked inv = self.inv.borrow().borrow(here);
      let tracked mut dropped = None;
      let tracked mut owner = None;
      let popped;
      let mut is_new = false;
      open_local_invariant!(inv => woken => {
        let ghost old_woken = woken;
        popped = self.cell.borrow_mut(Tracked(&mut woken.perm)).pop_front();
        if let Some(TaskPtr { ptr }) = popped {
          let ghost r = ptr@.addr as nat;
          assert(old_woken.entry_ok(inv.constant(), 0));
          assert(old_woken.queue()[0] == ptr);
          let tracked QueueEntry { task, claim } = woken.entries.tracked_remove(r);
          let tracked shared = task.shared.dup();
          let ghost k = TaskShared::bits_key(task.token.element(), shared.sm.id());
          assert(shared.wf(task.token.element()));
          let header = ptr_ref(ptr, Tracked(task.header_perm()));
          let bits;
          open_atomic_invariant!(shared.bits.borrow() => local => {
            // Nobody else changes the state: the task is queued or new, and a wake adds nothing.
            bits = header.bits.swap(Tracked(&mut local.perm), DONE);
            proof {
              match claim {
                Claim::Woken { ticket, member } => {
                  shared.sm.ticket_means_woken(ticket.value(), &local.state, &ticket, &local.holder);
                  live.delete_singleton(local.live.tracked_take());
                  members.delete_singleton(member);
                  let tracked ticket = local.leave(k, &shared.sm, ticket, &mut woken.set);
                  shared.sm.use_up_ticket(TaskState::Done, &mut local.state, ticket, &mut local.holder);
                },
                Claim::New { owner: o, newcomer, id: _ } => {
                  shared.sm.newcomer_is_new(&local.state, &newcomer);
                  let _ = shared.sm.turn_away(TaskState::Done, &mut local.state, newcomer);
                  owner = Some(o);
                },
              }
            }
          });
          is_new = bits == NEW;
          proof {
            woken.sm.taken_is_bounded(&woken.now, &woken.n_seen);
            woken.now.value().lemma_pop();
            woken.sm.take_first(&mut woken.now, seen, &mut woken.n_seen);
            WokenInv::lemma_popped(inv.constant(), old_woken, woken);
            dropped = Some(task);
          }
        }
      });
      if let Some(TaskPtr { ptr }) = popped {
        if is_new {
          new.push(LiveTask::new(ptr, Tracked(owner.tracked_unwrap())));
        }
        drop_ref(ptr, Tracked(dropped.tracked_unwrap()));
      }
    }
    self.free_memory(Tracked(here));
  }

  fn free_memory(&self, Tracked(here): Tracked<&IsThread>)
    requires
      here@ == self.key().thread,
  {
    proof { use_type_invariant(self); }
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
