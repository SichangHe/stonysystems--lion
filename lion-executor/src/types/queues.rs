//! The queue of one executor, in polling order: a mutex around a `VecDeque`. It lies in the `WakeCtx`,
//! so that any thread can add a task: a new one, or one that it wakes.
//!
//! The same lock guards the live task list, and the flags of the tasks in it. Every task in the queue is in that
//! list, too, whose reference keeps it. So the queue has only pointers. While a task is polled, the worker has
//! the list's reference (`Turn`), and the list only the task's flags and index.
//!
//! No waker, destructor or future runs while the lock is held.
//!
//! TODO: slow: each turn takes the lock once, and each wake and each new task once, two atomic
//! changes each time, also if the worker is alone. A thread that is stopped while it has the lock
//! holds up all others. The worst case measured: beside one thread that wakes tasks without pause, 10 busy
//! tasks get 4.8 instead of 21.9 million polls per second. Better: a slot for the next task that
//! only the worker uses, or the worker takes all entries at once, but then other workers could not
//! easily steal them. For a lock that is proven instead of trusted, see branch
//! `own-lock`.

use vstd::cell::pcell::{self, PCell};
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
use vstd::open_atomic_invariant;
use vstd::prelude::*;
use vstd::raw_ptr::ptr_ref;
use vstd::resource::Loc;
use vstd::tokens::{ElementToken, InstanceId, KeyValueToken, SetToken, UniqueElementToken, UniqueValueToken, ValueToken};
use lion_executor_spec::events::{How, Joined, QueueEvent};
use super::task::{Finished, LiveTask, NewTask, Newcomer, OwnerToken, TaskRef, Turn};
use super::task_raw::{Polled, TaskHeader};
use super::task_state::*;
use super::ids::{IdLog, IdSm, IdSource};
use super::queue_state::*;
use super::receipts::{LogKey, Receipt};
use super::{TID, WorkerId};
use super::waker::CtxIds;
use crate::collections::{Held, Mutex};
use std::collections::VecDeque;
#[cfg(verus_keep_ghost)]
use lion_executor_spec::fifo_queue::queue_after;

mod steal;
pub mod trial;
pub use steal::Loot;

verus! {

pub ghost struct QueueIds {
  pub tasks: CellId,
  pub queue: CellId,
  /// Whether the executor went away.
  pub closed: CellId,
  /// The set of the live tasks.
  pub names: Loc,
  pub sm: InstanceId,
}

/// What the executor owns to go with its `WakeCtx`.
pub tracked struct ExecutorTokens {
  /// Without this, nobody takes a task out of the queue.
  pub tracked seen: QueueSm::seen,
  pub tracked sleep: SleepToken,
  pub tracked ids: IdLog,
}

impl ExecutorTokens {
  pub open spec fn wf(self, ids: CtxIds) -> bool {
    &&& self.seen.instance_id() == ids.queue.sm && self.seen.value() == Seen::empty()
    &&& self.sleep.id() == ids.queue.sm && self.sleep@ == (Sleep { stage: SleepStage::Awake, n_over: 0 })
    &&& self.ids.id() == ids.tasks && self.ids@ == Set::<TID>::empty() && self.ids.finished() == Set::<TID>::empty()
  }
}

/// What the lock guards of one live task.
pub tracked struct Listed {
  /// Names the task, and nothing else ever.
  pub ghost header: HeaderPerm,
  pub tracked shared: TaskShared,
  pub tracked accepted: TaskSm::accepted,
  pub tracked named: TaskSm::named,
  /// As `cell` says.
  pub tracked flags: TaskSm::flags,
  pub tracked place: TaskSm::place,
  pub tracked cell: pcell::PointsTo<Flags>,
  pub tracked index: pcell::PointsTo<usize>,
  /// No other task has its ID.
  pub tracked owned: IdSm::owned,
  /// The list's reference and the right to the future. The worker has it during a poll.
  pub tracked own: Option<OwnerToken>,
}

impl Listed {
  pub open spec fn wf(self, k: CtxIds, id: TID) -> bool {
    self.is_with(k, id, false)
  }

  /// The task is with worker `k`: in its list, or, if it is `moving`, on its way there.
  pub open spec fn is_with(self, k: CtxIds, id: TID, moving: bool) -> bool {
    let (h, sm) = (self.header.value(), self.header.value().ticket_issuer@);
    &&& h.id@ == id && h.ctx.ids().of(k.worker) == Some(k)
    &&& self.shared.wf(self.header)
    &&& self.accepted.instance_id() == sm && !self.accepted.value()
    &&& self.named.instance_id() == sm && self.named.value() == self.header
    &&& self.flags.instance_id() == sm && self.flags.value() == *self.cell.value()
    &&& self.place.instance_id() == sm && self.place.value().owner == k.worker && self.place.value().moving == moving
    &&& self.cell.id() == h.flags.id()
    &&& self.index.id() == h.live_idx.id()
    &&& self.owned.instance_id() == k.tasks && self.owned.element() == id
    &&& self.own is None <==> self.flags.value().runs()
    &&& self.own matches Some(own) ==> own.owner.value() == self.header && own.wf(self.header.ptr()) && own.future.pollable()
  }
}

#[derive(Clone, Copy)]
pub struct TaskPtr {
  pub ptr: *mut TaskHeader,
}

impl View for TaskPtr {
  type V = TaskPtr;

  open spec fn view(&self) -> TaskPtr {
    *self
  }
}

/// All that the lock guards.
pub tracked struct Guarded {
  pub tracked tasks: pcell::PointsTo<Vec<TaskPtr>>,
  pub tracked ptrs: pcell::PointsTo<VecDeque<TaskPtr>>,
  pub tracked closed: pcell::PointsTo<bool>,
  /// The live tasks, for those who have only a task and want to know that it is here.
  pub tracked names: TaskSet,
  pub tracked entries: Map<TID, Listed>,
  /// The IDs of `tasks`.
  pub ghost list: Seq<TID>,
  pub tracked sm: QueueSm::Instance,
  pub tracked queue: QueueSm::queue,
  pub tracked live: QueueSm::live,
  /// What the executor's log does not say yet.
  pub tracked news: QueueSm::news,
  /// For the new tasks among them, to name them there.
  pub tracked fresh: SetToken<TID, IdSm::fresh>,
  pub tracked polling: QueueSm::polling,
  /// Here once the queue is closed. So whoever has it otherwise knows that it is open.
  pub tracked seen: Option<QueueSm::seen>,
}

impl Guarded {
  /// What waits in the queue, first to last.
  pub open spec fn contents(self) -> Seq<TID> {
    self.queue.value()
  }

  pub open spec fn tokens_ok(self, k: CtxIds) -> bool {
    &&& self.tasks.id() == k.queue.tasks && self.ptrs.id() == k.queue.queue && self.closed.id() == k.queue.closed
    &&& self.names.id() == k.queue.names
    &&& self.sm.id() == k.queue.sm
    &&& self.queue.instance_id() == k.queue.sm && self.live.instance_id() == k.queue.sm
    &&& self.news.instance_id() == k.queue.sm && self.fresh.instance_id() == k.tasks
    &&& self.polling.instance_id() == k.queue.sm
    &&& *self.closed.value() ==> {
      &&& self.entries.dom() == Set::<TID>::empty()
      &&& self.seen matches Some(seen) && seen.instance_id() == k.queue.sm
    }
  }

  /// The list has exactly the tasks of `entries`, each at its index.
  pub open spec fn list_ok(self) -> bool {
    let tasks = self.tasks.value()@;
    &&& tasks.len() == self.list.len()
    &&& forall |i: int| 0 <= i < tasks.len() ==> {
      let id = #[trigger] self.list[i];
      &&& self.entries.contains_key(id)
      &&& *self.entries[id].index.value() == i
      &&& self.entries[id].header.ptr() == tasks[i].ptr
    }
    &&& forall |id: TID| #[trigger] self.entries.contains_key(id) ==>
          *self.entries[id].index.value() < tasks.len() && self.list[*self.entries[id].index.value() as int] == id
  }

  /// The task's part of the invariant. `out`: this task
  /// says that it is in the queue, and is about to join it.
  pub open spec fn entry_ok(self, k: CtxIds, id: TID, out: Option<Joined>) -> bool {
    let e = self.entries[id];
    &&& e.wf(k, id)
    &&& self.names@.contains(e.header)
    &&& e.flags.value().runs() <==> self.polling.value() == Some(e.header)
    &&& if out matches Some(j) && j.id == id {
      e.flags.value() is Queued && !self.contents().contains(id)
    } else {
      e.flags.value() is Queued <==> self.contents().contains(id)
    }
  }

  pub open spec fn entries_ok(self, k: CtxIds, out: Option<Joined>) -> bool {
    &&& forall |id: TID| #[trigger] self.entries.contains_key(id) ==> self.entry_ok(k, id, out)
    &&& forall |h: HeaderPerm| #[trigger] self.names@.contains(h) ==>
          self.entries.contains_key(h.value().id@) && self.entries[h.value().id@].header == h
    &&& self.polling.value() matches Some(h) ==>
          self.entries.contains_key(h.value().id@) && self.entries[h.value().id@].header == h
  }

  pub open spec fn queue_ok(self) -> bool {
    let (ptrs, queue) = (self.ptrs.value()@, self.contents());
    &&& ptrs.len() == queue.len()
    &&& forall |i: int| 0 <= i < queue.len() ==> {
      let id = #[trigger] queue[i];
      &&& self.entries.contains_key(id)
      &&& self.entries[id].header.ptr() == ptrs[i].ptr
    }
    &&& queue.no_duplicates()
  }

  /// The ghost state knows the same tasks. A new one is not in it before it joins.
  pub open spec fn state_ok(self, out: Option<Joined>) -> bool {
    &&& self.live.value() == match out {
      Some(Joined { id, how: How::Spawned }) => self.entries.dom().remove(id),
      _ => self.entries.dom(),
    }
    &&& forall |id: TID| #[trigger] self.fresh.set().contains(id) <==> spawned_in(self.news.value(), id)
  }

  /// Apart from its index, which changes when another task leaves the list.
  pub open spec fn same_entry(self, old: Guarded, id: TID) -> bool {
    let (e, e0) = (self.entries[id], old.entries[id]);
    e == (Listed { index: e.index, ..e0 }) && e.index.id() == e0.index.id()
  }

  pub open spec fn ok(self, k: CtxIds, out: Option<Joined>) -> bool {
    self.tokens_ok(k) && self.list_ok() && self.entries_ok(k, out) && self.queue_ok() && self.state_ok(out)
  }
}

pub struct GuardedInv;

impl InvariantPredicate<CtxIds, Guarded> for GuardedInv {
  open spec fn inv(k: CtxIds, v: Guarded) -> bool {
    v.ok(k, None)
  }
}

/// The new tasks among `news` are in `ids` too.
pub open spec fn logs_new(old: IdLog, ids: IdLog, news: Seq<QueueEvent>) -> bool {
  &&& ids.id() == old.id() && ids.finished() == old.finished()
  &&& forall |id: TID| #[trigger] ids@.contains(id) <==> old@.contains(id) || spawned_in(news, id)
  &&& forall |id: TID| #[trigger] spawned_in(news, id) ==> !old@.contains(id)
}

/// All in the queue are unfinished, and none is there twice.
pub open spec fn all_live(queue: Seq<TID>, live: Set<TID>) -> bool {
  &&& forall |i: int| 0 <= i < queue.len() ==> live.contains(#[trigger] queue[i])
  &&& queue.no_duplicates()
}

/// After a look the executor knows the whole queue, and its log may name what is new.
pub open spec fn looked(old_seen: Seen, old_ids: IdLog, seen: Seen, ids: IdLog) -> bool {
  &&& seen.extends(old_seen)
  &&& all_live(seen.queue, seen.live)
  &&& seen.live.disjoint(ids.finished())
  &&& logs_new(old_ids, ids, seen.news(old_seen))
}

impl Guarded {
  /// The executor has just looked, and names the new tasks to its log. `before`: as it was before the look.
  proof fn name_new(tracked &mut self, k: CtxIds, tracked ids: &mut IdLog, before: Guarded)
    requires
      GuardedInv::inv(k, before),
      *old(self) == (Guarded { news: old(self).news, ..before }),
      old(self).news.instance_id() == before.news.instance_id() && old(self).news.value().len() == 0,
      old(ids).id() == k.tasks,
    ensures
      GuardedInv::inv(k, *final(self)),
      *final(self) == (Guarded { fresh: final(self).fresh, ..*old(self) }),
      logs_new(*old(ids), *final(ids), before.news.value()),
      all_live(final(self).contents(), final(self).live.value()),
      final(self).live.value().disjoint(final(ids).finished()),
  {
    let tracked mut fresh = SetToken::empty(k.tasks);
    vstd::modes::tracked_swap(&mut self.fresh, &mut fresh);
    ids.log_spawns(fresh);
    if exists |id: TID| self.entries.contains_key(id) && #[trigger] ids.finished().contains(id) {
      let id = choose |id: TID| self.entries.contains_key(id) && #[trigger] ids.finished().contains(id);
      assert(before.entry_ok(k, id, None));
      ids.lemma_owned(&self.entries.tracked_borrow(id).owned);
    }
    assert forall |id: TID| #[trigger] spawned_in(before.news.value(), id) implies !old(ids)@.contains(id) by {
      assert(before.fresh.set().contains(id));
    }
    assert forall |id: TID| #[trigger] self.entries.contains_key(id) implies self.entry_ok(k, id, None) by {
      assert(before.entry_ok(k, id, None));
    }
  }

  /// Only the flags of one task changed, and with them who has its reference.
  proof fn lemma_flags_changed(old: Guarded, new: Guarded, k: CtxIds, id: TID, out: Option<Joined>)
    requires
      old.ok(k, None),
      old.entries.contains_key(id),
      new == (Guarded { entries: old.entries.insert(id, new.entries[id]), polling: new.polling, seen: new.seen, ..old }),
      new.seen == old.seen,
      new.polling.instance_id() == old.polling.instance_id(),
      new.polling.value() == old.polling.value()
        || (old.polling.value() is None || old.polling.value() == Some(old.entries[id].header))
          && (new.polling.value() is None || new.polling.value() == Some(old.entries[id].header)),
      new.entries[id].header == old.entries[id].header,
      new.entries[id].index == old.entries[id].index,
      new.entries[id].owned == old.entries[id].owned,
      new.entry_ok(k, id, out),
      out matches Some(j) ==> j == (Joined { id, how: How::Woken }),
    ensures
      new.ok(k, out),
  {
    assert(new.entries.dom() =~= old.entries.dom());
    assert forall |id2: TID| #[trigger] new.entries.contains_key(id2) implies new.entry_ok(k, id2, out) by {
      assert(old.entries.contains_key(id2));
      assert(old.entry_ok(k, id2, None));
      assert(old.entry_ok(k, id, None));
    }
    assert(new.list_ok()) by {
      assert forall |j: int| 0 <= j < new.list.len() implies ({
        let id2 = #[trigger] new.list[j];
        &&& new.entries.contains_key(id2)
        &&& *new.entries[id2].index.value() == j
        &&& new.entries[id2].header.ptr() == new.tasks.value()@[j].ptr
      }) by { assert(old.entries.contains_key(old.list[j])); }
    }
    assert(new.queue_ok()) by {
      let queue = new.contents();
      assert forall |j: int| 0 <= j < queue.len() implies ({
        let id2 = #[trigger] queue[j];
        &&& new.entries.contains_key(id2)
        &&& new.entries[id2].header.ptr() == new.ptrs.value()@[j].ptr
      }) by { assert(old.entries.contains_key(queue[j])); }
    }
    assert forall |h: HeaderPerm| #[trigger] new.names@.contains(h) implies
      new.entries.contains_key(h.value().id@) && new.entries[h.value().id@].header == h by {
      assert(old.names@.contains(h));
    }
  }

  /// The executor still has its token, so the queue is open.
  proof fn lemma_open(tracked &self, k: CtxIds, tracked seen: &mut QueueSm::seen)
    requires
      self.tokens_ok(k),
      old(seen).instance_id() == k.queue.sm,
    ensures
      *final(seen) == *old(seen),
      !*self.closed.value(),
  {
    if *self.closed.value() { seen.unique(self.seen.tracked_borrow()); }
  }
}

/// A new, empty queue that no executor has yet.
pub struct QueueParts {
  tasks: PCell<Vec<TaskPtr>>,
  ptrs: PCell<VecDeque<TaskPtr>>,
  closed: PCell<bool>,
  tokens: Tracked<Guarded>,
  log: Tracked<QueueLog>,
}

impl QueueParts {
  pub closed spec fn ids(self) -> QueueIds {
    let t = self.tokens@;
    QueueIds {
      tasks: self.tasks.id(), queue: self.ptrs.id(), closed: self.closed.id(), names: t.names.id(), sm: t.sm.id(),
    }
  }

  /// The `IdSm` that names its tasks.
  pub closed spec fn tasks(self) -> InstanceId {
    self.tokens@.fresh.instance_id()
  }

  pub closed spec fn log_key(self) -> LogKey {
    self.log@.key()
  }

  pub closed spec fn wf(self) -> bool {
    &&& forall |k: CtxIds| k.queue == self.ids() && k.tasks == self.tasks() ==> #[trigger] GuardedInv::inv(k, self.tokens@)
    &&& self.log@.id() == self.ids().sm
  }

  /// With space for `room` tasks.
  pub fn new(ids: Ghost<InstanceId>, worker: Ghost<WorkerId>, room: usize) -> (r: (Self, Tracked<QueueSm::seen>, Tracked<SleepToken>))
    ensures
      r.0.wf(),
      r.0.tasks() == ids@,
      r.0.log_key() == (LogKey { sm: r.0.ids().sm, worker: worker@, tasks: ids@ }),
      r.1@.instance_id() == r.0.ids().sm,
      r.1@.value() == Seen::empty(),
      r.2@.id() == r.0.ids().sm,
      r.2@@ == (Sleep { stage: SleepStage::Awake, n_over: 0 }),
  {
    let (tasks, Tracked(tasks_perm)) = PCell::new(Vec::with_capacity(room));
    let (ptrs, Tracked(ptrs_perm)) = PCell::new(VecDeque::with_capacity(room));
    let (closed, Tracked(closed_perm)) = PCell::new(false);
    let tracked (names, _) = TaskSet::new(Set::empty());
    let tracked (Tracked(sm), Tracked(log), Tracked(queue), Tracked(live), Tracked(news), Tracked(polling), Tracked(seen), _, _, _, Tracked(sleep)) =
      QueueSm::Instance::initialize();
    let tracked sleep = SleepToken::new(sm.clone(), sleep);
    let tracked fresh = SetToken::empty(ids@);
    let tracked log = QueueLog::new(sm.clone(), log, LogKey { sm: sm.id(), worker: worker@, tasks: ids@ });
    let tracked tokens = Guarded {
      tasks: tasks_perm, ptrs: ptrs_perm, closed: closed_perm, names, entries: Map::tracked_empty(), list: Seq::empty(),
      sm, queue, live, news, fresh, polling, seen: None,
    };
    (QueueParts { tasks, ptrs, closed, tokens: Tracked(tokens), log: Tracked(log) }, Tracked(seen), Tracked(sleep))
  }
}

/// A cache line of its own, as other threads take the lock.
#[repr(align(64))]
pub struct WokenQueue {
  /// The number of its worker.
  worker: u16,
  lock: Mutex<CtxIds, Guarded, GuardedInv>,
  /// The live task list: all unfinished tasks, in any order. The task at index `i` has `live_idx == i`.
  /// `shut_down` must take them out: dropping this would leak them.
  tasks: PCell<Vec<TaskPtr>>,
  /// Those that wait for a poll.
  ptrs: PCell<VecDeque<TaskPtr>>,
  /// TRIAL.
  slot: trial::Slot,
  /// Set when the executor goes away. A task that joined after that would never be dropped.
  closed: PCell<bool>,
  log: Tracked<QueueLog>,
  /// Here because a `WakeCtx`, which every task has, gives access to this struct.
  ids: Tracked<IdSource>,
}

/// The queue while the caller has the lock.
pub struct Locked<'a> {
  queue: &'a WokenQueue,
  held: Held<'a, CtxIds, Guarded, GuardedInv>,
  tokens: Tracked<Guarded>,
}

/// What became of a wake.
pub enum Woken {
  /// The task was woken already, or it is polled and will be queued again after that, or it is done.
  Already(Tracked<WakeNoted>),
  /// It is in the queue now. The caller must tell the worker. The number: how many wait there now.
  Joined(Tracked<QueueSm::joined>, usize),
  /// Another worker stole the task before this thread had the lock. The word names the new owner.
  Elsewhere(u64, Tracked<TaskSm::owners>, Tracked<OneWake>),
}

impl WokenQueue {
  #[verifier::type_invariant]
  spec fn wf(self) -> bool {
    &&& self.worker as WorkerId == self.key().worker
    &&& self.tasks.id() == self.key().queue.tasks
    &&& self.ptrs.id() == self.key().queue.queue
    &&& self.closed.id() == self.key().queue.closed
    &&& self.log@.id() == self.key().queue.sm && self.log@.key() == self.key().log_key()
    &&& self.ids@.id() == self.key().tasks
  }

  /// What the log of the queue is now, for `Executor::tick`. Costs nothing at run time.
  #[inline(always)]
  pub fn note_log(&self) -> (r: Tracked<QueueSm::logged>)
    ensures r@.instance_id() == self.key().queue.sm,
  {
    proof { use_type_invariant(self); }
    let tracked log = self.log.borrow();
    let tracked mut noted = None;
    open_atomic_invariant!(log.inv() => l => {
      proof { noted = Some(log.note(&l.log)); }
    });
    Tracked(noted.tracked_unwrap())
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
    self.lock.constant()
  }

  #[inline(always)]
  pub(super) fn worker(&self) -> (r: u16)
    ensures r as WorkerId == self.key().worker,
  {
    proof { use_type_invariant(self); }
    self.worker
  }

  /// `k` says whose queue it is.
  pub fn new(k: Ghost<CtxIds>, worker: u16, parts: QueueParts, ids: Tracked<IdSource>) -> (r: Self)
    requires
      parts.wf(),
      worker as WorkerId == k@.worker,
      parts.ids() == k@.queue && parts.tasks() == k@.tasks && parts.log_key() == k@.log_key(),
      ids@.id() == k@.tasks,
    ensures
      r.key() == k@,
  {
    let QueueParts { tasks, ptrs, closed, tokens, log } = parts;
    WokenQueue { worker, lock: Mutex::new(k, tokens), tasks, ptrs, slot: trial::Slot::new(), closed, log, ids }
  }

  #[inline(always)]
  pub fn lock(&self) -> (r: Locked<'_>)
    ensures
      r.wf(),
      r.key() == self.key(),
  {
    let (held, tokens) = self.lock.lock();
    Locked { queue: self, held, tokens }
  }

  /// Makes a new task live, and puts it at the back. If the executor is gone, gives it back: dropping its future can
  /// run any code. The number: how many wait there now.
  pub fn push_new(&self, new: NewTask) -> (r: Result<(Tracked<QueueSm::joined>, usize), LiveTask>)
    requires
      new.ctx_ids().of(new.owner()) == Some(self.key()),
    ensures
      match r {
        Ok((joined, _)) => joined@.instance_id() == self.key().queue.sm,
        Err(back) => back.ticket_issuer() == new.ticket_issuer(),
      },
  {
    let mut locked = self.lock();
    if locked.is_closed() {
      locked.unlock();
      return Err(new.turn_away(None).0);
    }
    let joined = locked.push_new(new);
    let n_waiting = locked.after_push();
    locked.unlock();
    Ok((joined, n_waiting))
  }

  /// A wake of a task that was in this worker's list a moment ago, as `word` says. Puts it into the queue if it is idle. If the worker polls it, the
  /// worker does that afterwards.
  ///
  /// A woken task goes into the queue of its own worker, and no other: this asks for that worker's queue
  /// (`key`). `WakeNoted::told` takes a `Joined` of any worker of the runtime, but a task joins only a queue that has it in its list.
  pub(super) fn wake(
    &self, task: &TaskRef, word: u64, Tracked(seen): Tracked<TaskSm::owners>, Tracked(one): Tracked<OneWake>,
  ) -> (r: Woken)
    requires
      task.ctx_ids().of(self.key().worker) == Some(self.key()),
      task.has_seen(word, seen),
      place_in(word).owner == self.key().worker,
      task.accepted() && !task.is_block_on(),
    ensures
      match r {
        Woken::Already(noted) => noted@.ticket_issuer() == task.ticket_issuer(),
        Woken::Joined(joined, _) => joined@.instance_id() == self.key().queue.sm
          && joined@.value() == (Joined { id: task.id(), how: How::Woken }),
        Woken::Elsewhere(now, seen, _) => {
          &&& now & 0x6_0000 == 0 && task.has_seen(now, seen@)
          &&& place_in(word).n_steals < place_in(now).n_steals <= MAX_STEALS
          &&& task.ctx_ids().of(place_in(now).owner) is Some
        },
      },
  {
    proof { use_type_invariant(self); }
    let mut locked = self.lock();
    let header = task.header();
    let tracked token = task.token();
    let ghost h = token.token.element();
    let ghost id = h.value().id@;
    let tracked mut unused = None;
    let tracked mut noted = None;
    let tracked mut now_seen = None;
    let now;
    // Again, as the task may have ended since the caller looked, or have a new owner. While this thread has the lock, neither happens
    // to a task of this worker.
    open_atomic_invariant!(token.shared.word.borrow() => held => {
      now = header.word.load(Tracked(&held.perm));
      proof {
        let tracked accepted = token.accepted.tracked_borrow();
        token.shared.sm.accepted_is_not_new(accepted.value(), &held.word, accepted);
        if let Word::At(p) = held.word.value() {
          token.shared.sm.steals_grow(seen.key(), seen.value(), &held.word, &seen);
          if p.owner == self.key().worker && p.moving {
            noted = Some(WakeNoted::moving(&held.word, one));
          } else {
            unused = Some(one);
            now_seen = Some(token.shared.sm.see_owner(&held.word));
            if p.owner == self.key().worker { held.member.tracked_borrow().agree(&locked.tokens.borrow().names); }
          }
        } else {
          noted = Some(WakeNoted::not_live(&held.word, one));
        }
      }
    });
    if !has_place(now) {
      locked.unlock();
      return Woken::Already(Tracked(noted.tracked_unwrap()));
    }
    if owner_in(now) != self.worker {
      locked.unlock();
      return Woken::Elsewhere(now, Tracked(now_seen.tracked_unwrap()), Tracked(unused.tracked_unwrap()));
    }
    if is_moving(now) {
      // This worker stole the task and will put it into the queue, so it is polled in any case. But it must see then what this thread
      // wrote before the wake. This hold does that: the worker takes the lock after it. NO PROOF SHOWS THIS: a
      // return before the lock would verify, too.
      locked.unlock();
      return Woken::Already(Tracked(noted.tracked_unwrap()));
    }
    let ghost before = locked.tokens@;
    assert(before.entries.contains_key(id) && before.entries[id].header == h);
    assert(before.entry_ok(self.key(), id, None));
    let tracked mut e = locked.tokens.borrow_mut().entries.tracked_remove(id);
    let flags = header.flags.read(Tracked(&e.cell));
    match flags {
      Flags::Idle => header.flags.write(Tracked(&mut e.cell), Flags::Queued),
      Flags::Running => header.flags.write(Tracked(&mut e.cell), Flags::RunningWoken),
      _ => { },
    }
    proof {
      let tracked Listed { header, shared, accepted, named, flags, place, cell, index, owned, own } = e;
      let tracked (flags, n2) = wake(&shared.sm, flags, unused.tracked_unwrap());
      noted = n2;
      let tracked g = locked.tokens.borrow_mut();
      g.entries.tracked_insert(id, Listed { header, shared, accepted, named, flags, place, cell, index, owned, own });
      assert(g.entries =~= before.entries.insert(id, g.entries[id]));
      Guarded::lemma_flags_changed(
        before, *g, self.key(), id,
        if before.entries[id].flags.value() is Idle { Some(Joined { id, how: How::Woken }) } else { None });
    }
    if let Flags::Idle = flags {
      let joined = locked.push(TaskPtr { ptr: task.raw() }, Ghost(Joined { id, how: How::Woken }), Tracked(None));
      let n_waiting = locked.after_push();
      locked.unlock();
      Woken::Joined(joined, n_waiting)
    } else {
      locked.unlock();
      Woken::Already(Tracked(noted.tracked_unwrap()))
    }
  }

  /// For an executor that goes away: takes out all tasks, for the caller to drop, and closes the queue. Nothing can queue
  /// a task from now on. Frees the memory of queue and list too, which a `PCell` does not.
  pub fn shut_down(&self, Tracked(seen): Tracked<&mut QueueSm::seen>) -> Vec<LiveTask>
    requires
      old(seen).instance_id() == self.key().queue.sm,
      old(seen).value().polling is None,
  {
    crate::tls::no_worker_here();
    let mut locked = self.lock();
    // The caller drops the futures, and this function the memory, once the lock is free.
    let (tasks, _list, _queue) = locked.close(Tracked(seen));
    locked.unlock();
    tasks
  }
}

impl Locked<'_> {
  closed spec fn ok(self, out: Option<Joined>) -> bool {
    &&& self.held.constant() == self.queue.key()
    &&& self.tokens@.ok(self.queue.key(), out)
  }

  pub closed spec fn wf(self) -> bool {
    self.ok(None)
  }

  pub closed spec fn key(self) -> CtxIds {
    self.queue.key()
  }

  /// What waits in the queue.
  pub closed spec fn contents(self) -> Seq<TID> {
    self.tokens@.contents()
  }

  /// The executor has looked since the thread took the lock.
  pub closed spec fn is_seen(self) -> bool {
    self.tokens@.news.value().len() == 0
  }

  pub closed spec fn closed(self) -> bool {
    *self.tokens@.closed.value()
  }

  #[inline(always)]
  pub fn unlock(self)
    requires self.wf(),
  {
    let Locked { queue: _, held, tokens } = self;
    held.unlock(tokens);
  }

  #[inline(always)]
  pub fn len(&self) -> (r: usize)
    requires self.wf(),
    ensures r == self.contents().len(),
  {
    proof { use_type_invariant(self.queue); }
    self.queue.ptrs.borrow(Tracked(&self.tokens.borrow().ptrs)).len()
  }

  #[inline(always)]
  fn is_closed(&self) -> (r: bool)
    requires self.wf(),
    ensures r == self.closed(),
  {
    proof { use_type_invariant(self.queue); }
    *self.queue.closed.borrow(Tracked(&self.tokens.borrow().closed))
  }

  /// The executor sees all that is in the queue and its log, and names it to its own log. Costs
  /// nothing at run time.
  #[inline(always)]
  pub fn look(&mut self, Tracked(seen): Tracked<&mut QueueSm::seen>, Tracked(ids): Tracked<&mut IdLog>)
    requires
      old(self).wf(),
      old(ids).id() == old(self).key().tasks,
      old(seen).instance_id() == old(self).key().queue.sm,
    ensures
      final(self).wf(),
      final(self).key() == old(self).key(),
      final(self).contents() == old(self).contents(),
      final(seen).instance_id() == old(seen).instance_id(),
      final(seen).value().queue == final(self).contents() && final(self).is_seen(),
      looked(old(seen).value(), *old(ids), final(seen).value(), *final(ids)),
  {
    proof { use_type_invariant(self.queue); }
    let tracked log = self.queue.log.borrow();
    let ghost k = self.queue.key();
    open_atomic_invariant!(log.inv() => log => {
      proof {
        let tracked g = self.tokens.borrow_mut();
        let before = *g;
        g.sm.now_extends_seen(&log.log, &g.queue, &g.live, &g.news, seen);
        g.sm.look(&log.log, &g.queue, &g.live, &mut g.news, seen);
        g.name_new(k, ids, before);
      }
    });
  }

  /// `len` for the look before a sleep, once the worker has said that it will sleep. A task that joins
  /// after it ends the sleep.
  #[inline(always)]
  pub fn len_before_sleep(&self, Tracked(sleep): Tracked<&mut SleepToken>) -> (r: usize)
    requires
      self.wf(),
      old(sleep).id() == self.key().queue.sm,
      old(sleep)@.stage is AboutToSleep,
    ensures
      r == self.contents().len(),
      final(sleep).id() == old(sleep).id(),
      final(sleep)@ == (Sleep {
        stage: SleepStage::AboutToSleep { queue_empty: r == 0, block_on_quiet: old(sleep)@.stage->block_on_quiet },
        ..old(sleep)@
      }),
  {
    proof {
      use_type_invariant(self.queue);
      sleep.look(&self.tokens.borrow().queue);
    }
    self.len()
  }

  /// `look` at the end of a sleep: sees all that came until now, so also what was in the log earlier.
  #[inline(always)]
  pub fn look_after_sleep(
    &mut self,
    Tracked(seen): Tracked<&mut QueueSm::seen>,
    Tracked(ids): Tracked<&mut IdLog>,
    Tracked(sleep): Tracked<&mut SleepToken>,
    Tracked(earlier): Tracked<&QueueSm::logged>,
  )
    requires
      old(self).wf(),
      old(ids).id() == old(self).key().tasks,
      old(seen).instance_id() == old(self).key().queue.sm,
      old(sleep).id() == old(self).key().queue.sm,
      old(sleep)@.stage is Asleep,
      earlier.instance_id() == old(self).key().queue.sm,
    ensures
      final(self).wf(),
      final(self).key() == old(self).key(),
      final(self).contents() == old(self).contents(),
      final(seen).instance_id() == old(seen).instance_id(),
      final(seen).value().queue == final(self).contents() && final(self).is_seen(),
      looked(old(seen).value(), *old(ids), final(seen).value(), *final(ids)),
      final(sleep).id() == old(sleep).id(),
      final(sleep)@ == (Sleep { stage: SleepStage::Awake, n_over: old(sleep)@.n_over + 1 }),
      earlier.element().is_prefix_of(final(seen).value().log),
  {
    proof { use_type_invariant(self.queue); }
    let tracked log = self.queue.log.borrow();
    let ghost k = self.queue.key();
    open_atomic_invariant!(log.inv() => log => {
      proof {
        let tracked g = self.tokens.borrow_mut();
        let before = *g;
        g.sm.grew_since(earlier.element(), &log.log, earlier);
        g.sm.now_extends_seen(&log.log, &g.queue, &g.live, &g.news, seen);
        sleep.wake_up(&log.log, &g.queue, &g.live, &mut g.news, seen);
        g.name_new(k, ids, before);
      }
    });
  }

  /// Takes out the first task for a poll. The executor has just looked, and has ended its last poll.
  pub fn pop_front(&mut self, Tracked(seen): Tracked<&mut QueueSm::seen>) -> (r: Option<Turn>)
    requires
      old(self).wf() && old(self).is_seen(),
      old(seen).instance_id() == old(self).key().queue.sm,
      old(seen).value().polling is None,
    ensures
      final(self).wf(),
      final(self).key() == old(self).key(),
      final(seen).instance_id() == old(seen).instance_id(),
      match r {
        Some(turn) => {
          let queue = old(seen).value().queue;
          &&& queue.len() > 0 && queue[0] == turn.id()
          &&& turn.wf() && turn.pollable()
          &&& final(seen).value() == (Seen {
            queue: queue.drop_first(), polling: Some(turn.header()), ..old(seen).value()
          })
        },
        None => old(seen).value().queue.len() == 0 && final(seen).value() == (Seen { found_empty: true, ..old(seen).value() }),
      },
  {
    proof { use_type_invariant(self.queue); }
    let ghost k = self.queue.key();
    proof {
      let tracked g = self.tokens.borrow_mut();
      g.lemma_open(k, seen);
      g.sm.all_is_seen(&g.queue, &g.live, &g.news, seen);
      g.sm.polling_is_seen(&g.polling, seen);
    }
    let ghost old_g = self.tokens@;
    self.before_pop();
    let Some(TaskPtr { ptr }) = self.queue.ptrs.borrow_mut(Tracked(&mut self.tokens.borrow_mut().ptrs)).pop_front() else {
      proof {
        let tracked g = self.tokens.borrow_mut();
        g.sm.find_empty(&g.queue, &g.news, seen);
      }
      return None;
    };
    let ghost queue0 = old_g.contents();
    let ghost id = queue0[0];
    assert(old_g.entries.contains_key(id));
    assert(old_g.entry_ok(k, id, None));
    let tracked mut e = self.tokens.borrow_mut().entries.tracked_remove(id);
    let tracked mut own = e.own.tracked_take();
    {
      let header = ptr_ref(ptr, Tracked(own.header_perm()));
      header.flags.write(Tracked(&mut e.cell), Flags::Running);
    }
    let tracked accepted = e.accepted.clone();
    proof {
      let tracked Listed { header, shared, accepted, named, flags, place, cell, index, owned, own: _ } = e;
      let tracked flags = shared.sm.start_poll(flags, &place, &mut own.turn);
      let tracked g = self.tokens.borrow_mut();
      g.sm.take_first(header, &mut g.queue, &g.news, &mut g.polling, seen);
      g.entries.tracked_insert(id, Listed { header, shared, accepted, named, flags, place, cell, index, owned, own: None });
      assert(g.entries =~= old_g.entries.insert(id, g.entries[id]));
      Guarded::lemma_popped(k, old_g, *g);
    }
    Some(Turn { ptr, token: Tracked(own), accepted: Tracked(accepted) })
  }
}

/// The first is gone, and only that.
pub proof fn lemma_first_removed(q: Seq<TID>)
  requires q.len() > 0 && q.no_duplicates(),
  ensures
    q.drop_first().no_duplicates(),
    forall |id: TID| #[trigger] q.drop_first().contains(id) <==> q.contains(id) && id != q[0],
{
  let q1 = q.drop_first();
  assert forall |id: TID| #[trigger] q1.contains(id) <==> q.contains(id) && id != q[0] by {
    if q1.contains(id) {
      let i = choose |i: int| 0 <= i < q1.len() && q1[i] == id;
      assert(q[i + 1] == id);
    }
    if q.contains(id) && id != q[0] {
      let i = choose |i: int| 0 <= i < q.len() && q[i] == id;
      assert(q1[i - 1] == id);
    }
  }
}

impl Guarded {
  /// The first task, which the executor has seen, leaves the queue for a poll.
  proof fn lemma_popped(k: CtxIds, old: Guarded, new: Guarded)
    requires
      GuardedInv::inv(k, old),
      old.contents().len() > 0,
      old.polling.value() is None,
      ({
        let id = old.contents()[0];
        let e = new.entries[id];
        &&& new == (Guarded {
          ptrs: new.ptrs, entries: old.entries.insert(id, e), queue: new.queue, polling: new.polling, ..old
        })
        &&& e.wf(k, id) && e.flags.value() is Running
        &&& e.header == old.entries[id].header && e.index == old.entries[id].index && e.owned == old.entries[id].owned
        &&& new.polling.value() == Some(e.header)
      }),
      new.ptrs.id() == old.ptrs.id(),
      new.ptrs.value()@ == old.ptrs.value()@.subrange(1, old.ptrs.value()@.len() as int),
      new.queue.instance_id() == old.queue.instance_id(),
      new.contents() == old.contents().drop_first(),
      new.polling.instance_id() == old.polling.instance_id(),
    ensures
      GuardedInv::inv(k, new),
  {
    let (q0, q) = (old.contents(), new.contents());
    let id = q0[0];
    assert(old.entries.contains_key(id));
    assert(old.entry_ok(k, id, None));
    assert(new.entries.dom() =~= old.entries.dom());
    assert forall |i: int| 0 <= i < q.len() implies #[trigger] q[i] == q0[i + 1] by { }
    lemma_first_removed(q0);
    assert forall |id2: TID| #[trigger] new.entries.contains_key(id2) implies new.entry_ok(k, id2, None) by {
      assert(old.entries.contains_key(id2));
      assert(old.entry_ok(k, id2, None));
    }
    assert(new.list_ok()) by {
      assert forall |j: int| 0 <= j < new.list.len() implies ({
        let id2 = #[trigger] new.list[j];
        &&& new.entries.contains_key(id2)
        &&& *new.entries[id2].index.value() == j
        &&& new.entries[id2].header.ptr() == new.tasks.value()@[j].ptr
      }) by { assert(old.entries.contains_key(old.list[j])); }
    }
    assert(new.queue_ok()) by {
      assert forall |j: int| 0 <= j < q.len() implies ({
        let id2 = #[trigger] q[j];
        &&& new.entries.contains_key(id2)
        &&& new.entries[id2].header.ptr() == new.ptrs.value()@[j].ptr
      }) by { assert(old.entries.contains_key(q0[j + 1])); }
    }
    assert forall |h: HeaderPerm| #[trigger] new.names@.contains(h) implies
      new.entries.contains_key(h.value().id@) && new.entries[h.value().id@].header == h by {
      assert(old.names@.contains(h));
    }
  }
}

impl Locked<'_> {
  /// Puts a task at the back that says already that it is in the queue. The log gets it at the same time. `fresh`: if it is
  /// new.
  #[inline(always)]
  fn push(&mut self, ptr: TaskPtr, Ghost(j): Ghost<Joined>, Tracked(fresh): Tracked<Option<IdSm::fresh>>)
    -> (r: Tracked<QueueSm::joined>)
    requires
      old(self).ok(Some(j)),
      old(self).tokens@.entries.contains_key(j.id),
      old(self).tokens@.entries[j.id].header.ptr() == ptr.ptr,
      fresh is Some <==> j.how is Spawned,
      fresh matches Some(t) ==> t.instance_id() == old(self).key().tasks && t.element() == j.id,
    ensures
      final(self).wf(),
      final(self).key() == old(self).key(),
      r@.instance_id() == old(self).key().queue.sm,
      r@.value() == j,
  {
    proof { use_type_invariant(self.queue); }
    let ghost k = self.queue.key();
    let ghost before = self.tokens@;
    assert(before.entry_ok(k, j.id, Some(j)));
    self.queue.ptrs.borrow_mut(Tracked(&mut self.tokens.borrow_mut().ptrs)).push_back(ptr);
    let tracked log = self.queue.log.borrow();
    let tracked mut joined = None;
    open_atomic_invariant!(log.inv() => events => {
      proof {
        let tracked g = self.tokens.borrow_mut();
        joined = Some(g.sm.join(j, &mut events.log, &mut g.queue, &mut g.live, &mut g.news, &g.polling));
        if let Some(fresh) = fresh { g.fresh.insert(fresh); }
      }
    });
    proof {
      let g = self.tokens@;
      let (q0, q) = (before.contents(), g.contents());
      assert forall |id: TID| #[trigger] q.contains(id) <==> q0.contains(id) || id == j.id by {
        if q0.contains(id) {
          let i = choose |i: int| 0 <= i < q0.len() && q0[i] == id;
          assert(q[i] == id);
        }
        if id == j.id { assert(q[q0.len() as int] == id); }
      }
      assert forall |id: TID| #[trigger] g.entries.contains_key(id) implies g.entry_ok(k, id, None) by {
        assert(before.entry_ok(k, id, Some(j)));
      }
      assert(g.queue_ok()) by {
        assert forall |i: int| 0 <= i < q.len() implies ({
          let id = #[trigger] q[i];
          &&& g.entries.contains_key(id)
          &&& g.entries[id].header.ptr() == g.ptrs.value()@[i].ptr
        }) by { if i < q0.len() { assert(before.entries.contains_key(q0[i])); } }
      }
      assert forall |id: TID| #[trigger] g.fresh.set().contains(id) <==> spawned_in(g.news.value(), id) by {
        spawned_one_more(before.news.value(), QueueEvent::Joined(j), id);
      }
      assert(g.live.value() =~= g.entries.dom());
    }
    Tracked(joined.tracked_unwrap())
  }

  fn push_new(&mut self, new: NewTask) -> (r: Tracked<QueueSm::joined>)
    requires
      old(self).wf(),
      !old(self).closed(),
      new.ctx_ids().of(new.owner()) == Some(old(self).key()),
    ensures
      final(self).wf(),
      final(self).key() == old(self).key(),
      r@.instance_id() == old(self).key().queue.sm,
  {
    proof { use_type_invariant(self.queue); }
    let (ptr, Tracked(own), Tracked(parts)) = new.into_parts();
    let tracked mut own = own;
    let tracked unlisted = own.unlisted.tracked_take();
    let ghost k = self.queue.key();
    let ghost h = own.owner.value();
    let ghost id = h.value().id@;
    let ghost before = self.tokens@;
    let tracked Newcomer { newcomer, owned, fresh, flags: cell, live_idx: index } = parts;
    let tracked mut newcomer = newcomer;
    let tracked mut owned = owned;
    let tracked mut index = index;
    proof {
      if before.entries.contains_key(id) {
        assert(before.entry_ok(k, id, None));
        owned.unique(&self.tokens.borrow().entries.tracked_borrow(id).owned);
      }
      if before.names@.contains(h) { assert(before.entries.contains_key(id)); }
    }
    let idx = self.queue.tasks.borrow(Tracked(&self.tokens.borrow().tasks)).len();
    self.queue.tasks.borrow_mut(Tracked(&mut self.tokens.borrow_mut().tasks)).push(TaskPtr { ptr });
    let tracked mut live = None;
    {
      let header = ptr_ref(ptr, Tracked(own.header_perm()));
      header.live_idx.write(Tracked(&mut index), idx);
      let tracked shared = &own.shared;
      // The word names this worker already.
      open_atomic_invariant!(shared.word.borrow() => held => {
        proof {
          shared.sm.newcomer_is_new(newcomer.value(), &held.word, &newcomer);
          live = Some(shared.sm.accept(h, &own.owner, &mut held.word, newcomer, unlisted));
          held.member = Some(self.tokens.borrow_mut().names.insert(h));
        }
      });
    }
    let ghost j = Joined { id, how: How::Spawned };
    proof {
      let tracked (Tracked(accepted), Tracked(named), Tracked(flags), Tracked(place)) = live.tracked_unwrap();
      let tracked g = self.tokens.borrow_mut();
      g.list = g.list.push(id);
      g.entries.tracked_insert(id, Listed {
        header: h, shared: own.shared.dup(), accepted, named, flags, place, cell, index, owned, own: Some(own),
      });
      let g = *g;
      assert forall |id2: TID| #[trigger] g.entries.contains_key(id2) implies g.entry_ok(k, id2, Some(j)) by {
        if id2 != id { assert(before.entry_ok(k, id2, None)); }
        if before.contents().contains(id) {
          let i = choose |i: int| 0 <= i < before.contents().len() && before.contents()[i] == id;
          assert(before.entries.contains_key(before.contents()[i]));
        }
        if id2 == id && before.polling.value() == Some(h) { assert(false); }
      }
      assert(g.list_ok()) by {
        assert forall |j: int| 0 <= j < g.list.len() implies ({
          let id2 = #[trigger] g.list[j];
          &&& g.entries.contains_key(id2)
          &&& *g.entries[id2].index.value() == j
          &&& g.entries[id2].header.ptr() == g.tasks.value()@[j].ptr
        }) by {
          if j < idx { assert(g.list[j] == before.list[j]); assert(before.entries.contains_key(before.list[j])); }
        }
        assert forall |id2: TID| #[trigger] g.entries.contains_key(id2) implies
          *g.entries[id2].index.value() < g.tasks.value()@.len() && g.list[*g.entries[id2].index.value() as int] == id2 by {
          if id2 != id { assert(before.entries.contains_key(id2)); }
        }
      }
      assert(g.queue_ok()) by {
        let q = g.contents();
        assert forall |j: int| 0 <= j < q.len() implies ({
          let id2 = #[trigger] q[j];
          &&& g.entries.contains_key(id2)
          &&& g.entries[id2].header.ptr() == g.ptrs.value()@[j].ptr
        }) by { assert(before.entries.contains_key(q[j])); }
      }
      assert(g.live.value() =~= g.entries.dom().remove(id));
      assert forall |h2: HeaderPerm| #[trigger] g.names@.contains(h2) implies
        g.entries.contains_key(h2.value().id@) && g.entries[h2.value().id@].header == h2 by {
        if h2 != h { assert(before.names@.contains(h2)); }
      }
    }
    self.push(TaskPtr { ptr }, Ghost(j), Tracked(Some(fresh)))
  }

  /// Ends the poll that `turn` was for. If the future finished, the task leaves the list; the caller drops the
  /// reference once the lock is free. If the task was woken meanwhile, it goes to the back of the queue. `polled` shows
  /// that there was a poll in this turn, `finished` that it was the last.
  pub fn end_poll(
    &mut self,
    turn: Turn,
    is_finished: bool,
    Tracked(polled): Tracked<Polled>,
    Tracked(finished): Tracked<Option<Finished>>,
    Tracked(seen): Tracked<&mut QueueSm::seen>,
    Tracked(ids): Tracked<&mut IdLog>,
  ) -> (r: Option<Turn>)
    requires
      old(self).wf(),
      turn.wf(),
      turn.has_receipt(polled),
      if is_finished { turn.has_finished(finished) } else { turn.pollable() },
      old(seen).instance_id() == old(self).key().queue.sm,
      old(seen).value().polling == Some(turn.header()),
      old(ids).id() == old(self).key().tasks,
    ensures
      final(self).wf(),
      final(self).key() == old(self).key(),
      final(seen).instance_id() == old(seen).instance_id(),
      final(seen).value() == (Seen {
        polling: None,
        live: if is_finished { old(seen).value().live.remove(turn.id()) } else { old(seen).value().live },
        ..old(seen).value()
      }),
      final(ids).id() == old(ids).id() && final(ids)@ == old(ids)@,
      final(ids).finished() == if is_finished { old(ids).finished().insert(turn.id()) } else { old(ids).finished() },
      r is Some <==> is_finished,
      r matches Some(t) ==> t.wf() && t.is_unlisted(),
  {
    proof { use_type_invariant(self.queue); }
    let ghost k = self.queue.key();
    let ghost before = self.tokens@;
    let ghost id = turn.id();
    let Turn { ptr, token: Tracked(own), accepted } = turn;
    let tracked mut own = own;
    proof {
      let tracked g = self.tokens.borrow_mut();
      g.sm.polling_is_seen(&g.polling, seen);
      assert(before.entries.contains_key(id));
      assert(before.entry_ok(k, id, None));
      if is_finished { g.sm.finish(&mut g.live, &mut g.polling, seen); } else { g.sm.end_poll(&mut g.polling, seen); }
    }
    if is_finished {
      let unlisted = self.remove(ptr, Tracked(&own), Ghost(before), Tracked(ids));
      proof { own.unlisted = Some(unlisted.get()); }
      return Some(Turn { ptr, token: Tracked(own), accepted });
    }
    let tracked mut e = self.tokens.borrow_mut().entries.tracked_remove(id);
    let header = ptr_ref(ptr, Tracked(own.header_perm()));
    let was_woken = match header.flags.read(Tracked(&e.cell)) { Flags::RunningWoken => true, _ => false };
    header.flags.write(Tracked(&mut e.cell), if was_woken { Flags::Queued } else { Flags::Idle });
    proof {
      let tracked Listed { header, shared, accepted, named, flags, place, cell, index, owned, own: _ } = e;
      let tracked flags = if was_woken { shared.sm.queue_again(flags) } else { shared.sm.wait_for_wake(flags) };
      let tracked g = self.tokens.borrow_mut();
      g.entries.tracked_insert(id, Listed { header, shared, accepted, named, flags, place, cell, index, owned, own: Some(own) });
      assert(g.entries =~= before.entries.insert(id, g.entries[id]));
      Guarded::lemma_flags_changed(before, *g, k, id, if was_woken { Some(Joined { id, how: How::Woken }) } else { None });
    }
    if was_woken {
      let _ = self.push(TaskPtr { ptr }, Ghost(Joined { id, how: How::Woken }), Tracked(None));
    }
    None
  }

  /// Takes the task's entry, and its place in the live task list, which the last task of the list gets.
  fn unlist(&mut self, ptr: *mut TaskHeader, Ghost(id): Ghost<TID>) -> (r: Tracked<Listed>)
    requires
      old(self).held_ok(),
      old(self).guarded().tokens_ok(old(self).key()) && old(self).guarded().list_ok(),
      forall |id2: TID| #[trigger] old(self).guarded().entries.contains_key(id2) ==> old(self).guarded().entries[id2].wf(old(self).key(), id2),
      old(self).guarded().entries.contains_key(id) && old(self).guarded().entries[id].header.ptr() == ptr,
    ensures
      final(self).held_ok() && final(self).key() == old(self).key(),
      final(self).guarded().tokens_ok(old(self).key()) && final(self).guarded().list_ok(),
      r@ == old(self).guarded().entries[id],
      final(self).guarded() == (Guarded {
        tasks: final(self).guarded().tasks, entries: final(self).guarded().entries, list: final(self).guarded().list,
        ..old(self).guarded()
      }),
      final(self).guarded().entries.dom() == old(self).guarded().entries.dom().remove(id),
      forall |id2: TID| #[trigger] final(self).guarded().entries.contains_key(id2) ==>
        final(self).guarded().same_entry(old(self).guarded(), id2),
  {
    proof { use_type_invariant(self.queue); }
    let ghost k = self.queue.key();
    let ghost before = self.tokens@;
    let tracked e = self.tokens.borrow_mut().entries.tracked_remove(id);
    let idx = {
      let header = ptr_ref(ptr, Tracked(e.shared.sm.flags_guard_header(e.header, e.flags.value(), &e.named, &e.flags)));
      header.live_idx.read(Tracked(&e.index))
    };
    let ghost last = before.list.len() - 1;
    let ghost moved_id = before.list[last];
    assert(before.entries.contains_key(before.list[last]));
    let _ = self.queue.tasks.borrow_mut(Tracked(&mut self.tokens.borrow_mut().tasks)).swap_remove(idx);
    let n = self.queue.tasks.borrow(Tracked(&self.tokens.borrow().tasks)).len();
    if idx < n {
      let TaskPtr { ptr: moved } = self.queue.tasks.borrow(Tracked(&self.tokens.borrow().tasks))[idx];
      assert(moved_id != id);
      let tracked mut e = self.tokens.borrow_mut().entries.tracked_remove(moved_id);
      {
        let header = ptr_ref(moved, Tracked(e.shared.sm.flags_guard_header(e.header, e.flags.value(), &e.named, &e.flags)));
        header.live_idx.write(Tracked(&mut e.index), idx);
      }
      proof { self.tokens.borrow_mut().entries.tracked_insert(moved_id, e); }
    }
    proof {
      let tracked g = self.tokens.borrow_mut();
      g.list = if idx < n { g.list.drop_last().update(idx as int, moved_id) } else { g.list.drop_last() };
      let g = *g;
      assert(g.entries.dom() =~= before.entries.dom().remove(id));
      assert forall |id2: TID| #[trigger] g.entries.contains_key(id2) implies g.same_entry(before, id2) by {
        assert(before.entries.contains_key(id2));
      }
      assert(g.list_ok()) by {
        assert forall |j: int| 0 <= j < g.list.len() implies ({
          let id2 = #[trigger] g.list[j];
          &&& g.entries.contains_key(id2)
          &&& *g.entries[id2].index.value() == j
          &&& g.entries[id2].header.ptr() == g.tasks.value()@[j].ptr
        }) by {
          let j0 = if j == idx { last } else { j };
          assert(g.list[j] == before.list[j0]);
          assert(before.entries.contains_key(before.list[j0]));
        }
        assert forall |id2: TID| #[trigger] g.entries.contains_key(id2) implies
          *g.entries[id2].index.value() < g.tasks.value()@.len() && g.list[*g.entries[id2].index.value() as int] == id2 by {
          assert(before.entries.contains_key(id2));
          let j = *before.entries[id2].index.value() as int;
          assert(before.list[j] == id2);
          if j == last { assert(id2 == moved_id); }
          if j == idx { assert(id2 == id); }
        }
      }
    }
    Tracked(e)
  }

  /// The task of the poll that was just ended leaves the list, as the result shows. Its wakes do nothing from now on. `before`: as it
  /// was before that end.
  fn remove(
    &mut self,
    ptr: *mut TaskHeader,
    Tracked(own): Tracked<&OwnerToken>,
    Ghost(before): Ghost<Guarded>,
    Tracked(ids): Tracked<&mut IdLog>,
  ) -> (r: Tracked<TaskSm::unlisted>)
    requires
      own.wf(ptr),
      GuardedInv::inv(old(self).key(), before),
      old(self).held_ok(),
      old(self).guarded() == (Guarded {
        live: old(self).guarded().live, polling: old(self).guarded().polling, ..before
      }),
      old(self).guarded().live.instance_id() == before.live.instance_id(),
      old(self).guarded().live.value() == before.live.value().remove(own.header().id@),
      old(self).guarded().polling.instance_id() == before.polling.instance_id(),
      before.polling.value() == Some(own.owner.value()) && old(self).guarded().polling.value() is None,
      old(ids).id() == old(self).key().tasks,
    ensures
      final(self).wf(),
      final(self).key() == old(self).key(),
      final(ids).id() == old(ids).id() && final(ids)@ == old(ids)@,
      final(ids).finished() == old(ids).finished().insert(own.header().id@),
      r@.instance_id() == own.ticket_issuer(),
  {
    proof { use_type_invariant(self.queue); }
    let ghost k = self.queue.key();
    let ghost h = own.owner.value();
    let ghost id = h.value().id@;
    assert(before.entries.contains_key(id));
    assert forall |id2: TID| #[trigger] before.entries.contains_key(id2) implies before.entries[id2].wf(k, id2) by {
      assert(before.entry_ok(k, id2, None));
    }
    assert(before.entry_ok(k, id, None));
    let Tracked(e) = self.unlist(ptr, Ghost(id));
    let header = ptr_ref(ptr, Tracked(own.header_perm()));
    let tracked Listed { header: _, shared, accepted: _, named: _, flags, place, cell: _, index: _, owned, own: _ } = e;
    let tracked mut unlisted = None;
    open_atomic_invariant!(shared.word.borrow() => held => {
      header.word.store(Tracked(&mut held.perm), DONE);
      proof {
        shared.sm.word_says_place(place.value(), &held.word, &place);
        self.tokens.borrow_mut().names.delete_singleton(held.member.tracked_take());
        unlisted = Some(shared.sm.end(&mut held.word, flags, place));
      }
    });
    proof {
      ids.finish(owned);
      let g = self.tokens@;
      let q = g.contents();
      assert forall |id2: TID| #[trigger] g.entries.contains_key(id2) implies g.entry_ok(k, id2, None) by {
        assert(before.entries.contains_key(id2));
        assert(before.entry_ok(k, id2, None));
      }
      assert(g.queue_ok()) by {
        assert forall |j: int| 0 <= j < q.len() implies ({
          let id2 = #[trigger] q[j];
          &&& g.entries.contains_key(id2)
          &&& g.entries[id2].header.ptr() == g.ptrs.value()@[j].ptr
        }) by {
          assert(before.entries.contains_key(q[j]));
          assert(q.contains(q[j]));
        }
      }
      assert forall |h2: HeaderPerm| #[trigger] g.names@.contains(h2) implies
        g.entries.contains_key(h2.value().id@) && g.entries[h2.value().id@].header == h2 by {
        assert(before.names@.contains(h2));
      }
    }
    Tracked(unlisted.tracked_unwrap())
  }

  closed spec fn held_ok(self) -> bool {
    self.held.constant() == self.queue.key()
  }

  closed spec fn guarded(self) -> Guarded {
    self.tokens@
  }

  /// Takes all tasks out and closes the queue. TODO: slow: holds the lock for as long as it takes to mark all tasks as done.
  fn close(&mut self, Tracked(seen): Tracked<&mut QueueSm::seen>) -> (r: (Vec<LiveTask>, Vec<TaskPtr>, VecDeque<TaskPtr>))
    requires
      old(self).wf(),
      old(seen).instance_id() == old(self).key().queue.sm,
      old(seen).value().polling is None,
    ensures
      final(self).wf(),
      final(self).key() == old(self).key(),
  {
    proof { use_type_invariant(self.queue); }
    let ghost k = self.queue.key();
    let ghost before = self.tokens@;
    proof {
      let tracked g = self.tokens.borrow_mut();
      g.lemma_open(k, seen);
      g.sm.polling_is_seen(&g.polling, seen);
    }
    let tasks = self.queue.tasks.replace(Tracked(&mut self.tokens.borrow_mut().tasks), Vec::new());
    let ptrs = self.queue.ptrs.replace(Tracked(&mut self.tokens.borrow_mut().ptrs), VecDeque::new());
    self.queue.closed.write(Tracked(&mut self.tokens.borrow_mut().closed), true);
    let ghost list = before.list;
    let n = tasks.len();
    let mut r = Vec::with_capacity(n);
    for i in 0..n
      invariant
        k == self.queue.key(),
        n == tasks.len() == list.len(),
        self.tokens@ == (Guarded { names: self.tokens@.names, entries: self.tokens@.entries, ..self.tokens@ }),
        self.held_ok(),
        self.queue == old(self).queue,
        self.tokens@.names.id() == k.queue.names,
        self.tokens@.tasks.id() == k.queue.tasks && self.tokens@.tasks.value()@.len() == 0,
        self.tokens@.ptrs.id() == k.queue.queue && self.tokens@.ptrs.value()@.len() == 0,
        self.tokens@.closed.id() == k.queue.closed && *self.tokens@.closed.value(),
        self.tokens@.sm == before.sm && self.tokens@.queue == before.queue && self.tokens@.live == before.live,
        self.tokens@.news == before.news && self.tokens@.fresh == before.fresh,
        self.tokens@.polling == before.polling && before.polling.value() is None,
        before.tokens_ok(k),
        forall |j: int| i <= j < n ==> {
          let id = #[trigger] list[j];
          &&& self.tokens@.entries.contains_key(id)
          &&& *self.tokens@.entries[id].index.value() == j
          &&& self.tokens@.entries[id].header.ptr() == tasks[j].ptr
        },
        forall |id: TID| #[trigger] self.tokens@.entries.contains_key(id) ==> {
          let e = self.tokens@.entries[id];
          &&& i <= *e.index.value() < n && list[*e.index.value() as int] == id
          &&& e.wf(k, id) && !e.flags.value().runs()
        },
        forall |h: HeaderPerm| #[trigger] self.tokens@.names@.contains(h) ==>
          self.tokens@.entries.contains_key(h.value().id@) && self.tokens@.entries[h.value().id@].header == h,
    {
      let ghost g0 = self.tokens@;
      let ghost id = list[i as int];
      assert(g0.entries.contains_key(id));
      let TaskPtr { ptr } = tasks[i];
      let tracked Listed { header: _, shared, accepted: _, named: _, flags, place, cell: _, index: _, owned: _, own } =
        self.tokens.borrow_mut().entries.tracked_remove(id);
      let tracked mut own = own.tracked_unwrap();
      {
        let header = ptr_ref(ptr, Tracked(own.header_perm()));
        open_atomic_invariant!(shared.word.borrow() => held => {
          header.word.store(Tracked(&mut held.perm), DONE);
          proof {
            shared.sm.word_says_place(place.value(), &held.word, &place);
            self.tokens.borrow_mut().names.delete_singleton(held.member.tracked_take());
            own.unlisted = Some(shared.sm.end(&mut held.word, flags, place));
          }
        });
      }
      r.push(LiveTask::new(ptr, Tracked(own)));
      proof {
        let g = self.tokens@;
        assert forall |id2: TID| #[trigger] g.entries.contains_key(id2) implies ({
          let e = g.entries[id2];
          &&& i + 1 <= *e.index.value() < n && list[*e.index.value() as int] == id2
          &&& e.wf(k, id2) && !e.flags.value().runs()
        }) by { assert(g0.entries.contains_key(id2)); }
        assert forall |j: int| i + 1 <= j < n implies ({
          let id2 = #[trigger] list[j];
          &&& g.entries.contains_key(id2)
          &&& *g.entries[id2].index.value() == j
          &&& g.entries[id2].header.ptr() == tasks[j].ptr
        }) by { assert(g0.entries.contains_key(list[j])); }
        assert forall |h: HeaderPerm| #[trigger] g.names@.contains(h) implies
          g.entries.contains_key(h.value().id@) && g.entries[h.value().id@].header == h by {
          assert(g0.names@.contains(h));
        }
      }
    }
    let tracked log = self.queue.log.borrow();
    open_atomic_invariant!(log.inv() => log => {
      proof {
        let tracked g = self.tokens.borrow_mut();
        // The queue keeps the executor's token, which gets a useless one.
        let tracked (_, _, _, _, _, _, Tracked(mut other), _, _, _, _) = QueueSm::Instance::initialize();
        vstd::modes::tracked_swap(seen, &mut other);
        g.sm.take_all(&log.log, &mut g.queue, &mut g.live, &mut g.news, &g.polling, &mut other);
        g.fresh = SetToken::empty(k.tasks);
        g.seen = Some(other);
        g.list = Seq::empty();
        assert(g.entries.dom() =~= Set::<TID>::empty());
      }
    });
    (r, tasks, ptrs)
  }
}

}
