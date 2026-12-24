//! The queue of one executor, in polling order: a mutex around a `VecDeque`. It lies in the `WakeCtx`,
//! so that any thread can add a task: a new one, or one that it wakes.
//!
//! The same lock guards the live task list, and the flags of the tasks in it. Every task in the queue is in that
//! list, too, whose reference keeps it. So the queue has only pointers. While a task is polled, the worker has
//! the list's reference (`Turn`), and the list only the task's flags and index.
//!
//! 🧑 "The local queue would be a mutex wrapping a vec deck"
//! No waker, destructor or future runs while the lock is held.
//!
//! TODO: slow: each turn takes the lock twice, and each wake and each new task once, two atomic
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
use vstd::thread::IsThread;
use vstd::tokens::{ElementToken, InstanceId, KeyValueToken, UniqueElementToken, UniqueValueToken, ValueToken};
use lion_executor_spec::events::{How, Joined};
use super::task::{LiveTask, NewTask, Newcomer, OwnerToken, TaskRef, Turn};
use super::task_raw::{Polled, TaskHeader};
use super::task_state::*;
use super::ids::{IdLog, IdSm, IdSource};
use super::queue_state::*;
use super::TID;
use super::waker::CtxIds;
use crate::collections::{Held, Mutex, VecDeque};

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
  pub tracked here: IsThread,
  /// Without this, nobody takes a task out of the queue.
  pub tracked seen: QueueSm::seen,
  pub tracked sleep: SleepToken,
  pub tracked ids: IdLog,
}

impl ExecutorTokens {
  pub open spec fn wf(self, ids: CtxIds) -> bool {
    &&& self.here@ == ids.thread
    &&& self.seen.instance_id() == ids.queue.sm && self.seen.value() == Seen::empty()
    &&& self.sleep.id() == ids.queue.sm && self.sleep@ == (Sleep { stage: SleepStage::Awake, n_over: 0 })
    &&& self.ids.id() == ids.tasks && self.ids@ == Set::<TID>::empty() && self.ids.live() == Set::<TID>::empty()
  }
}

/// Whether the executor's log names a task yet.
pub tracked enum LogId {
  Fresh(IdSm::fresh),
  Live(IdSm::live),
}

impl LogId {
  pub open spec fn names(self, sm: InstanceId, id: TID) -> bool {
    match self {
      LogId::Fresh(t) => t.instance_id() == sm && t.element() == id,
      LogId::Live(t) => t.instance_id() == sm && t.element() == id,
    }
  }
}

/// What the lock guards of one live task.
pub tracked struct Listed {
  /// Names the task, and nothing else ever.
  pub ghost header: HeaderPerm,
  pub tracked shared: TaskShared,
  pub tracked accepted: TaskSm::accepted,
  /// As `cell` says.
  pub tracked flags: TaskSm::flags,
  pub tracked cell: pcell::PointsTo<Flags>,
  pub tracked index: pcell::PointsTo<usize>,
  pub tracked id: LogId,
  /// The list's reference and the right to the future. The worker has it during a poll.
  pub tracked own: Option<OwnerToken>,
}

impl Listed {
  pub open spec fn wf(self, k: CtxIds, id: TID) -> bool {
    let (h, sm) = (self.header.value(), self.header.value().ticket_issuer@);
    &&& h.id@ == id && h.ctx.ids() == k
    &&& self.shared.wf(self.header)
    &&& self.accepted.instance_id() == sm && !self.accepted.value()
    &&& self.flags.instance_id() == sm && self.flags.value() == *self.cell.value()
    &&& self.cell.id() == h.flags.id()
    &&& self.index.id() == h.live_idx.id()
    &&& self.id.names(k.tasks, id)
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

/// A task with this ID is in the queue.
pub open spec fn in_queue(queue: Seq<Entry>, id: TID) -> bool {
  exists |i: int| 0 <= i < queue.len() && (#[trigger] queue[i]).id == id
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
  /// The executor's log names the new tasks up to here.
  pub tracked n_seen: QueueSm::n_seen,
  pub tracked polling: QueueSm::polling,
  /// Here once the queue is closed. So whoever has it otherwise knows that it is open.
  pub tracked seen: Option<QueueSm::seen>,
}

impl Guarded {
  /// What waits in the queue, first to last.
  pub open spec fn contents(self) -> Seq<Entry> {
    self.queue.value()
  }

  pub open spec fn tokens_ok(self, k: CtxIds) -> bool {
    &&& self.tasks.id() == k.queue.tasks && self.ptrs.id() == k.queue.queue && self.closed.id() == k.queue.closed
    &&& self.names.id() == k.queue.names
    &&& self.sm.id() == k.queue.sm
    &&& self.queue.instance_id() == k.queue.sm && self.n_seen.instance_id() == k.queue.sm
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
  /// says that it is in the queue, and is about to be put there.
  pub open spec fn entry_ok(self, k: CtxIds, id: TID, out: Option<TID>) -> bool {
    let e = self.entries[id];
    &&& e.wf(k, id)
    &&& self.names@.contains(e.header)
    &&& e.flags.value().runs() <==> self.polling.value() == Some(e.header)
    &&& if out == Some(id) {
      e.flags.value() is Queued && !in_queue(self.contents(), id)
    } else {
      &&& e.flags.value() is Queued <==> in_queue(self.contents(), id)
      &&& e.id is Fresh ==> in_queue(self.contents(), id)
    }
  }

  pub open spec fn entries_ok(self, k: CtxIds, out: Option<TID>) -> bool {
    &&& forall |id: TID| #[trigger] self.entries.contains_key(id) ==> self.entry_ok(k, id, out)
    &&& forall |h: HeaderPerm| #[trigger] self.names@.contains(h) ==>
          self.entries.contains_key(h.value().id@) && self.entries[h.value().id@].header == h
    &&& self.polling.value() matches Some(h) ==>
          self.entries.contains_key(h.value().id@) && self.entries[h.value().id@].header == h
  }

  /// The executor's log names the new tasks up to `n`.
  pub open spec fn queue_ok(self, n: nat) -> bool {
    let (ptrs, queue) = (self.ptrs.value()@, self.contents());
    &&& ptrs.len() == queue.len()
    &&& forall |i: int| 0 <= i < queue.len() ==> {
      let e = #[trigger] queue[i];
      &&& self.entries.contains_key(e.id)
      &&& self.entries[e.id].header.ptr() == ptrs[i].ptr
      &&& self.entries[e.id].id is Fresh <==> i >= n && e.spawned
    }
    &&& forall |i: int, j: int| 0 <= i < j < queue.len() ==> (#[trigger] queue[i]).id != (#[trigger] queue[j]).id
  }

  pub open spec fn ok(self, k: CtxIds, n: nat, out: Option<TID>) -> bool {
    self.tokens_ok(k) && self.list_ok() && self.entries_ok(k, out) && self.queue_ok(n)
  }
}

pub struct GuardedInv;

impl InvariantPredicate<CtxIds, Guarded> for GuardedInv {
  open spec fn inv(k: CtxIds, v: Guarded) -> bool {
    v.ok(k, v.n_seen.value(), None)
  }
}

/// The new tasks among `joined` are in `ids` too.
pub open spec fn logs_new(old: IdLog, ids: IdLog, joined: Seq<Entry>) -> bool {
  &&& ids.id() == old.id()
  &&& forall |id: TID| #[trigger] ids@.contains(id) <==> old@.contains(id) || spawned_in(joined, id)
  &&& forall |id: TID| #[trigger] ids.live().contains(id) <==> old.live().contains(id) || spawned_in(joined, id)
  &&& forall |id: TID| #[trigger] spawned_in(joined, id) ==> !old@.contains(id)
}

/// The entries are of different tasks, all unfinished.
pub open spec fn all_live(queue: Seq<Entry>, live: Set<TID>) -> bool {
  &&& forall |i: int| 0 <= i < queue.len() ==> live.contains((#[trigger] queue[i]).id)
  &&& forall |i: int, j: int| 0 <= i < j < queue.len() ==> (#[trigger] queue[i]).id != (#[trigger] queue[j]).id
}

/// After a look the executor knows all entries, and its log may name what is new.
pub open spec fn looked(old_seen: Seen, old_ids: IdLog, seen: Seen, ids: IdLog) -> bool {
  &&& seen.extends(old_seen)
  &&& all_live(seen.queue, ids.live())
  &&& logs_new(old_ids, ids, seen.fresh(old_seen))
}

impl Guarded {
  /// The executor names the new tasks among the entries from `n0` up to `n` to its log.
  proof fn log_new(tracked &mut self, k: CtxIds, tracked ids: &mut IdLog, n0: nat, n: nat)
    requires
      old(self).ok(k, n0, None),
      old(ids).id() == k.tasks,
      n0 <= n <= old(self).contents().len(),
    ensures
      logs_new(*old(ids), *final(ids), old(self).contents().subrange(n0 as int, n as int)),
      *final(self) == (Guarded { entries: final(self).entries, ..*old(self) }),
      final(self).ok(k, n, None),
    decreases n - n0,
  {
    let all = self.contents();
    if n == n0 {
      assert(forall |id: TID| !#[trigger] spawned_in(all.subrange(n0 as int, n as int), id));
    } else {
      self.log_new(k, ids, n0, (n - 1) as nat);
      let i = n - 1;
      let entry = all[i];
      let id = entry.id;
      let before = *self;
      let (s0, s1) = (all.subrange(n0 as int, n - 1), all.subrange(n0 as int, n as int));
      assert(s1 =~= s0.push(entry));
      assert(before.entries.contains_key(id));
      assert(before.entry_ok(k, id, None));
      let tracked Listed { header, shared, accepted, flags, cell, index, id: log_id, own } = self.entries.tracked_remove(id);
      let tracked log_id = match log_id {
        LogId::Fresh(fresh) => LogId::Live(ids.log_spawn(fresh)),
        log_id => log_id,
      };
      self.entries.tracked_insert(id, Listed { header, shared, accepted, flags, cell, index, id: log_id, own });
      assert(self.entries.dom() =~= before.entries.dom());
      assert forall |id2: TID| #[trigger] self.entries.contains_key(id2) implies self.entry_ok(k, id2, None) by {
        assert(before.entries.contains_key(id2));
        assert(before.entry_ok(k, id2, None));
      }
      assert(self.queue_ok(n)) by {
        assert forall |j: int| 0 <= j < all.len() implies ({
          let e = #[trigger] all[j];
          &&& self.entries.contains_key(e.id)
          &&& self.entries[e.id].header.ptr() == self.ptrs.value()@[j].ptr
          &&& self.entries[e.id].id is Fresh <==> j >= n && e.spawned
        }) by {
          assert(before.entries.contains_key(all[j].id));
          if j < i { assert(all[j].id != all[i].id); }
          if j > i { assert(all[i].id != all[j].id); }
        }
      }
      assert(self.list_ok()) by {
        assert forall |j: int| 0 <= j < self.list.len() implies ({
          let id2 = #[trigger] self.list[j];
          &&& self.entries.contains_key(id2)
          &&& *self.entries[id2].index.value() == j
          &&& self.entries[id2].header.ptr() == self.tasks.value()@[j].ptr
        }) by { assert(before.entries.contains_key(before.list[j])); }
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

  /// All tasks that the executor has seen in the queue are unfinished.
  proof fn lemma_all_live(tracked &self, k: CtxIds, tracked ids: &IdLog, n: nat)
    requires
      self.ok(k, self.contents().len(), None),
      ids.id() == k.tasks,
      n <= self.contents().len(),
    ensures
      forall |i: int| 0 <= i < n ==> ids.live().contains((#[trigger] self.contents()[i]).id),
    decreases n,
  {
    if n > 0 {
      self.lemma_all_live(k, ids, (n - 1) as nat);
      let id = self.contents()[n - 1].id;
      assert(self.entries.contains_key(id));
      assert(self.entry_ok(k, id, None));
      match &self.entries.tracked_borrow(id).id {
        LogId::Live(live) => { ids.lemma_live(live); },
        LogId::Fresh(_) => { },
      }
    }
  }

  /// The executor has just seen all entries, more than `before`.
  proof fn name_seen(tracked &mut self, k: CtxIds, tracked ids: &mut IdLog, before: Guarded)
    requires
      GuardedInv::inv(k, before),
      before.n_seen.value() <= before.contents().len() == old(self).n_seen.value(),
      *old(self) == (Guarded { n_seen: old(self).n_seen, ..before }),
      old(self).n_seen.instance_id() == before.n_seen.instance_id(),
      old(ids).id() == k.tasks,
    ensures
      GuardedInv::inv(k, *final(self)),
      *final(self) == (Guarded { entries: final(self).entries, ..*old(self) }),
      logs_new(*old(ids), *final(ids), before.contents().skip(before.n_seen.value() as int)),
      all_live(final(self).contents(), final(ids).live()),
  {
    let (n0, n) = (before.n_seen.value(), self.contents().len());
    assert forall |id: TID| #[trigger] self.entries.contains_key(id) implies self.entry_ok(k, id, None) by {
      assert(before.entry_ok(k, id, None));
    }
    self.log_new(k, ids, n0, n);
    assert(self.contents().subrange(n0 as int, n as int) =~= self.contents().skip(n0 as int));
    self.lemma_all_live(k, ids, n);
  }

  /// Only the flags of one task changed, and with them who has its reference.
  proof fn lemma_flags_changed(old: Guarded, new: Guarded, k: CtxIds, n: nat, id: TID, out: Option<TID>)
    requires
      old.ok(k, n, None),
      old.entries.contains_key(id),
      new == (Guarded { entries: old.entries.insert(id, new.entries[id]), polling: new.polling, seen: new.seen, ..old }),
      new.seen == old.seen,
      new.polling.instance_id() == old.polling.instance_id(),
      new.polling.value() == old.polling.value()
        || (old.polling.value() is None || old.polling.value() == Some(old.entries[id].header))
          && (new.polling.value() is None || new.polling.value() == Some(old.entries[id].header)),
      new.entries[id].header == old.entries[id].header,
      new.entries[id].index == old.entries[id].index,
      new.entries[id].id == old.entries[id].id,
      new.entry_ok(k, id, out),
      out is None || out == Some(id),
    ensures
      new.ok(k, n, out),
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
    assert(new.queue_ok(n)) by {
      let queue = new.contents();
      assert forall |j: int| 0 <= j < queue.len() implies ({
        let e = #[trigger] queue[j];
        &&& new.entries.contains_key(e.id)
        &&& new.entries[e.id].header.ptr() == new.ptrs.value()@[j].ptr
        &&& new.entries[e.id].id is Fresh <==> j >= n && e.spawned
      }) by { assert(old.entries.contains_key(queue[j].id)); }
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

  pub closed spec fn wf(self) -> bool {
    &&& forall |k: CtxIds| k.queue == self.ids() ==> #[trigger] GuardedInv::inv(k, self.tokens@)
    &&& self.log@.id() == self.ids().sm
  }

  pub fn new() -> (r: (Self, Tracked<QueueSm::seen>, Tracked<SleepToken>))
    ensures
      r.0.wf(),
      r.1@.instance_id() == r.0.ids().sm,
      r.1@.value() == Seen::empty(),
      r.2@.id() == r.0.ids().sm,
      r.2@@ == (Sleep { stage: SleepStage::Awake, n_over: 0 }),
  {
    let (tasks, Tracked(tasks_perm)) = PCell::new(Vec::new());
    let (ptrs, Tracked(ptrs_perm)) = PCell::new(VecDeque::new());
    let (closed, Tracked(closed_perm)) = PCell::new(false);
    let tracked (names, _) = TaskSet::new(Set::empty());
    let tracked (Tracked(sm), Tracked(log), Tracked(queue), Tracked(n_seen), Tracked(polling), Tracked(seen), _, _, _, Tracked(sleep)) =
      QueueSm::Instance::initialize();
    let tracked sleep = SleepToken::new(sm.clone(), sleep);
    let tracked log = QueueLog::new(sm.clone(), log);
    let tracked tokens = Guarded {
      tasks: tasks_perm, ptrs: ptrs_perm, closed: closed_perm, names, entries: Map::tracked_empty(), list: Seq::empty(),
      sm, queue, n_seen, polling, seen: None,
    };
    (QueueParts { tasks, ptrs, closed, tokens: Tracked(tokens), log: Tracked(log) }, Tracked(seen), Tracked(sleep))
  }
}

pub struct WokenQueue {
  lock: Mutex<CtxIds, Guarded, GuardedInv>,
  /// The live task list: all unfinished tasks, in any order. The task at index `i` has `live_idx == i`.
  /// `shut_down` must take them out: dropping this would leak them.
  tasks: PCell<Vec<TaskPtr>>,
  /// Those that wait for a poll.
  ptrs: PCell<VecDeque<TaskPtr>>,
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
  /// It is in the queue now. The caller must tell the worker.
  Joined(Tracked<QueueSm::joined>),
}

impl WokenQueue {
  #[verifier::type_invariant]
  spec fn wf(self) -> bool {
    &&& self.tasks.id() == self.key().queue.tasks
    &&& self.ptrs.id() == self.key().queue.queue
    &&& self.closed.id() == self.key().queue.closed
    &&& self.log@.id() == self.key().queue.sm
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
      proof { noted = Some(log.note(&l)); }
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

  /// `k` says whose queue it is.
  pub fn new(k: Ghost<CtxIds>, parts: QueueParts, ids: Tracked<IdSource>) -> (r: Self)
    requires
      parts.wf(),
      parts.ids() == k@.queue,
      ids@.id() == k@.tasks,
    ensures
      r.key() == k@,
  {
    let QueueParts { tasks, ptrs, closed, tokens, log } = parts;
    WokenQueue { lock: Mutex::new(k, tokens), tasks, ptrs, closed, log, ids }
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
  /// run any code.
  pub fn push_new(&self, new: NewTask) -> (r: Result<Tracked<QueueSm::joined>, LiveTask>)
    requires
      self.key() == new.ctx_ids(),
    ensures
      match r {
        Ok(joined) => joined@.instance_id() == self.key().queue.sm,
        Err(back) => back.ticket_issuer() == new.ticket_issuer(),
      },
  {
    let mut locked = self.lock();
    if locked.is_closed() {
      locked.unlock();
      return Err(new.turn_away(false).0);
    }
    let joined = locked.push_new(new);
    locked.unlock();
    Ok(joined)
  }

  /// A wake of a task that was live a moment ago. Puts it into the queue if it is idle. If the worker polls it, the
  /// worker does that afterwards.
  ///
  /// A woken task goes into the queue of its own worker, and no other: this asks for the queue of the task's own context
  /// (`key`), and `WakeNoted::told` takes only a `Joined` of that queue.
  pub(super) fn wake(&self, task: &TaskRef, Tracked(one): Tracked<OneWake>) -> (r: Woken)
    requires
      self.key() == task.ctx_ids(),
      task.accepted() && !task.is_block_on(),
    ensures
      match r {
        Woken::Already(noted) => noted@.ticket_issuer() == task.ticket_issuer(),
        Woken::Joined(joined) => joined@.instance_id() == self.key().queue.sm
          && joined@.value() == (Joined { id: task.id(), how: How::Woken }),
      },
  {
    let mut locked = self.lock();
    let header = task.header();
    let tracked token = task.token();
    let ghost h = token.token.element();
    let ghost id = h.value().id@;
    let tracked mut unused = None;
    let tracked mut noted = None;
    let word;
    // Again, as the task may have ended since the caller looked. While this thread has the lock, it does not.
    open_atomic_invariant!(token.shared.word.borrow() => held => {
      word = header.word.load(Tracked(&held.perm));
      proof {
        let tracked accepted = token.accepted.tracked_borrow();
        token.shared.sm.accepted_is_not_new(accepted.value(), &held.word, accepted);
        if word == LIVE {
          held.member.tracked_borrow().agree(&locked.tokens.borrow().names);
          unused = Some(one);
        } else {
          noted = Some(WakeNoted::not_live(&held.word, one));
        }
      }
    });
    if word != LIVE {
      locked.unlock();
      return Woken::Already(Tracked(noted.tracked_unwrap()));
    }
    let ghost before = locked.tokens@;
    let ghost n = before.n_seen.value();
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
      let tracked Listed { header, shared, accepted, flags, cell, index, id: log_id, own } = e;
      let tracked (flags, n2) = wake(&shared.sm, flags, unused.tracked_unwrap());
      noted = n2;
      let tracked g = locked.tokens.borrow_mut();
      g.entries.tracked_insert(id, Listed { header, shared, accepted, flags, cell, index, id: log_id, own });
      assert(g.entries =~= before.entries.insert(id, g.entries[id]));
      Guarded::lemma_flags_changed(
        before, *g, self.key(), n, id, if before.entries[id].flags.value() is Idle { Some(id) } else { None });
    }
    if let Flags::Idle = flags {
      let joined = locked.push(TaskPtr { ptr: task.raw() }, Ghost(Entry { id, spawned: false }));
      locked.unlock();
      Woken::Joined(joined)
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
    let mut locked = self.lock();
    // The caller drops the futures, and this function the memory, once the lock is free.
    let (tasks, _list, _queue) = locked.close(Tracked(seen));
    locked.unlock();
    tasks
  }
}

impl Locked<'_> {
  closed spec fn ok(self, out: Option<TID>) -> bool {
    &&& self.held.constant() == self.queue.key()
    &&& self.tokens@.ok(self.queue.key(), self.tokens@.n_seen.value(), out)
  }

  pub closed spec fn wf(self) -> bool {
    self.ok(None)
  }

  pub closed spec fn key(self) -> CtxIds {
    self.queue.key()
  }

  /// What waits in the queue.
  pub closed spec fn contents(self) -> Seq<Entry> {
    self.tokens@.contents()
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
      final(seen).value().queue == final(self).contents(),
      looked(old(seen).value(), *old(ids), final(seen).value(), *final(ids)),
  {
    proof { use_type_invariant(self.queue); }
    let tracked log = self.queue.log.borrow();
    let ghost k = self.queue.key();
    open_atomic_invariant!(log.inv() => log => {
      proof {
        let tracked g = self.tokens.borrow_mut();
        let before = *g;
        g.sm.now_extends_seen(&log, &g.queue, seen);
        g.sm.seen_agrees(&g.queue, &g.n_seen, seen);
        g.sm.look(&log, &g.queue, &mut g.n_seen, seen);
        g.name_seen(k, ids, before);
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
      final(seen).value().queue == final(self).contents(),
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
        g.sm.grew_since(earlier.element(), &log, earlier);
        g.sm.now_extends_seen(&log, &g.queue, seen);
        g.sm.seen_agrees(&g.queue, &g.n_seen, seen);
        sleep.wake_up(&log, &g.queue, &mut g.n_seen, seen);
        g.name_seen(k, ids, before);
      }
    });
  }

  /// Takes out the first task for a poll. The executor has just looked, and has ended its last poll.
  pub fn pop_front(&mut self, Tracked(seen): Tracked<&mut QueueSm::seen>) -> (r: Option<Turn>)
    requires
      old(self).wf(),
      old(seen).instance_id() == old(self).key().queue.sm,
      old(seen).value().queue == old(self).contents(),
      old(seen).value().polling is None,
    ensures
      final(self).wf(),
      final(self).key() == old(self).key(),
      final(seen).instance_id() == old(seen).instance_id(),
      match r {
        Some(turn) => {
          let queue = old(seen).value().queue;
          &&& queue.len() > 0 && queue[0].id == turn.id()
          &&& turn.wf() && turn.pollable()
          &&& final(seen).value() == (Seen {
            log: old(seen).value().log, queue: queue.drop_first(), polling: Some(turn.header()),
          })
        },
        None => old(seen).value().queue.len() == 0 && *final(seen) == *old(seen),
      },
  {
    proof { use_type_invariant(self.queue); }
    let ghost k = self.queue.key();
    proof {
      let tracked g = self.tokens.borrow_mut();
      g.lemma_open(k, seen);
      g.sm.seen_agrees(&g.queue, &g.n_seen, seen);
      g.sm.polling_is_seen(&g.polling, seen);
    }
    let ghost old_g = self.tokens@;
    let TaskPtr { ptr } = self.queue.ptrs.borrow_mut(Tracked(&mut self.tokens.borrow_mut().ptrs)).pop_front()?;
    let ghost queue0 = old_g.contents();
    let ghost id = queue0[0].id;
    assert(old_g.entries.contains_key(id));
    assert(old_g.entry_ok(k, id, None));
    assert(in_queue(queue0, id));
    let tracked mut e = self.tokens.borrow_mut().entries.tracked_remove(id);
    let tracked mut own = e.own.tracked_take();
    {
      let header = ptr_ref(ptr, Tracked(own.header_perm()));
      header.flags.write(Tracked(&mut e.cell), Flags::Running);
    }
    let tracked accepted = e.accepted.clone();
    proof {
      let tracked Listed { header, shared, accepted, flags, cell, index, id: log_id, own: _ } = e;
      let tracked flags = shared.sm.start_poll(flags, &mut own.turn);
      let tracked g = self.tokens.borrow_mut();
      g.sm.take_first(header, &mut g.queue, &mut g.n_seen, &mut g.polling, seen);
      g.entries.tracked_insert(id, Listed { header, shared, accepted, flags, cell, index, id: log_id, own: None });
      assert(g.entries =~= old_g.entries.insert(id, g.entries[id]));
      Guarded::lemma_popped(k, old_g, *g);
    }
    Some(Turn { ptr, token: Tracked(own), accepted: Tracked(accepted) })
  }
}

impl Guarded {
  /// The first task, which the executor has seen, leaves the queue for a poll.
  proof fn lemma_popped(k: CtxIds, old: Guarded, new: Guarded)
    requires
      GuardedInv::inv(k, old),
      old.contents().len() > 0,
      old.n_seen.value() > 0,
      old.polling.value() is None,
      ({
        let id = old.contents()[0].id;
        let e = new.entries[id];
        &&& new == (Guarded {
          ptrs: new.ptrs, entries: old.entries.insert(id, e), queue: new.queue, n_seen: new.n_seen, polling: new.polling,
          ..old
        })
        &&& e.wf(k, id) && e.flags.value() is Running
        &&& e.header == old.entries[id].header && e.index == old.entries[id].index && e.id == old.entries[id].id
        &&& new.polling.value() == Some(e.header)
      }),
      new.ptrs.id() == old.ptrs.id(),
      new.ptrs.value()@ == old.ptrs.value()@.subrange(1, old.ptrs.value()@.len() as int),
      new.queue.instance_id() == old.queue.instance_id(),
      new.contents() == old.contents().drop_first(),
      new.n_seen.instance_id() == old.n_seen.instance_id(),
      new.n_seen.value() == old.n_seen.value() - 1,
      new.polling.instance_id() == old.polling.instance_id(),
    ensures
      GuardedInv::inv(k, new),
  {
    let (q0, q) = (old.contents(), new.contents());
    let id = q0[0].id;
    assert(old.entries.contains_key(id));
    assert(old.entry_ok(k, id, None));
    assert(new.entries.dom() =~= old.entries.dom());
    assert forall |i: int| 0 <= i < q.len() implies #[trigger] q[i] == q0[i + 1] by { }
    assert(!in_queue(q, id)) by {
      if in_queue(q, id) {
        let i = choose |i: int| 0 <= i < q.len() && (#[trigger] q[i]).id == id;
        assert(q0[0].id != q0[i + 1].id);
      }
    }
    assert forall |id2: TID| #[trigger] new.entries.contains_key(id2) implies new.entry_ok(k, id2, None) by {
      assert(old.entries.contains_key(id2));
      assert(old.entry_ok(k, id2, None));
      if id2 != id {
        assert(in_queue(q0, id2) <==> in_queue(q, id2)) by {
          if in_queue(q0, id2) {
            let i = choose |i: int| 0 <= i < q0.len() && (#[trigger] q0[i]).id == id2;
            assert(q[i - 1].id == id2);
          }
          if in_queue(q, id2) {
            let i = choose |i: int| 0 <= i < q.len() && (#[trigger] q[i]).id == id2;
            assert(q0[i + 1].id == id2);
          }
        }
      }
    }
    assert(new.list_ok()) by {
      assert forall |j: int| 0 <= j < new.list.len() implies ({
        let id2 = #[trigger] new.list[j];
        &&& new.entries.contains_key(id2)
        &&& *new.entries[id2].index.value() == j
        &&& new.entries[id2].header.ptr() == new.tasks.value()@[j].ptr
      }) by { assert(old.entries.contains_key(old.list[j])); }
    }
    assert(new.queue_ok(new.n_seen.value())) by {
      assert forall |j: int| 0 <= j < q.len() implies ({
        let e = #[trigger] q[j];
        &&& new.entries.contains_key(e.id)
        &&& new.entries[e.id].header.ptr() == new.ptrs.value()@[j].ptr
        &&& new.entries[e.id].id is Fresh <==> j >= new.n_seen.value() && e.spawned
      }) by { assert(old.entries.contains_key(q0[j + 1].id)); }
      assert forall |i: int, j: int| 0 <= i < j < q.len() implies (#[trigger] q[i]).id != (#[trigger] q[j]).id by {
        assert(q0[i + 1].id != q0[j + 1].id);
      }
    }
    assert forall |h: HeaderPerm| #[trigger] new.names@.contains(h) implies
      new.entries.contains_key(h.value().id@) && new.entries[h.value().id@].header == h by {
      assert(old.names@.contains(h));
    }
  }
}

impl Locked<'_> {
  /// Puts a task at the back that says already that it is in the queue. The log gets it at the same time.
  #[inline(always)]
  fn push(&mut self, ptr: TaskPtr, Ghost(entry): Ghost<Entry>) -> (r: Tracked<QueueSm::joined>)
    requires
      old(self).ok(Some(entry.id)),
      old(self).tokens@.entries.contains_key(entry.id),
      old(self).tokens@.entries[entry.id].header.ptr() == ptr.ptr,
      old(self).tokens@.entries[entry.id].id is Fresh <==> entry.spawned,
    ensures
      final(self).wf(),
      final(self).key() == old(self).key(),
      final(self).tokens@.entries == old(self).tokens@.entries,
      final(self).tokens@.closed == old(self).tokens@.closed,
      final(self).tokens@.sm == old(self).tokens@.sm,
      final(self).tokens@.polling == old(self).tokens@.polling,
      r@.instance_id() == old(self).key().queue.sm,
      r@.value() == entry.joined(),
  {
    proof { use_type_invariant(self.queue); }
    let ghost k = self.queue.key();
    let ghost before = self.tokens@;
    let ghost q0 = before.contents();
    self.queue.ptrs.borrow_mut(Tracked(&mut self.tokens.borrow_mut().ptrs)).push_back(ptr);
    let tracked log = self.queue.log.borrow();
    let tracked mut joined = None;
    open_atomic_invariant!(log.inv() => events => {
      proof {
        let tracked g = self.tokens.borrow_mut();
        g.sm.count_is_bounded(&g.queue, &g.n_seen);
        if entry.spawned {
          joined = Some(g.sm.join_new(entry, &mut events, &mut g.queue));
        } else {
          let tracked slot = log.wake(entry.id, &mut events);
          joined = Some(g.sm.join_woken(entry, slot.key(), &mut events, &mut g.queue, slot));
        }
      }
    });
    proof {
      let g = self.tokens@;
      let (q, n) = (g.contents(), g.n_seen.value());
      assert(q[q0.len() as int] == entry);
      assert forall |i: int| 0 <= i < q0.len() implies #[trigger] q[i] == q0[i] by { }
      assert forall |id: TID| #[trigger] g.entries.contains_key(id) implies g.entry_ok(k, id, None) by {
        assert(before.entry_ok(k, id, Some(entry.id)));
        assert(in_queue(q, id) <==> in_queue(q0, id) || id == entry.id) by {
          if in_queue(q0, id) {
            let i = choose |i: int| 0 <= i < q0.len() && (#[trigger] q0[i]).id == id;
            assert(q[i].id == id);
          }
          if in_queue(q, id) {
            let i = choose |i: int| 0 <= i < q.len() && (#[trigger] q[i]).id == id;
            if i < q0.len() { assert(q0[i].id == id); }
          }
        }
      }
      assert(before.entry_ok(k, entry.id, Some(entry.id)));
      assert(g.queue_ok(n)) by {
        assert forall |j: int| 0 <= j < q.len() implies ({
          let e = #[trigger] q[j];
          &&& g.entries.contains_key(e.id)
          &&& g.entries[e.id].header.ptr() == g.ptrs.value()@[j].ptr
          &&& g.entries[e.id].id is Fresh <==> j >= n && e.spawned
        }) by { if j < q0.len() { assert(before.entries.contains_key(q0[j].id)); } }
        assert forall |i: int, j: int| 0 <= i < j < q.len() implies (#[trigger] q[i]).id != (#[trigger] q[j]).id by {
          if j == q0.len() { assert(q0[i].id != entry.id); }
        }
      }
    }
    Tracked(joined.tracked_unwrap())
  }

  fn push_new(&mut self, new: NewTask) -> (r: Tracked<QueueSm::joined>)
    requires
      old(self).wf(),
      !old(self).closed(),
      old(self).key() == new.ctx_ids(),
    ensures
      final(self).wf(),
      final(self).key() == old(self).key(),
      r@.instance_id() == old(self).key().queue.sm,
  {
    proof { use_type_invariant(self.queue); }
    let (ptr, Tracked(own), Tracked(parts)) = new.into_parts();
    let ghost k = self.queue.key();
    let ghost h = own.owner.value();
    let ghost id = h.value().id@;
    let ghost before = self.tokens@;
    let tracked Newcomer { newcomer, fresh, flags: cell, live_idx: index } = parts;
    let tracked mut newcomer = newcomer;
    let tracked mut fresh = fresh;
    let tracked mut index = index;
    proof {
      if before.entries.contains_key(id) {
        assert(before.entry_ok(k, id, None));
        match &self.tokens.borrow().entries.tracked_borrow(id).id {
          LogId::Fresh(other) => { fresh.unique(other); },
          LogId::Live(other) => { self.queue.ids.borrow().lemma_fresh_is_not_live(&fresh, other); },
        }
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
      // The word says `LIVE` already.
      open_atomic_invariant!(shared.word.borrow() => held => {
        proof {
          shared.sm.newcomer_is_new(&held.word, &newcomer);
          live = Some(shared.sm.accept(&mut held.word, newcomer));
          held.member = Some(self.tokens.borrow_mut().names.insert(h));
        }
      });
    }
    proof {
      let tracked (Tracked(accepted), Tracked(flags)) = live.tracked_unwrap();
      let tracked g = self.tokens.borrow_mut();
      g.list = g.list.push(id);
      g.entries.tracked_insert(id, Listed {
        header: h, shared: own.shared.dup(), accepted, flags, cell, index, id: LogId::Fresh(fresh), own: Some(own),
      });
      let g = *g;
      assert forall |id2: TID| #[trigger] g.entries.contains_key(id2) implies g.entry_ok(k, id2, Some(id)) by {
        if id2 != id { assert(before.entry_ok(k, id2, None)); }
        if in_queue(before.contents(), id) {
          let i = choose |i: int| 0 <= i < before.contents().len() && (#[trigger] before.contents()[i]).id == id;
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
      assert(g.queue_ok(g.n_seen.value())) by {
        let q = g.contents();
        assert forall |j: int| 0 <= j < q.len() implies ({
          let e = #[trigger] q[j];
          &&& g.entries.contains_key(e.id)
          &&& g.entries[e.id].header.ptr() == g.ptrs.value()@[j].ptr
          &&& g.entries[e.id].id is Fresh <==> j >= g.n_seen.value() && e.spawned
        }) by { assert(before.entries.contains_key(q[j].id)); }
      }
      assert forall |h2: HeaderPerm| #[trigger] g.names@.contains(h2) implies
        g.entries.contains_key(h2.value().id@) && g.entries[h2.value().id@].header == h2 by {
        if h2 != h { assert(before.names@.contains(h2)); }
      }
    }
    self.push(TaskPtr { ptr }, Ghost(Entry { id, spawned: true }))
  }

  /// Ends the poll that `turn` was for. If the future finished, the task leaves the list; the caller drops the
  /// reference once the lock is free. If the task was woken meanwhile, it goes to the back of the queue. `polled` shows
  /// that there was a poll in this turn.
  pub fn end_poll(
    &mut self,
    turn: Turn,
    is_finished: bool,
    Tracked(polled): Tracked<Polled>,
    Tracked(seen): Tracked<&mut QueueSm::seen>,
    Tracked(ids): Tracked<&mut IdLog>,
  ) -> (r: Option<Turn>)
    requires
      old(self).wf(),
      turn.wf(),
      turn.has_receipt(polled),
      if is_finished { turn.finished() } else { turn.pollable() },
      old(seen).instance_id() == old(self).key().queue.sm,
      old(seen).value().polling == Some(turn.header()),
      old(ids).id() == old(self).key().tasks,
    ensures
      final(self).wf(),
      final(self).key() == old(self).key(),
      final(seen).instance_id() == old(seen).instance_id(),
      final(seen).value() == (Seen { polling: None, ..old(seen).value() }),
      final(ids).id() == old(ids).id() && final(ids)@ == old(ids)@,
      final(ids).live() == if is_finished { old(ids).live().remove(turn.id()) } else { old(ids).live() },
      r is Some <==> is_finished,
      r matches Some(t) ==> t.wf(),
  {
    proof { use_type_invariant(self.queue); }
    let ghost k = self.queue.key();
    let ghost before = self.tokens@;
    let ghost n = before.n_seen.value();
    let ghost id = turn.id();
    let Turn { ptr, token: Tracked(own), accepted } = turn;
    proof {
      let tracked g = self.tokens.borrow_mut();
      g.sm.polling_is_seen(&g.polling, seen);
      assert(before.entries.contains_key(id));
      assert(before.entry_ok(k, id, None));
      g.sm.end_poll(&mut g.polling, seen);
    }
    if is_finished {
      proof { assert(!in_queue(before.contents(), id)); }
      self.remove(ptr, Tracked(&own), Ghost(before), Tracked(ids));
      return Some(Turn { ptr, token: Tracked(own), accepted });
    }
    let tracked mut e = self.tokens.borrow_mut().entries.tracked_remove(id);
    let header = ptr_ref(ptr, Tracked(own.header_perm()));
    let was_woken = match header.flags.read(Tracked(&e.cell)) { Flags::RunningWoken => true, _ => false };
    header.flags.write(Tracked(&mut e.cell), if was_woken { Flags::Queued } else { Flags::Idle });
    proof {
      let tracked Listed { header, shared, accepted, flags, cell, index, id: log_id, own: _ } = e;
      let tracked flags = if was_woken { shared.sm.queue_again(flags) } else { shared.sm.wait_for_wake(flags) };
      let tracked g = self.tokens.borrow_mut();
      g.entries.tracked_insert(id, Listed { header, shared, accepted, flags, cell, index, id: log_id, own: Some(own) });
      assert(g.entries =~= before.entries.insert(id, g.entries[id]));
      Guarded::lemma_flags_changed(before, *g, k, n, id, if was_woken { Some(id) } else { None });
    }
    if was_woken {
      let _ = self.push(TaskPtr { ptr }, Ghost(Entry { id, spawned: false }));
    }
    None
  }

  /// The task of the poll that was just ended leaves the list. Its wakes do nothing from now on. `before`: as it was before
  /// that end.
  fn remove(
    &mut self,
    ptr: *mut TaskHeader,
    Tracked(own): Tracked<&OwnerToken>,
    Ghost(before): Ghost<Guarded>,
    Tracked(ids): Tracked<&mut IdLog>,
  )
    requires
      own.wf(ptr),
      GuardedInv::inv(old(self).key(), before),
      old(self).held_ok(),
      old(self).guarded() == (Guarded { polling: old(self).guarded().polling, ..before }),
      old(self).guarded().polling.instance_id() == before.polling.instance_id(),
      before.polling.value() == Some(own.owner.value()) && old(self).guarded().polling.value() is None,
      old(ids).id() == old(self).key().tasks,
    ensures
      final(self).wf(),
      final(self).key() == old(self).key(),
      final(ids).id() == old(ids).id() && final(ids)@ == old(ids)@,
      final(ids).live() == old(ids).live().remove(own.header().id@),
  {
    proof { use_type_invariant(self.queue); }
    let ghost k = self.queue.key();
    let ghost h = own.owner.value();
    let ghost id = h.value().id@;
    assert(before.entries.contains_key(id));
    assert(before.entry_ok(k, id, None));
    let header = ptr_ref(ptr, Tracked(own.header_perm()));
    let tracked e = self.tokens.borrow_mut().entries.tracked_remove(id);
    let idx = header.live_idx.read(Tracked(&e.index));
    let tracked Listed { header: _, shared, accepted: _, flags, cell: _, index: _, id: log_id, own: _ } = e;
    open_atomic_invariant!(shared.word.borrow() => held => {
      header.word.store(Tracked(&mut held.perm), DONE);
      proof {
        shared.sm.flags_mean_live(flags.value(), &held.word, &flags);
        self.tokens.borrow_mut().names.delete_singleton(held.member.tracked_take());
        shared.sm.end(&mut held.word, flags);
      }
    });
    proof {
      match log_id {
        LogId::Live(live) => { ids.finish(live); },
        LogId::Fresh(_) => { assert(false); },
      }
    }
    let ghost last = before.list.len() - 1;
    let ghost moved_id = before.list[last];
    assert(before.entries.contains_key(before.list[last]));
    let _ = self.queue.tasks.borrow_mut(Tracked(&mut self.tokens.borrow_mut().tasks)).swap_remove(idx);
    let n = self.queue.tasks.borrow(Tracked(&self.tokens.borrow().tasks)).len();
    if idx < n {
      let TaskPtr { ptr: moved } = self.queue.tasks.borrow(Tracked(&self.tokens.borrow().tasks))[idx];
      assert(before.entry_ok(k, moved_id, None));
      assert(moved_id != id);
      let tracked mut e = self.tokens.borrow_mut().entries.tracked_remove(moved_id);
      {
        let header = ptr_ref(moved, Tracked(e.own.tracked_borrow().header_perm()));
        header.live_idx.write(Tracked(&mut e.index), idx);
      }
      proof { self.tokens.borrow_mut().entries.tracked_insert(moved_id, e); }
    }
    proof {
      let tracked g = self.tokens.borrow_mut();
      g.list = if idx < n { g.list.drop_last().update(idx as int, moved_id) } else { g.list.drop_last() };
      let g = *g;
      let q = g.contents();
      assert(g.entries.dom() =~= before.entries.dom().remove(id));
      assert forall |id2: TID| #[trigger] g.entries.contains_key(id2) implies g.entry_ok(k, id2, None) by {
        assert(before.entries.contains_key(id2));
        assert(before.entry_ok(k, id2, None));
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
      assert(g.queue_ok(g.n_seen.value())) by {
        assert forall |j: int| 0 <= j < q.len() implies ({
          let e = #[trigger] q[j];
          &&& g.entries.contains_key(e.id)
          &&& g.entries[e.id].header.ptr() == g.ptrs.value()@[j].ptr
          &&& g.entries[e.id].id is Fresh <==> j >= g.n_seen.value() && e.spawned
        }) by {
          assert(before.entries.contains_key(q[j].id));
          assert(in_queue(q, q[j].id));
        }
      }
      assert forall |h2: HeaderPerm| #[trigger] g.names@.contains(h2) implies
        g.entries.contains_key(h2.value().id@) && g.entries[h2.value().id@].header == h2 by {
        assert(before.names@.contains(h2));
      }
    }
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
        self.tokens@.sm == before.sm && self.tokens@.queue == before.queue && self.tokens@.n_seen == before.n_seen,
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
      let tracked Listed { header: _, shared, accepted: _, flags, cell: _, index: _, id: _, own } =
        self.tokens.borrow_mut().entries.tracked_remove(id);
      let tracked own = own.tracked_unwrap();
      {
        let header = ptr_ref(ptr, Tracked(own.header_perm()));
        open_atomic_invariant!(shared.word.borrow() => held => {
          header.word.store(Tracked(&mut held.perm), DONE);
          proof {
            shared.sm.flags_mean_live(flags.value(), &held.word, &flags);
            self.tokens.borrow_mut().names.delete_singleton(held.member.tracked_take());
            shared.sm.end(&mut held.word, flags);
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
        let tracked (_, _, _, _, _, Tracked(mut other), _, _, _, _) = QueueSm::Instance::initialize();
        vstd::modes::tracked_swap(seen, &mut other);
        g.sm.take_all(&log, &mut g.queue, &mut g.n_seen, &mut other);
        g.seen = Some(other);
        g.list = Seq::empty();
        assert(g.entries.dom() =~= Set::<TID>::empty());
      }
    });
    (r, tasks, ptrs)
  }
}

}
