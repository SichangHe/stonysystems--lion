//! The queue of one executor, in polling order: a mutex around a `VecDeque`. It lies in the `WakeCtx`,
//! so that any thread can add a task: a new one, or one whose wake it won.
//!
//! It owns a `TaskSet` and answers for every ticket in it. While a task is polled, its
//! ticket is in the executor's own set instead.
//!
//! 🧑 "The local queue would be a mutex wrapping a vec deck"
//! No waker, destructor or future runs while the lock is held.
//!
//! TODO: slow: each turn takes the lock once, and so does each task that joins, two atomic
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
use vstd::resource::set::GhostSingleton;
use vstd::thread::IsThread;
use vstd::tokens::{ElementToken, InstanceId, KeyValueToken, UniqueElementToken, UniqueValueToken, ValueToken};
use super::task::{drop_ref, LiveTask, LiveTasks, NewParts, NewTask, OwnerToken, RefToken, TaskRef, Turn};
#[cfg(verus_keep_ghost)]
use super::task_raw::same_address_same_task;
use super::task_raw::TaskHeader;
use super::task_state::*;
use super::ids::{IdLog, IdSm, IdSource, LiveIds};
use super::queue_state::*;
use super::TID;
use super::waker::CtxIds;
use crate::collections::{Held, Mutex, VecDeque};

verus! {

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
  /// Without this, nobody takes a task out of the queue.
  pub tracked seen: QueueSm::seen,
  pub tracked sleep: SleepToken,
  pub tracked ids: IdLog,
  pub tracked live_ids: LiveIds,
}

impl ExecutorTokens {
  pub open spec fn wf(self, ids: CtxIds) -> bool {
    &&& self.here@ == ids.thread
    &&& self.turn.id() == ids.turn && self.turn@ == Set::<nat>::empty()
    &&& self.live.id() == ids.live && self.live@ == Set::<nat>::empty()
    &&& self.members.id() == ids.members && self.members@ == Set::<nat>::empty()
    &&& self.seen.instance_id() == ids.queue.sm && self.seen.value() == Seen::empty()
    &&& self.sleep.id() == ids.queue.sm && self.sleep@ == (Sleep { stage: SleepStage::Awake, n_over: 0 })
    &&& self.ids.id() == ids.tasks && self.ids@ == Set::<TID>::empty()
    &&& self.live_ids.wf() && self.live_ids.id() == ids.tasks && self.live_ids@ == Set::<TID>::empty()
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
  /// It is what the queue's ghost state names `entry`.
  pub open spec fn wf(self, k: CtxIds, ptr: *mut TaskHeader, entry: Entry) -> bool {
    let ticket_issuer = self.task.token.instance_id();
    &&& entry == (Entry { addr: ptr@.addr as nat, id: self.task.header().id@, spawned: self.claim is New })
    &&& self.task.wf(ptr)
    &&& self.task.header().ctx.ids() == k
    &&& self.task.accepted is Some <==> self.claim is Woken
    &&& match self.claim {
      Claim::Woken { ticket, member } => {
        &&& ticket.instance_id() == ticket_issuer && ticket.value() == Some(Place::Listed(k.queue.set))
        &&& member.id() == k.members && member@ == ptr@.addr
      },
      Claim::New { owner, newcomer, id } => {
        &&& owner.wf(ptr) && owner.future.pollable()
        &&& owner.header().ctx == self.task.header().ctx
        &&& owner.header().id == self.task.header().id
        &&& owner.ticket_issuer() == ticket_issuer && newcomer.instance_id() == ticket_issuer
        &&& id.names(k.tasks, entry.id)
      },
    }
  }
}

/// The pointer stands for one of `entries`.
pub open spec fn has_entry(entries: Map<nat, QueueEntry>, k: CtxIds, ptr: *mut TaskHeader) -> bool {
  let r = ptr@.addr as nat;
  entries.contains_key(r) && exists |e: Entry| #[trigger] entries[r].wf(k, ptr, e)
}

/// What the executor took out of the queue for a poll.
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

/// What the lock guards.
pub tracked struct Woken {
  pub tracked perm: pcell::PointsTo<VecDeque<TaskPtr>>,
  pub tracked closed: pcell::PointsTo<bool>,
  /// The woken tasks in the queue. None once it is closed.
  pub tracked set: Option<TaskSet>,
  /// By address.
  pub tracked entries: Map<nat, QueueEntry>,
  pub tracked sm: QueueSm::Instance,
  pub tracked queue: QueueSm::queue,
  /// The executor's log names the new tasks up to here.
  pub tracked n_seen: QueueSm::n_seen,
  /// Here once the queue is closed. So whoever has it otherwise knows that it is open.
  pub tracked seen: Option<QueueSm::seen>,
  /// Shows that the queue is closed, so its executor went away.
  pub tracked gone: Option<QueueSm::closed>,
}

impl Woken {
  pub open spec fn ptrs(self) -> Seq<*mut TaskHeader> {
    self.perm.value()@
  }

  pub open spec fn contents(self) -> Seq<Entry> {
    self.queue.value()
  }

  /// `WokenInv` for the entry at i, if the log names the new tasks up to n.
  pub open spec fn entry_ok(self, k: CtxIds, i: int, n: nat) -> bool {
    let r = self.ptrs()[i]@.addr as nat;
    &&& self.entries.contains_key(r)
    &&& self.entries[r].wf(k, self.ptrs()[i], self.contents()[i])
    &&& self.entries[r].claim matches Claim::New { id, .. } ==> (id is Waiting <==> i < n)
  }

  pub open spec fn differ(self, i: int, j: int) -> bool {
    self.contents()[i].differs(self.contents()[j])
  }

  /// All but what ties the queue to the executor's log.
  pub open spec fn tokens_ok(self, k: CtxIds) -> bool {
    &&& self.perm.id() == k.queue.cell && self.closed.id() == k.queue.closed
    &&& self.sm.id() == k.queue.sm
    &&& self.queue.instance_id() == k.queue.sm && self.n_seen.instance_id() == k.queue.sm
    &&& self.ptrs().len() == self.contents().len()
    &&& forall |i: int, j: int| 0 <= i < j < self.ptrs().len() ==> #[trigger] self.differ(i, j)
    &&& if *self.closed.value() {
      &&& self.ptrs().len() == 0 && self.set is None
      &&& self.seen matches Some(seen) && seen.instance_id() == k.queue.sm
      &&& self.gone matches Some(gone) && gone.instance_id() == k.queue.sm
    } else {
      &&& self.set matches Some(set) && set.id() == k.queue.set
      &&& forall |r: nat| #[trigger] self.set->0@.contains(r) ==>
            exists |i: int| 0 <= i < self.ptrs().len() && (#[trigger] self.contents()[i]).addr == r
              && !self.contents()[i].spawned
    }
  }

  pub open spec fn entries_ok(self, k: CtxIds, n: nat) -> bool {
    forall |i: int| 0 <= i < self.ptrs().len() ==> #[trigger] self.entry_ok(k, i, n)
  }
}

pub struct WokenInv;

impl InvariantPredicate<CtxIds, Woken> for WokenInv {
  open spec fn inv(k: CtxIds, v: Woken) -> bool {
    v.tokens_ok(k) && v.entries_ok(k, v.n_seen.value())
  }
}

impl Woken {
  /// The executor names the new tasks among the entries from `n0` up to `n` to its log.
  proof fn log_new(tracked &mut self, k: CtxIds, tracked ids: &mut IdLog, n0: nat, n: nat)
    requires
      old(self).tokens_ok(k),
      old(self).entries_ok(k, n0),
      old(ids).id() == k.tasks,
      n0 <= n <= old(self).contents().len(),
    ensures
      logs_new(*old(ids), *final(ids), old(self).contents().subrange(n0 as int, n as int)),
      *final(self) == (Woken { entries: final(self).entries, ..*old(self) }),
      final(self).entries_ok(k, n),
    decreases n - n0,
  {
    let all = self.contents();
    if n == n0 {
      assert(forall |id: TID| !#[trigger] spawned_in(all.subrange(n0 as int, n as int), id));
    } else {
      self.log_new(k, ids, n0, (n - 1) as nat);
      let i = n - 1;
      let entry = all[i];
      let r = self.ptrs()[i]@.addr as nat;
      let before = *self;
      assert(self.entry_ok(k, i, (n - 1) as nat));
      let (s0, s1) = (all.subrange(n0 as int, n - 1), all.subrange(n0 as int, n as int));
      assert(s1 =~= s0.push(entry));
      let tracked QueueEntry { task, claim } = self.entries.tracked_remove(r);
      let tracked claim = match claim {
        Claim::New { owner, newcomer, id: NewId::Fresh(fresh) } => {
          Claim::New { owner, newcomer, id: NewId::Waiting(ids.log_spawn(fresh)) }
        },
        claim => claim,
      };
      self.entries.tracked_insert(r, QueueEntry { task, claim });
      assert forall |j: int| 0 <= j < self.ptrs().len() implies #[trigger] self.entry_ok(k, j, n) by {
        assert(before.entry_ok(k, j, (n - 1) as nat));
        if j < i { assert(old(self).differ(j, i)); }
        if j > i { assert(old(self).differ(i, j)); }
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

  /// All entries that the executor has seen are of live tasks or of logged new ones.
  proof fn lemma_names(tracked &self, tracked live: &LiveTasks, k: CtxIds)
    requires
      WokenInv::inv(k, *self),
      live.wf(),
      k == live.ids(),
      self.n_seen.value() == self.contents().len(),
    ensures
      live.names(self.contents()),
  {
    let queue = self.contents();
    self.lemma_names_up_to(live, k, queue.len());
    assert forall |i: int, j: int| 0 <= i < j < queue.len() implies (#[trigger] queue[i]).differs(#[trigger] queue[j]) by {
      assert(self.differ(i, j));
    }
  }

  proof fn lemma_names_up_to(tracked &self, tracked live: &LiveTasks, k: CtxIds, n: nat)
    requires
      WokenInv::inv(k, *self),
      live.wf(),
      k == live.ids(),
      self.n_seen.value() == self.contents().len(),
      n <= self.contents().len(),
    ensures
      forall |i: int| 0 <= i < n ==> live.names_one(#[trigger] self.contents()[i]),
    decreases n,
  {
    if n > 0 {
      self.lemma_names_up_to(live, k, (n - 1) as nat);
      let i = n - 1;
      assert(self.entry_ok(k, i, self.n_seen.value()));
      let ptr = self.ptrs()[i];
      let tracked e = self.entries.tracked_borrow(ptr@.addr as nat);
      match &e.claim {
        Claim::Woken { member, .. } => {
          member.agree(live.members());
          live.lemma_same_token(&e.task, ptr);
        },
        Claim::New { id: NewId::Waiting(waiting), .. } => { live.lemma_waiting(waiting); },
        _ => { },
      }
    }
  }

  /// The executor has just seen all entries, more than `before`.
  proof fn name_seen(tracked &mut self, tracked live: &LiveTasks, k: CtxIds, tracked ids: &mut IdLog, before: Woken)
    requires
      WokenInv::inv(k, before),
      before.n_seen.value() <= before.contents().len() == old(self).n_seen.value(),
      *old(self) == (Woken { n_seen: old(self).n_seen, ..before }),
      old(self).n_seen.instance_id() == before.n_seen.instance_id(),
      live.wf(),
      k == live.ids(),
      old(ids).id() == k.tasks,
    ensures
      WokenInv::inv(k, *final(self)),
      *final(self) == (Woken { entries: final(self).entries, ..*old(self) }),
      logs_new(*old(ids), *final(ids), before.contents().skip(before.n_seen.value() as int)),
      live.names(final(self).contents()),
  {
    let (n0, n) = (before.n_seen.value(), self.contents().len());
    assert forall |i: int, j: int| 0 <= i < j < self.ptrs().len() implies #[trigger] self.differ(i, j) by {
      assert(before.differ(i, j));
    }
    assert forall |i: int| 0 <= i < self.ptrs().len() implies #[trigger] self.entry_ok(k, i, n0) by {
      assert(before.entry_ok(k, i, n0));
    }
    self.log_new(k, ids, n0, n);
    assert(self.contents().subrange(n0 as int, n as int) =~= self.contents().skip(n0 as int));
    assert forall |i: int, j: int| 0 <= i < j < self.ptrs().len() implies #[trigger] self.differ(i, j) by {
      assert(old(self).differ(i, j));
    }
    self.lemma_names(live, k);
  }

  /// The first task, which the executor has seen, leaves.
  proof fn lemma_popped(k: CtxIds, old: Woken, new: Woken)
    requires
      WokenInv::inv(k, old),
      !*old.closed.value(),
      old.ptrs().len() > 0,
      old.n_seen.value() > 0,
      new.perm.id() == old.perm.id(),
      new.ptrs() == old.ptrs().subrange(1, old.ptrs().len() as int),
      new.set is Some && new.set->0.id() == old.set->0.id(),
      new.set->0@ == if old.contents()[0].spawned { old.set->0@ } else { old.set->0@.remove(old.contents()[0].addr) },
      new.queue.instance_id() == old.queue.instance_id(),
      new.contents() == old.contents().drop_first(),
      new.n_seen.instance_id() == old.n_seen.instance_id(),
      new.n_seen.value() == old.n_seen.value() - 1,
      new == (Woken {
        perm: new.perm, set: new.set, queue: new.queue, n_seen: new.n_seen,
        entries: old.entries.remove(old.contents()[0].addr), ..old
      }),
    ensures
      WokenInv::inv(k, new),
  {
    let n = old.n_seen.value();
    let (q0, q) = (old.contents(), new.contents());
    assert(old.entry_ok(k, 0, n));
    assert forall |i: int| 0 <= i < new.ptrs().len() implies #[trigger] new.entry_ok(k, i, (n - 1) as nat) by {
      assert(new.ptrs()[i] == old.ptrs()[i + 1] && q[i] == q0[i + 1]);
      assert(old.entry_ok(k, i + 1, n));
      assert(old.differ(0, i + 1));
    }
    assert forall |i: int, j: int| 0 <= i < j < new.ptrs().len() implies #[trigger] new.differ(i, j) by {
      assert(old.differ(i + 1, j + 1));
      assert(q[i] == q0[i + 1] && q[j] == q0[j + 1]);
    }
    assert forall |r: nat| #[trigger] new.set->0@.contains(r) implies
      exists |i: int| 0 <= i < new.ptrs().len() && (#[trigger] q[i]).addr == r && !q[i].spawned by {
      assert(old.set->0@.contains(r));
      let i = choose |i: int| 0 <= i < q0.len() && (#[trigger] q0[i]).addr == r && !q0[i].spawned;
      if i > 0 { assert(q[i - 1] == q0[i]); }
    }
  }

  /// A task that is not in the queue yet joins at the back.
  proof fn lemma_pushed(old: Woken, new: Woken, k: CtxIds, ptr: *mut TaskHeader, e: QueueEntry, entry: Entry)
    requires
      WokenInv::inv(k, old),
      !*old.closed.value(),
      forall |i: int| 0 <= i < old.contents().len() ==> (#[trigger] old.contents()[i]).differs(entry),
      old.n_seen.value() <= old.contents().len(),
      e.claim matches Claim::New { id, .. } ==> id is Fresh,
      e.wf(k, ptr, entry),
      new.perm.id() == old.perm.id(),
      new.ptrs() == old.ptrs().push(ptr),
      new.set is Some && new.set->0.id() == old.set->0.id(),
      new.set->0@ == if entry.spawned { old.set->0@ } else { old.set->0@.insert(entry.addr) },
      new.queue.instance_id() == old.queue.instance_id(),
      new.contents() == old.contents().push(entry),
      new == (Woken {
        perm: new.perm, set: new.set, queue: new.queue, entries: old.entries.insert(entry.addr, e), ..old
      }),
    ensures
      WokenInv::inv(k, new),
  {
    let n = old.ptrs().len() as int;
    let (q0, q) = (old.contents(), new.contents());
    let seen = old.n_seen.value();
    assert forall |i: int| 0 <= i < n implies #[trigger] q[i] == q0[i] by { }
    assert forall |i: int| 0 <= i < new.ptrs().len() implies #[trigger] new.entry_ok(k, i, seen) by {
      if i < n {
        assert(old.entry_ok(k, i, seen));
        assert(q0[i].differs(entry));
      }
    }
    assert forall |i: int, j: int| 0 <= i < j < new.ptrs().len() implies #[trigger] new.differ(i, j) by {
      if j < n { assert(old.differ(i, j)); } else { assert(q0[i].differs(entry)); }
    }
    assert forall |r: nat| #[trigger] new.set->0@.contains(r) implies
      exists |i: int| 0 <= i < new.ptrs().len() && (#[trigger] q[i]).addr == r && !q[i].spawned by {
      if !entry.spawned && r == entry.addr {
        assert(q[n].addr == r);
      } else {
        assert(old.set->0@.contains(r));
        let i = choose |i: int| 0 <= i < n && (#[trigger] q0[i]).addr == r && !q0[i].spawned;
        assert(q[i].addr == r);
      }
    }
  }

  /// If the task at `ptr` is in the queue, its entry names it.
  proof fn lemma_entry_of(tracked &self, k: CtxIds, tracked task: &RefToken, ptr: *mut TaskHeader, i: int)
    requires
      WokenInv::inv(k, *self),
      task.wf(ptr),
      0 <= i < self.contents().len(),
      self.contents()[i].addr == ptr@.addr,
    ensures
      self.contents()[i].id == task.header().id@,
      self.entries.contains_key(ptr@.addr as nat),
      self.entries[ptr@.addr as nat].wf(k, ptr, self.contents()[i]),
      self.entries[ptr@.addr as nat].task.token.instance_id() == task.token.instance_id(),
  {
    assert(self.entry_ok(k, i, self.n_seen.value()));
    let tracked other = self.entries.tracked_borrow(ptr@.addr as nat);
    same_address_same_task(task.header_perm(), other.task.header_perm());
  }

  /// Whoever has the ticket of a task knows that the task is not in the queue. Lists it there;
  /// the entry must follow.
  proof fn list(
    tracked &mut self,
    k: CtxIds,
    tracked flags: &mut Flags,
    tracked task: &RefToken,
    ptr: *mut TaskHeader,
    tracked ticket: TaskSm::ticket,
  ) -> (tracked r: TaskSm::ticket)
    requires
      WokenInv::inv(k, *old(self)),
      !*old(self).closed.value(),
      task.wf(ptr),
      k == task.header().ctx.ids(),
      ticket.instance_id() == task.token.instance_id(),
      ticket.value() is None,
      old(flags).agrees_but_state(task.flags_key()),
    ensures
      *final(self) == (Woken { set: final(self).set, ..*old(self) }),
      final(self).set is Some && final(self).set->0.id() == k.queue.set,
      final(self).set->0@ == old(self).set->0@.insert(ptr@.addr as nat),
      forall |i: int| 0 <= i < old(self).contents().len() ==> (#[trigger] old(self).contents()[i]).addr != ptr@.addr,
      final(flags).agrees_but_state(task.flags_key()),
      final(flags).keeps(*old(flags)),
      final(flags).holder.value() == Some(r.value()),
      r.instance_id() == task.token.instance_id(),
      r.value() == Some(Place::Listed(k.queue.set)),
  {
    let tracked mut ticket = ticket;
    let r = ptr@.addr as nat;
    let queue = self.contents();
    if exists |i: int| 0 <= i < queue.len() && (#[trigger] queue[i]).addr == r {
      let i = choose |i: int| 0 <= i < queue.len() && (#[trigger] queue[i]).addr == r;
      self.lemma_entry_of(k, task, ptr, i);
      match &self.entries.tracked_borrow(r).claim {
        Claim::Woken { ticket: other, .. } => { ticket.unique(other); },
        Claim::New { newcomer, .. } => { task.shared.sm.newcomer_has_no_ticket(ticket.value(), &ticket, newcomer); },
      }
      assert(false);
    }
    let tracked mut set = self.set.tracked_take();
    assert(!set@.contains(r));
    let tracked ticket = flags.enter(task.flags_key(), &task.shared.sm, ticket, &mut set);
    self.set = Some(set);
    ticket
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

/// The new tasks among `joined` are in `ids` too.
pub open spec fn logs_new(old: IdLog, ids: IdLog, joined: Seq<Entry>) -> bool {
  &&& ids.id() == old.id()
  &&& forall |id: TID| #[trigger] ids@.contains(id) <==> old@.contains(id) || spawned_in(joined, id)
  &&& forall |id: TID| #[trigger] spawned_in(joined, id) ==> !old@.contains(id)
}

/// After a look the executor knows all entries, and its log may name what is new.
pub open spec fn looked(live: &LiveTasks, old_seen: Seen, old_ids: IdLog, seen: Seen, ids: IdLog) -> bool {
  &&& seen.extends(old_seen)
  &&& live.names(seen.queue)
  &&& logs_new(old_ids, ids, seen.fresh(old_seen))
}

/// A new, empty queue that no executor has yet.
pub struct QueueParts {
  cell: PCell<VecDeque<TaskPtr>>,
  closed: PCell<bool>,
  tokens: Tracked<Woken>,
  log: Tracked<QueueLog>,
}

impl QueueParts {
  pub closed spec fn ids(self) -> QueueIds {
    let t = self.tokens@;
    QueueIds { cell: self.cell.id(), closed: self.closed.id(), set: t.set->0.id(), sm: t.sm.id() }
  }

  pub closed spec fn wf(self) -> bool {
    &&& forall |k: CtxIds| k.queue == self.ids() ==> #[trigger] WokenInv::inv(k, self.tokens@)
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
    let (cell, Tracked(perm)) = PCell::new(VecDeque::new());
    let (closed, Tracked(closed_perm)) = PCell::new(false);
    let tracked (set, _) = TaskSet::new(Set::empty());
    let tracked (Tracked(sm), Tracked(log), Tracked(queue), Tracked(n_seen), Tracked(seen), _, _, _, _, Tracked(sleep)) =
      QueueSm::Instance::initialize();
    let tracked sleep = SleepToken::new(sm.clone(), sleep);
    let tracked log = QueueLog::new(sm.clone(), log);
    let tracked tokens = Woken {
      perm, closed: closed_perm, set: Some(set), entries: Map::tracked_empty(), sm, queue, n_seen, seen: None, gone: None,
    };
    (QueueParts { cell, closed, tokens: Tracked(tokens), log: Tracked(log) }, Tracked(seen), Tracked(sleep))
  }
}

pub struct WokenQueue {
  lock: Mutex<CtxIds, Woken, WokenInv>,
  cell: PCell<VecDeque<TaskPtr>>,
  /// Set when the executor goes away. A task that joined after that would never be dropped.
  closed: PCell<bool>,
  log: Tracked<QueueLog>,
  /// Here because a `WakeCtx`, which every task has, gives access to this struct.
  ids: Tracked<IdSource>,
}

/// The queue while the caller has the lock.
pub struct Locked<'a> {
  queue: &'a WokenQueue,
  held: Held<'a, CtxIds, Woken, WokenInv>,
  tokens: Tracked<Woken>,
}

impl WokenQueue {
  #[verifier::type_invariant]
  spec fn wf(self) -> bool {
    &&& self.cell.id() == self.key().queue.cell
    &&& self.closed.id() == self.key().queue.closed
    &&& self.log@.id() == self.key().queue.sm
    &&& self.ids@.id() == self.key().tasks
  }

  /// Where the step that wins a wake is logged.
  #[inline(always)]
  pub(super) fn log(&self) -> (r: Tracked<&QueueLog>)
    ensures r@.id() == self.key().queue.sm,
  {
    proof { use_type_invariant(self); }
    Tracked(self.log.borrow())
  }

  /// What the log of the queue is now, for `Executor::tick`. Costs nothing at run time.
  #[inline(always)]
  pub fn note_log(&self) -> (r: Tracked<QueueSm::logged>)
    ensures r@.instance_id() == self.key().queue.sm,
  {
    let Tracked(log) = self.log();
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
    let QueueParts { cell, closed, tokens, log } = parts;
    WokenQueue { lock: Mutex::new(k, tokens), cell, closed, log, ids }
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

  /// Puts a new task at the back. Gives it back only if the executor is gone, and shows that it is.
  pub fn push_new(&self, new: NewTask) -> (r: Result<Tracked<QueueSm::joined>, (NewTask, Tracked<QueueSm::closed>)>)
    requires
      self.key() == new.ctx_ids(),
    ensures
      match r {
        Ok(joined) => joined@.instance_id() == self.key().queue.sm,
        Err((back, gone)) => back == new && gone@.instance_id() == self.key().queue.sm,
      },
  {
    let mut locked = self.lock();
    if locked.is_closed() {
      let gone = locked.gone();
      locked.unlock();
      return Err((new, gone));
    }
    let joined = locked.push_new(new);
    locked.unlock();
    Ok(joined)
  }

  /// Puts a task at the back whose wake was won. `ticket`: with whoever won. `slot`: shows that the
  /// log says so. Drops the reference if the executor is gone; the task then stays queued, so that
  /// later wakes do nothing.
  pub(super) fn push_woken(
    &self,
    task: TaskRef,
    Tracked(ticket): Tracked<TaskSm::ticket>,
    Tracked(member): Tracked<GhostSingleton<nat>>,
    Tracked(slot): Tracked<QueueSm::on_the_way>,
  ) -> (r: Result<Tracked<QueueSm::joined>, Tracked<QueueSm::closed>>)
    requires
      task.accepted(),
      self.key() == task.ctx_ids(),
      ticket.instance_id() == task.ticket_issuer() && ticket.value() == Some(Place::Sent),
      member.id() == self.key().members && member@ == task@,
      slot.instance_id() == self.key().queue.sm && slot.value() == task.id(),
    ensures
      match r {
        Ok(joined) => joined@.instance_id() == self.key().queue.sm
          && joined@.value() == (Entry { addr: task@, id: task.id(), spawned: false }).joined(),
        Err(gone) => gone@.instance_id() == self.key().queue.sm,
      },
  {
    let mut locked = self.lock();
    if locked.is_closed() {
      let gone = locked.gone();
      locked.unlock();
      return Err(gone);
    }
    proof { task.lemma_token(); }
    let (ptr, Tracked(token)) = task.into_parts();
    let ghost before = locked.tokens@;
    let tracked shared = token.shared.dup();
    assert(shared.wf(token.token.element()));
    let tracked mut listed = None;
    open_atomic_invariant!(shared.flags.borrow() => flags => {
      proof {
        shared.sm.ticket_means_woken(ticket.value(), &flags.state, &ticket, &flags.holder);
        let tracked ticket = flags.arrive(token.flags_key(), &shared.sm, ticket);
        listed = Some(locked.tokens.borrow_mut().list(self.key(), &mut flags, &token, ptr, ticket));
      }
    });
    let joined = locked.push(ptr, Tracked(token), Tracked(listed.tracked_unwrap()), Tracked(member), Tracked(slot), Ghost(before));
    locked.unlock();
    Ok(joined)
  }

  /// `push_woken` for the executor after a poll in which the task was woken. `turn` lists the
  /// ticket until the task is in the queue.
  pub(super) fn requeue(
    &self,
    ptr: *mut TaskHeader,
    Tracked(task): Tracked<RefToken>,
    Tracked(ticket): Tracked<TaskSm::ticket>,
    Tracked(member): Tracked<GhostSingleton<nat>>,
    Tracked(slot): Tracked<QueueSm::on_the_way>,
    Tracked(turn): Tracked<&mut TaskSet>,
    Tracked(seen): Tracked<&mut QueueSm::seen>,
  )
    requires
      task.wf(ptr) && task.accepted is Some,
      self.key() == task.header().ctx.ids(),
      ticket.instance_id() == task.token.instance_id(),
      ticket.value() == Some(Place::Listed(old(turn).id())),
      member.id() == self.key().members && member@ == ptr@.addr,
      slot.instance_id() == self.key().queue.sm && slot.value() == task.header().id@,
      old(seen).instance_id() == self.key().queue.sm,
    ensures
      *final(seen) == *old(seen),
      final(turn).id() == old(turn).id(),
      final(turn)@ == old(turn)@.remove(ptr@.addr as nat),
  {
    let mut locked = self.lock();
    proof { locked.lemma_open(seen); }
    let ghost before = locked.tokens@;
    let tracked shared = task.shared.dup();
    assert(shared.wf(task.token.element()));
    let tracked mut listed = None;
    open_atomic_invariant!(shared.flags.borrow() => flags => {
      proof {
        shared.sm.ticket_means_woken(ticket.value(), &flags.state, &ticket, &flags.holder);
        let tracked ticket = flags.leave(task.flags_key(), &shared.sm, ticket, turn);
        listed = Some(locked.tokens.borrow_mut().list(self.key(), &mut flags, &task, ptr, ticket));
      }
    });
    let _ = locked.push(ptr, Tracked(task), Tracked(listed.tracked_unwrap()), Tracked(member), Tracked(slot), Ghost(before));
    locked.unlock();
  }

  /// Closes and empties the queue of an executor that goes away. Its tasks are cancelled and
  /// leave `live`; new ones come back, for the caller to drop. Frees the queue's memory too,
  /// which a `PCell` does not.
  pub fn shut_down(
    &self,
    Tracked(seen): Tracked<&mut QueueSm::seen>,
    Tracked(live): Tracked<&mut TaskSet>,
    Tracked(members): Tracked<&mut TaskSet>,
    new: &mut Vec<LiveTask>,
  )
    requires
      old(seen).instance_id() == self.key().queue.sm,
      old(live).id() == self.key().live,
      old(members).id() == self.key().members,
    ensures
      final(live).id() == old(live).id(),
      final(members).id() == old(members).id(),
  {
    let mut locked = self.lock();
    proof { locked.lemma_open(seen); }
    let ghost k = self.key();
    let (mut ptrs, Tracked(entries), Tracked(set)) = locked.close(Tracked(seen));
    locked.unlock();
    let ghost n0 = ptrs@.len();
    let tracked mut entries = entries;
    let tracked mut set = set;
    loop
      invariant
        live.id() == k.live && live.id() == old(live).id(),
        members.id() == k.members && members.id() == old(members).id(),
        set.id() == k.queue.set,
        forall |i: int| 0 <= i < ptrs@.len() ==> has_entry(entries, k, #[trigger] ptrs@[i]),
        forall |i: int, j: int| 0 <= i < j < ptrs@.len() ==> (#[trigger] ptrs@[i])@.addr != (#[trigger] ptrs@[j])@.addr,
      decreases ptrs@.len(),
    {
      let ghost before = ptrs@;
      let ghost before_entries = entries;
      let Some(TaskPtr { ptr }) = ptrs.pop_front() else { return; };
      let ghost r = ptr@.addr as nat;
      assert(before[0] == ptr);
      assert(has_entry(entries, k, before[0]));
      let tracked QueueEntry { task, claim } = entries.tracked_remove(r);
      let tracked shared = task.shared.dup();
      let ghost bk = TaskShared::flags_key(task.token.element(), shared.sm.id());
      assert(shared.wf(task.token.element()));
      let tracked mut owner = None;
      let flags;
      {
        let header = ptr_ref(ptr, Tracked(task.header_perm()));
        open_atomic_invariant!(shared.flags.borrow() => local => {
          // Nobody else changes the state: the task is queued or new, and a wake adds nothing.
          flags = header.flags.swap(Tracked(&mut local.perm), DONE);
          proof {
            match claim {
              Claim::Woken { ticket, member } => {
                shared.sm.ticket_means_woken(ticket.value(), &local.state, &ticket, &local.holder);
                live.delete_singleton(local.live.tracked_take());
                members.delete_singleton(member);
                let tracked ticket = local.leave(bk, &shared.sm, ticket, &mut set);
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
      }
      if flags == NEW {
        new.push(LiveTask::new(ptr, Tracked(owner.tracked_unwrap())));
      }
      drop_ref(ptr, Tracked(task));
      assert forall |i: int| 0 <= i < ptrs@.len() implies has_entry(entries, k, #[trigger] ptrs@[i]) by {
        assert(ptrs@[i] == before[i + 1]);
        assert(before[0]@.addr != before[i + 1]@.addr);
        assert(has_entry(before_entries, k, before[i + 1]));
        let a = before[i + 1]@.addr as nat;
        assert(entries[a] == before_entries[a]);
        let e = choose |e: Entry| #[trigger] before_entries[a].wf(k, before[i + 1], e);
        assert(entries[a].wf(k, ptrs@[i], e));
      }
      assert forall |i: int, j: int| 0 <= i < j < ptrs@.len() implies (#[trigger] ptrs@[i])@.addr != (#[trigger] ptrs@[j])@.addr by {
        assert(ptrs@[i] == before[i + 1] && ptrs@[j] == before[j + 1]);
      }
    }
  }
}

impl Locked<'_> {
  pub closed spec fn wf(self) -> bool {
    &&& self.held.constant() == self.queue.key()
    &&& WokenInv::inv(self.queue.key(), self.tokens@)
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
    self.queue.cell.borrow(Tracked(&self.tokens.borrow().perm)).len()
  }

  #[inline(always)]
  fn is_closed(&self) -> (r: bool)
    requires self.wf(),
    ensures r == self.closed(),
  {
    proof { use_type_invariant(self.queue); }
    *self.queue.closed.borrow(Tracked(&self.tokens.borrow().closed))
  }

  /// Costs nothing at run time.
  #[inline(always)]
  fn gone(&self) -> (r: Tracked<QueueSm::closed>)
    requires
      self.wf(),
      self.closed(),
    ensures
      r@.instance_id() == self.key().queue.sm,
  {
    Tracked(self.tokens.borrow().gone.tracked_borrow().clone())
  }

  proof fn lemma_open(tracked &self, tracked seen: &mut QueueSm::seen)
    requires
      self.wf(),
      old(seen).instance_id() == self.key().queue.sm,
    ensures
      *final(seen) == *old(seen),
      !self.closed(),
  {
    self.tokens.borrow().lemma_open(self.queue.key(), seen);
  }

  /// The executor sees all that is in the queue and its log, and names it to its own log. Costs
  /// nothing at run time.
  #[inline(always)]
  pub fn look(
    &mut self,
    live: &LiveTasks,
    Tracked(seen): Tracked<&mut QueueSm::seen>,
    Tracked(ids): Tracked<&mut IdLog>,
  )
    requires
      old(self).wf(),
      live.wf(),
      old(self).key() == live.ids(),
      old(ids).id() == live.ids().tasks,
      old(seen).instance_id() == live.ids().queue.sm,
    ensures
      final(self).wf(),
      final(self).key() == old(self).key(),
      final(self).contents() == old(self).contents(),
      final(seen).instance_id() == old(seen).instance_id(),
      final(seen).value().queue == final(self).contents(),
      looked(live, old(seen).value(), *old(ids), final(seen).value(), *final(ids)),
  {
    proof { use_type_invariant(self.queue); }
    let Tracked(log) = self.queue.log();
    let ghost k = self.queue.key();
    open_atomic_invariant!(log.inv() => log => {
      proof {
        let tracked woken = self.tokens.borrow_mut();
        let before = *woken;
        woken.sm.now_extends_seen(&log, &woken.queue, seen);
        woken.sm.seen_agrees(&woken.queue, &woken.n_seen, seen);
        woken.sm.look(&log, &woken.queue, &mut woken.n_seen, seen);
        woken.name_seen(live, k, ids, before);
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
    live: &LiveTasks,
    Tracked(seen): Tracked<&mut QueueSm::seen>,
    Tracked(ids): Tracked<&mut IdLog>,
    Tracked(sleep): Tracked<&mut SleepToken>,
    Tracked(earlier): Tracked<&QueueSm::logged>,
  )
    requires
      old(self).wf(),
      live.wf(),
      old(self).key() == live.ids(),
      old(ids).id() == live.ids().tasks,
      old(seen).instance_id() == live.ids().queue.sm,
      old(sleep).id() == live.ids().queue.sm,
      old(sleep)@.stage is Asleep,
      earlier.instance_id() == live.ids().queue.sm,
    ensures
      final(self).wf(),
      final(self).key() == old(self).key(),
      final(self).contents() == old(self).contents(),
      final(seen).instance_id() == old(seen).instance_id(),
      final(seen).value().queue == final(self).contents(),
      looked(live, old(seen).value(), *old(ids), final(seen).value(), *final(ids)),
      final(sleep).id() == old(sleep).id(),
      final(sleep)@ == (Sleep { stage: SleepStage::Awake, n_over: old(sleep)@.n_over + 1 }),
      earlier.element().is_prefix_of(final(seen).value().log),
  {
    proof { use_type_invariant(self.queue); }
    let Tracked(log) = self.queue.log();
    let ghost k = self.queue.key();
    open_atomic_invariant!(log.inv() => log => {
      proof {
        let tracked woken = self.tokens.borrow_mut();
        let before = *woken;
        woken.sm.grew_since(earlier.element(), &log, earlier);
        woken.sm.now_extends_seen(&log, &woken.queue, seen);
        woken.sm.seen_agrees(&woken.queue, &woken.n_seen, seen);
        sleep.wake_up(&log, &woken.queue, &mut woken.n_seen, seen);
        woken.name_seen(live, k, ids, before);
      }
    });
  }

  /// Takes out the first task for a poll. The executor has just looked. `turn` lists the task's ticket
  /// from now on, unless it is new.
  pub fn pop_front(
    &mut self,
    live: &LiveTasks,
    Tracked(seen): Tracked<&mut QueueSm::seen>,
    Tracked(turn): Tracked<&mut TaskSet>,
  ) -> (r: Option<Popped>)
    requires
      old(self).wf(),
      live.wf(),
      old(self).key() == live.ids(),
      old(seen).instance_id() == live.ids().queue.sm,
      old(seen).value().queue == old(self).contents(),
      live.names(old(self).contents()),
      old(turn).id() == live.ids().turn,
      old(turn)@ == Set::<nat>::empty(),
    ensures
      final(self).wf(),
      final(self).key() == old(self).key(),
      final(turn).id() == old(turn).id(),
      final(seen).instance_id() == old(seen).instance_id(),
      match r {
        Some(p) => {
          let queue = old(seen).value().queue;
          &&& queue.len() > 0 && queue[0] == p.entry()
          &&& final(seen).value() == (Seen { log: old(seen).value().log, queue: queue.drop_first(), over: old(seen).value().over })
          &&& match p {
            Popped::Woken(t) => t.ctx_ids() == live.ids()
              && t.holder() == Some(Place::Listed(final(turn).id()))
              && final(turn)@ == old(turn)@.insert(t@),
            Popped::New(new) => new.ctx_ids() == live.ids() && *final(turn) == *old(turn),
          }
        },
        None => old(seen).value().queue.len() == 0 && *final(seen) == *old(seen) && *final(turn) == *old(turn),
      },
  {
    proof { use_type_invariant(self.queue); }
    let ghost k = self.queue.key();
    proof {
      let tracked woken = self.tokens.borrow_mut();
      woken.lemma_open(k, seen);
      woken.sm.seen_agrees(&woken.queue, &woken.n_seen, seen);
    }
    let ghost old_woken = self.tokens@;
    let TaskPtr { ptr } = self.queue.cell.borrow_mut(Tracked(&mut self.tokens.borrow_mut().perm)).pop_front()?;
    let ghost r = ptr@.addr as nat;
    assert(old_woken.entry_ok(k, 0, old_woken.n_seen.value()));
    assert(old_woken.ptrs()[0] == ptr);
    assert(live.names_one(old_woken.contents()[0]));
    let tracked QueueEntry { task, claim } = self.tokens.borrow_mut().entries.tracked_remove(r);
    let tracked shared = task.shared.dup();
    let ghost bk = TaskShared::flags_key(task.token.element(), shared.sm.id());
    assert(shared.wf(task.token.element()));
    let tracked mut woken_parts = None;
    let tracked mut new_parts = None;
    let flags;
    {
      let header = ptr_ref(ptr, Tracked(task.header_perm()));
      open_atomic_invariant!(shared.flags.borrow() => local => {
        flags = header.flags.load(Tracked(&local.perm));
        proof {
          match claim {
            Claim::Woken { ticket, member } => {
              shared.sm.ticket_means_woken(ticket.value(), &local.state, &ticket, &local.holder);
              live.lemma_same_token(&task, ptr);
              let tracked mut set = self.tokens.borrow_mut().set.tracked_take();
              let tracked t = local.leave(bk, &shared.sm, ticket, &mut set);
              self.tokens.borrow_mut().set = Some(set);
              let tracked ticket = local.enter(bk, &shared.sm, t, turn);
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
    }
    proof {
      let tracked woken = self.tokens.borrow_mut();
      woken.sm.take_first(&mut woken.queue, &mut woken.n_seen, seen);
      Woken::lemma_popped(k, old_woken, *woken);
    }
    if flags == NEW {
      let tracked (owner, newcomer, waiting) = new_parts.tracked_unwrap();
      Some(Popped::New(NewParts::from_entry(ptr, Tracked(task), Tracked(owner), Tracked(newcomer), Tracked(waiting))))
    } else {
      let tracked (ticket, member) = woken_parts.tracked_unwrap();
      Some(Popped::Woken(Turn::new(TaskRef::from_raw(ptr, Tracked(task)), Tracked(ticket), Tracked(member))))
    }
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
    let (ptr, Tracked(task), Tracked(owner), Tracked(newcomer), Tracked(fresh)) = new.into_parts();
    let ghost k = self.queue.key();
    let ghost entry = Entry { addr: ptr@.addr as nat, id: task.header().id@, spawned: true };
    let ghost before = self.tokens@;
    let tracked mut fresh = fresh;
    let tracked mut newcomer = newcomer;
    proof {
      let queue = before.contents();
      let tracked woken = self.tokens.borrow();
      woken.sm.count_is_bounded(&woken.queue, &woken.n_seen);
      if exists |i: int| 0 <= i < queue.len() && !(#[trigger] queue[i]).differs(entry) {
        let i = choose |i: int| 0 <= i < queue.len() && !(#[trigger] queue[i]).differs(entry);
        assert(before.entry_ok(k, i, before.n_seen.value()));
        if queue[i].addr == entry.addr {
          woken.lemma_entry_of(k, &task, ptr, i);
          match &woken.entries.tracked_borrow(entry.addr).claim {
            Claim::Woken { ticket, .. } => { task.shared.sm.newcomer_has_no_ticket(ticket.value(), ticket, &newcomer); },
            Claim::New { newcomer: other, .. } => { newcomer.unique(other); },
          }
        } else {
          match &woken.entries.tracked_borrow(queue[i].addr).claim {
            Claim::New { id: NewId::Fresh(other), .. } => { fresh.unique(other); },
            Claim::New { id: NewId::Waiting(other), .. } => {
              self.queue.ids.borrow().lemma_fresh_is_not_waiting(&fresh, other);
            },
            Claim::Woken { .. } => { },
          }
        }
        assert(false);
      }
    }
    self.queue.cell.borrow_mut(Tracked(&mut self.tokens.borrow_mut().perm)).push_back(TaskPtr { ptr });
    let Tracked(log) = self.queue.log();
    let tracked mut joined = None;
    let tracked e = QueueEntry { task, claim: Claim::New { owner, newcomer, id: NewId::Fresh(fresh) } };
    open_atomic_invariant!(log.inv() => log => {
      proof {
        let tracked woken = self.tokens.borrow_mut();
        joined = Some(woken.sm.join_new(entry, &mut log, &mut woken.queue));
      }
    });
    proof {
      let tracked woken = self.tokens.borrow_mut();
      let ghost e0 = e;
      woken.entries.tracked_insert(entry.addr, e);
      Woken::lemma_pushed(before, *woken, k, ptr, e0, entry);
    }
    Tracked(joined.tracked_unwrap())
  }

  /// Puts a task at the back, whose ticket `Woken::list` has just listed. `before`: as it was before.
  #[inline(always)]
  fn push(
    &mut self,
    ptr: *mut TaskHeader,
    Tracked(task): Tracked<RefToken>,
    Tracked(ticket): Tracked<TaskSm::ticket>,
    Tracked(member): Tracked<GhostSingleton<nat>>,
    Tracked(slot): Tracked<QueueSm::on_the_way>,
    Ghost(before): Ghost<Woken>,
  ) -> (r: Tracked<QueueSm::joined>)
    requires
      old(self).held_ok(),
      WokenInv::inv(old(self).key(), before),
      !*before.closed.value(),
      old(self).woken() == (Woken { set: old(self).woken().set, ..before }),
      old(self).woken().set is Some && old(self).woken().set->0.id() == old(self).key().queue.set,
      old(self).woken().set->0@ == before.set->0@.insert(ptr@.addr as nat),
      forall |i: int| 0 <= i < before.contents().len() ==> (#[trigger] before.contents()[i]).addr != ptr@.addr,
      task.wf(ptr) && task.accepted is Some && task.header().ctx.ids() == old(self).key(),
      ticket.instance_id() == task.token.instance_id(),
      ticket.value() == Some(Place::Listed(old(self).key().queue.set)),
      member.id() == old(self).key().members && member@ == ptr@.addr,
      slot.instance_id() == old(self).key().queue.sm && slot.value() == task.header().id@,
    ensures
      final(self).wf(),
      final(self).key() == old(self).key(),
      r@.instance_id() == old(self).key().queue.sm,
      r@.value() == (Entry { addr: ptr@.addr as nat, id: task.header().id@, spawned: false }).joined(),
  {
    proof { use_type_invariant(self.queue); }
    let ghost k = self.queue.key();
    let ghost entry = Entry { addr: ptr@.addr as nat, id: task.header().id@, spawned: false };
    proof {
      let tracked woken = self.tokens.borrow();
      woken.sm.count_is_bounded(&woken.queue, &woken.n_seen);
    }
    self.queue.cell.borrow_mut(Tracked(&mut self.tokens.borrow_mut().perm)).push_back(TaskPtr { ptr });
    let Tracked(log) = self.queue.log();
    let tracked mut joined = None;
    open_atomic_invariant!(log.inv() => log => {
      proof {
        let tracked woken = self.tokens.borrow_mut();
        joined = Some(woken.sm.join_woken(entry, slot.key(), &mut log, &mut woken.queue, slot));
      }
    });
    proof {
      let tracked woken = self.tokens.borrow_mut();
      let tracked e = QueueEntry { task, claim: Claim::Woken { ticket, member } };
      let ghost e0 = e;
      woken.entries.tracked_insert(entry.addr, e);
      Woken::lemma_pushed(before, *woken, k, ptr, e0, entry);
    }
    Tracked(joined.tracked_unwrap())
  }

  closed spec fn held_ok(self) -> bool {
    self.held.constant() == self.queue.key()
  }

  closed spec fn woken(self) -> Woken {
    self.tokens@
  }

  /// Takes everything out. No task joins from now on.
  fn close(&mut self, Tracked(seen): Tracked<&mut QueueSm::seen>)
    -> (r: (VecDeque<TaskPtr>, Tracked<Map<nat, QueueEntry>>, Tracked<TaskSet>))
    requires
      old(self).wf(),
      !old(self).closed(),
      old(seen).instance_id() == old(self).key().queue.sm,
    ensures
      final(self).wf(),
      final(self).key() == old(self).key(),
      r.2@.id() == old(self).key().queue.set,
      forall |i: int| 0 <= i < r.0@.len() ==> has_entry(r.1@, old(self).key(), #[trigger] r.0@[i]),
      forall |i: int, j: int| 0 <= i < j < r.0@.len() ==> (#[trigger] r.0@[i])@.addr != (#[trigger] r.0@[j])@.addr,
  {
    proof { use_type_invariant(self.queue); }
    let ghost k = self.queue.key();
    let ghost before = self.tokens@;
    let empty = VecDeque::new();
    let ptrs = self.queue.cell.replace(Tracked(&mut self.tokens.borrow_mut().perm), empty);
    self.queue.closed.write(Tracked(&mut self.tokens.borrow_mut().closed), true);
    let Tracked(log) = self.queue.log();
    let tracked mut entries = Map::tracked_empty();
    open_atomic_invariant!(log.inv() => log => {
      proof {
        let tracked woken = self.tokens.borrow_mut();
        // The queue keeps the executor's token, which gets a useless one.
        let tracked (_, _, _, _, Tracked(mut other), _, _, _, _, _) = QueueSm::Instance::initialize();
        vstd::modes::tracked_swap(seen, &mut other);
        let tracked gone = woken.sm.take_all(&log, &mut woken.queue, &mut woken.n_seen, &mut other);
        woken.seen = Some(other);
        woken.gone = Some(gone);
        vstd::modes::tracked_swap(&mut entries, &mut woken.entries);
      }
    });
    let tracked set = self.tokens.borrow_mut().set.tracked_take();
    proof {
      assert forall |i: int| 0 <= i < ptrs@.len() implies has_entry(entries, k, #[trigger] ptrs@[i]) by {
        assert(before.entry_ok(k, i, before.n_seen.value()));
      }
      assert forall |i: int, j: int| 0 <= i < j < ptrs@.len() implies (#[trigger] ptrs@[i])@.addr != (#[trigger] ptrs@[j])@.addr by {
        assert(before.differ(i, j));
        assert(before.entry_ok(k, i, before.n_seen.value()) && before.entry_ok(k, j, before.n_seen.value()));
      }
    }
    (ptrs, Tracked(entries), Tracked(set))
  }
}

}
