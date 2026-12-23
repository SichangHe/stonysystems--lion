//! 🧑 "we should put the task and the future in the same allocation"
//! 🧑 "Some sort of arc thing by hand."
//! One system allocation per task: a header with the reference count and the flags the
//! executor needs, then the future.
//!
//! `TaskRef` is a thin counted pointer to it, for wakers. `Turn` is a `TaskRef` with the
//! right to poll the task now. `LiveTasks` owns the futures.
//! `task_state` says how these fit together, `task_raw` holds the trusted leaves.

use std::future::Future;
use std::sync::Arc;
use vstd::atomic::PAtomicUsize;
use vstd::cell::pcell::PCell;
use vstd::invariant::InvariantPredicate;
use vstd::prelude::*;
use vstd::raw_ptr::ptr_ref;
use vstd::resource::set::GhostSingleton;
use vstd::thread::{IsThread, ThreadId};
use vstd::tokens::{InstanceId, UniqueValueToken, ValueToken, ElementToken};
use vstd::{open_atomic_invariant, open_local_invariant};
use super::task_raw::*;
use super::task_state::*;
use super::queues::{QueueSm, WokenEntry, WokenQueue};
use super::waker::{CtxIds, WakeQueue};
use super::{PollResult, WakeCtx};
use crate::tls;

verus! {

pub tracked struct RefToken {
  pub tracked shared: TaskShared,
  pub tracked token: TaskSm::refs,
}

impl RefToken {
  pub open spec fn header(self) -> TaskHeader {
    self.token.element().value()
  }

  pub open spec fn wf(self, ptr: *mut TaskHeader) -> bool {
    &&& self.token.element().ptr() == ptr
    &&& self.token.element().is_init()
    &&& self.token.instance_id() == self.shared.sm.id()
    &&& self.shared.wf(self.token.element())
  }

  pub proof fn header_perm(tracked &self) -> (tracked r: &HeaderPerm)
    requires self.token.instance_id() == self.shared.sm.id(),
    ensures *r == self.token.element(),
  {
    self.shared.sm.ref_guards_header(self.token.element(), &self.token)
  }
}

/// One counted reference.
pub struct TaskRef {
  ptr: *mut TaskHeader,
  token: Tracked<RefToken>,
}

/// The allocation's address, unique among tasks that some reference still points to.
impl View for TaskRef {
  type V = nat;

  closed spec fn view(&self) -> nat {
    self.ptr@.addr as nat
  }
}

impl TaskRef {
  #[verifier::type_invariant]
  spec fn wf(self) -> bool {
    self.token@.wf(self.ptr)
  }

  pub closed spec fn ptr(self) -> *mut TaskHeader {
    self.ptr
  }

  pub closed spec fn sm_id(self) -> InstanceId {
    self.token@.token.instance_id()
  }

  closed spec fn spec_header(self) -> TaskHeader {
    self.token@.header()
  }

  pub closed spec fn ref_token(self) -> RefToken {
    self.token@
  }

  pub closed spec fn vtable(self) -> &'static TaskVTable {
    self.spec_header().vtable
  }

  /// Trusted glue makes up the token: see `from_waker_data`.
  pub(super) fn from_raw(ptr: *mut TaskHeader, token: Tracked<RefToken>) -> (r: Self)
    requires
      token@.wf(ptr),
    ensures
      r.ptr() == ptr,
      r@ == ptr@.addr,
      r.ref_token() == token@,
      r.sm_id() == token@.token.instance_id(),
  {
    TaskRef { ptr, token }
  }

  #[inline(always)]
  pub(super) fn raw(&self) -> (r: *mut TaskHeader)
    ensures r == self.ptr(),
  {
    self.ptr
  }

  #[inline(always)]
  fn header(&self) -> (r: &TaskHeader)
    ensures *r == self.spec_header(),
  {
    proof { use_type_invariant(self); }
    ptr_ref(self.ptr, Tracked(self.token.borrow().header_perm()))
  }

  /// One step of a wake, with the task's invariant open. Returns whether the task was idle, so
  /// that the caller must queue it.
  #[inline(always)]
  fn note_wake(
    header: &TaskHeader,
    Tracked(sm): Tracked<&TaskSm::Instance>,
    Tracked(local): Tracked<&mut Local>,
    Ghost(k): Ghost<LocalInvKey>,
  ) -> (r: (bool, Tracked<Option<WakeNoted>>))
    requires
      header.state.id() == k.state,
      sm.id() == k.sm_id,
      LocalInv::inv(k, *old(local)),
    ensures
      LocalInv::inv(k, *final(local)),
      r.0 ==> *final(local) == *old(local) && old(local).state.value() is Idle,
      !r.0 ==> (r.1@ matches Some(noted) && noted.sm_id() == k.sm_id),
    opens_invariants none
    no_unwind
  {
    match header.state.read(Tracked(&local.state)) {
      TaskState::Idle => return (true, Tracked(None)),
      TaskState::Running | TaskState::RunningDeferred => {
        header.state.write(Tracked(&mut local.state), TaskState::RunningWoken);
        proof { sm.keep_ticket(TaskState::RunningWoken, &mut local.ghost_state); }
      },
      TaskState::BlockOn => tls::set_block_on_woken(true),
      TaskState::Queued | TaskState::RunningWoken | TaskState::Finished => { },
    }
    (false, Tracked(Some(local.noted(k))))
  }

  /// Wakes the task on its own thread, handing this reference to the queue if it was idle.
  #[inline(always)]
  fn wake_here(self, to: WakeQueue, Tracked(here): Tracked<&IsThread>) -> (r: Tracked<WakeNoted>)
    requires
      here@ == self.spec_header().ctx.thread(),
    ensures
      r@.sm_id() == self.sm_id(),
  {
    let (ptr, Tracked(token)) = self.into_parts();
    let tracked shared = token.shared.dup();
    assert(shared.wf(token.token.element()));
    let tracked inv = shared.local.borrow(here);
    let tracked mut token = Some(token);
    let tracked mut noted = None;
    let is_idle;
    open_local_invariant!(inv => local => {
      let header = ptr_ref(ptr, Tracked(token.tracked_borrow().header_perm()));
      let (idle, Tracked(n)) = Self::note_wake(header, Tracked(&shared.sm), Tracked(&mut local), Ghost(inv.constant()));
      is_idle = idle;
      if is_idle {
        header.state.write(Tracked(&mut local.state), TaskState::Queued);
        let tracked entry;
        proof {
          shared.sm.no_holder_without_ticket(&local.ghost_state, &local.holder);
          let tracked ticket = shared.sm.wake(&mut local.ghost_state, &mut local.holder);
          noted = Some(local.noted(inv.constant()));
          entry = WokenEntry { task: token.tracked_take(), ticket, member: local.member.tracked_take() };
        }
        WokenQueue::push(ptr, Tracked(entry), Tracked(&mut local), to, Tracked(here));
      } else {
        proof { noted = n; }
      }
    });
    if !is_idle {
      drop_ref(ptr, Tracked(token.tracked_unwrap()));
    }
    Tracked(noted.tracked_unwrap())
  }

  pub fn wake(self) -> (r: Tracked<WakeNoted>)
    ensures r@.sm_id() == self.sm_id(),
  {
    let (is_here, Tracked(here)) = self.header().ctx.is_here();
    if is_here {
      self.wake_here(WakeQueue::Local, Tracked(&here))
    } else {
      self.header().ctx.send(self.clone())
    }
  }

  /// Counts a new reference only if the task was idle.
  pub fn wake_by_ref(&self) -> (r: Tracked<WakeNoted>)
    ensures r@.sm_id() == self.sm_id(),
  {
    proof { use_type_invariant(self); }
    let header = self.header();
    let (is_here, Tracked(here)) = header.ctx.is_here();
    if !is_here {
      return header.ctx.send(self.clone());
    }
    let tracked shared = &self.token.borrow().shared;
    let tracked inv = shared.local.borrow(&here);
    let step;
    open_local_invariant!(inv => local => {
      step = Self::note_wake(header, Tracked(&shared.sm), Tracked(&mut local), Ghost(inv.constant()));
    });
    let (is_idle, Tracked(noted)) = step;
    if is_idle {
      self.clone().wake_here(WakeQueue::Local, Tracked(&here))
    } else {
      Tracked(noted.tracked_unwrap())
    }
  }

  /// The task yields: its poll is about to return `Pending`, and it wants to run again after
  /// the others.
  pub fn defer(&self) -> (r: Tracked<WakeNoted>)
    ensures r@.sm_id() == self.sm_id(),
  {
    proof { use_type_invariant(self); }
    let header = self.header();
    let (is_here, Tracked(here)) = header.ctx.is_here();
    if !is_here {
      return header.ctx.send(self.clone());
    }
    let tracked shared = &self.token.borrow().shared;
    let tracked inv = shared.local.borrow(&here);
    let step;
    open_local_invariant!(inv => local => {
      if let TaskState::Running = header.state.read(Tracked(&local.state)) {
        header.state.write(Tracked(&mut local.state), TaskState::RunningDeferred);
        proof { shared.sm.keep_ticket(TaskState::RunningDeferred, &mut local.ghost_state); }
        step = (false, Tracked(Some(local.noted(inv.constant()))));
      } else {
        step = Self::note_wake(header, Tracked(&shared.sm), Tracked(&mut local), Ghost(inv.constant()));
      }
    });
    let (is_idle, Tracked(noted)) = step;
    if is_idle {
      self.clone().wake_here(WakeQueue::Deferred, Tracked(&here))
    } else {
      Tracked(noted.tracked_unwrap())
    }
  }
}

impl Clone for TaskRef {
  fn clone(&self) -> (r: Self)
    ensures
      r@ == self@,
      r.sm_id() == self.sm_id(),
      r.ref_token().header() == self.ref_token().header(),
  {
    proof { use_type_invariant(self); }
    let header = self.header();
    let tracked token = self.token.borrow();
    let tracked mut new_ref = None;
    open_atomic_invariant!(token.shared.count.borrow() => count => {
      count_new_ref(&header.n_refs, Tracked(&mut count.perm));
      proof {
        new_ref = Some(token.shared.sm.clone_ref(token.token.element(), &mut count.n_refs, &token.token));
      }
    });
    TaskRef {
      ptr: self.ptr,
      token: Tracked(RefToken { shared: token.shared.dup(), token: new_ref.tracked_unwrap() }),
    }
  }
}

/// Gives one reference back; the last one frees the task.
pub(super) fn drop_ref(ptr: *mut TaskHeader, Tracked(token): Tracked<RefToken>)
  requires
    token.wf(ptr),
{
  let tracked RefToken { shared, token } = token;
  let ghost h = token.element();
  let tracked mut freed = None;
  let n_refs;
  {
    let tracked perm = shared.sm.ref_guards_header(h, &token);
    let header = ptr_ref(ptr, Tracked(perm));
    open_atomic_invariant!(shared.count.borrow() => count => {
      proof { shared.sm.ref_is_counted(h, &count.n_refs, &token); }
      n_refs = header.n_refs.fetch_sub_wrapping(Tracked(&mut count.perm), 1);
      proof {
        if count.n_refs.value() < 2 {
          let tracked (Tracked(header), Tracked(future)) = shared.sm.drop_last_ref(h, &mut count.n_refs, token);
          freed = Some((header, future));
        } else {
          shared.sm.drop_ref(h, &mut count.n_refs, token);
        }
      }
    });
  }
  if n_refs == 1 {
    let tracked (header, future) = freed.tracked_unwrap();
    deallocate(ptr, Tracked(header), Tracked(future));
  }
}

/// A task with its ticket, taken out of a queue for a poll. The executor's own set lists it.
pub struct Turn {
  task: TaskRef,
  token: Tracked<TaskSm::ticket>,
  member: Tracked<GhostSingleton<nat>>,
}

impl View for Turn {
  type V = nat;

  closed spec fn view(&self) -> nat {
    self.task@
  }
}

impl Turn {
  #[verifier::type_invariant]
  spec fn wf(self) -> bool {
    &&& self.token@.instance_id() == self.task.sm_id()
    &&& self.member@@ == self.task@ && self.member@.id() == self.task.spec_header().ctx.ids().members
  }

  pub closed spec fn holder(self) -> Holder {
    self.token@.value()
  }

  pub closed spec fn thread(self) -> ThreadId {
    self.task.spec_header().ctx.thread()
  }

  pub(super) fn new(task: TaskRef, token: Tracked<TaskSm::ticket>, member: Tracked<GhostSingleton<nat>>) -> (r: Self)
    requires
      token@.instance_id() == task.sm_id(),
      member@@ == task@ && member@.id() == task.ref_token().header().ctx.ids().members,
    ensures
      r@ == task@,
      r.holder() == token@.value(),
      r.thread() == task.ref_token().header().ctx.thread(),
  {
    Turn { task, token, member }
  }
}

/// The live set's reference: counted like any other, and the only one that reaches the future.
pub tracked struct OwnerToken {
  pub tracked shared: TaskShared,
  pub tracked owner: TaskSm::owner,
  pub tracked future: FuturePerm,
  pub tracked turn: TaskSm::turn,
}

impl OwnerToken {
  pub open spec fn header(self) -> TaskHeader {
    self.owner.value().0.value()
  }

  pub open spec fn sm_id(self) -> InstanceId {
    self.owner.instance_id()
  }

  pub open spec fn wf(self, ptr: *mut TaskHeader) -> bool {
    &&& self.owner.value().0.ptr() == ptr
    &&& self.owner.value().0.is_init()
    &&& self.owner.instance_id() == self.shared.sm.id()
    &&& self.turn.instance_id() == self.shared.sm.id()
    &&& self.shared.wf(self.owner.value().0)
    &&& self.future.fits(self.owner.value().0)
  }

  pub proof fn header_perm(tracked &self) -> (tracked r: &HeaderPerm)
    requires self.owner.instance_id() == self.shared.sm.id(),
    ensures *r == self.owner.value().0,
  {
    self.shared.sm.owner_guards_header(self.owner.value().0, self.owner.value().1, &self.owner)
  }
}

/// Gives the live set's reference back, dropping the future at once even if other references
/// remain: a future that stores its own waker would otherwise keep itself alive.
/// If the future's destructor panicked, the caller must continue the panic.
pub(super) fn drop_owner(ptr: *mut TaskHeader, Tracked(token): Tracked<OwnerToken>) -> Option<PanicPayload>
  requires
    token.wf(ptr),
{
  let tracked OwnerToken { shared, owner, mut future, turn: _ } = token;
  let ghost (h, i) = owner.value();
  let panic = drop_future(ptr, Tracked(shared.sm.owner_guards_header(h, i, &owner)), Tracked(&mut future));
  let tracked token = shared.sm.retire(h, i, future, future, owner);
  drop_ref(ptr, Tracked(RefToken { shared, token }));
  panic
}

/// A task on its way into a live set.
pub struct LiveTask {
  pub(super) ptr: *mut TaskHeader,
  pub(super) token: Tracked<OwnerToken>,
}

impl View for LiveTask {
  type V = nat;

  closed spec fn view(&self) -> nat {
    self.ptr@.addr as nat
  }
}

impl LiveTask {
  #[verifier::type_invariant]
  spec fn wf(self) -> bool {
    self.token@.wf(self.ptr) && self.token@.future.pollable()
  }

  pub closed spec fn sm_id(self) -> InstanceId {
    self.token@.sm_id()
  }

  closed spec fn spec_header(self) -> TaskHeader {
    self.token@.header()
  }
}

/// A new task starts out woken, so its first ticket comes with it. No queue answers for it yet.
pub struct NewTask {
  live: LiveTask,
  task: TaskRef,
  ticket: Tracked<TaskSm::ticket>,
}

impl NewTask {
  #[verifier::type_invariant]
  spec fn wf(self) -> bool {
    &&& self.live@ == self.task@ && self.live.sm_id() == self.task.sm_id()
    &&& self.ticket@.instance_id() == self.task.sm_id() && self.ticket@.value() is None
  }

  pub fn new<F: Future<Output = ()> + Send + 'static>(future: F, ctx: Arc<WakeCtx>) -> Self {
    let tracked (Tracked(sm), Tracked(mut n_refs), _, _, Tracked(live_idx), Tracked(mut state), _, Tracked(mut holder), Tracked(turn)) =
      TaskSm::Instance::initialize(None, None);
    let (c_n_refs, Tracked(n_refs_perm)) = PAtomicUsize::new(2);
    let (c_state, Tracked(state_perm)) = PCell::new(TaskState::Queued);
    let (c_live_idx, Tracked(live_idx_perm)) = PCell::new(0usize);
    let (ptr, Tracked(header), Tracked(future)) =
      allocate(future, ctx, c_n_refs, c_state, c_live_idx, Ghost(sm.id()));
    let ghost h = header;
    let tracked (Tracked(r), Tracked(owner), Tracked(ticket)) =
      sm.allocate(h, &mut n_refs, header, &live_idx, &mut state, &mut holder);
    let tracked shared = TaskShared::new(
      h,
      sm,
      Count { perm: n_refs_perm, n_refs },
      Local { state: state_perm, ghost_state: state, live_idx: live_idx_perm, ghost_live_idx: live_idx, holder, listed: None, live: None, member: None },
    );
    let tracked shared2 = shared.dup();
    NewTask {
      live: LiveTask { ptr, token: Tracked(OwnerToken { shared: shared2, owner, future, turn }) },
      task: TaskRef { ptr, token: Tracked(RefToken { shared, token: r }) },
      ticket: Tracked(ticket),
    }
  }
}

impl NewTask {
  /// Turns the task into a stand-in for `block_on`'s future: it can be woken and deferred,
  /// but never polled or queued.
  pub fn into_block_on(self) -> TaskRef {
    proof { use_type_invariant(&self); }
    let NewTask { live: _, task, ticket: Tracked(ticket) } = self;
    proof { use_type_invariant(&task); }
    let (is_here, Tracked(here)) = task.header().ctx.is_here();
    if is_here {
      let header = task.header();
      let tracked shared = &task.token.borrow().shared;
      let tracked inv = shared.local.borrow(&here);
      open_local_invariant!(inv => local => {
        header.state.write(Tracked(&mut local.state), TaskState::BlockOn);
        proof {
          shared.sm.ticket_means_woken(None, &local.ghost_state, &ticket, &local.holder);
          shared.sm.use_up_ticket(TaskState::BlockOn, &mut local.ghost_state, ticket, &mut local.holder);
        }
      });
    }
    task
  }
}

/// The injected, unfinished tasks of one executor. `shut_down` must take them out: dropping
/// this would leak them.
pub struct LiveTasks {
  /// The task at index `i` has `live_idx == i`.
  tasks: Vec<*mut TaskHeader>,
  owners: Tracked<Map<int, OwnerToken>>,
  /// Tasks may only be polled on the owner thread, so the executor must stay there.
  here: Tracked<IsThread>,
  /// The tasks, for those who hold only a task and want to know that it is here.
  set: Tracked<TaskSet>,
  /// The same tasks again: see `Local::member`.
  members: Tracked<TaskSet>,
  /// Those of the executor's `WakeCtx`.
  ids: Ghost<CtxIds>,
}

/// The addresses of the tasks.
impl View for LiveTasks {
  type V = Set<nat>;

  closed spec fn view(&self) -> Set<nat> {
    self.tasks@.map_values(|p: *mut TaskHeader| p@.addr as nat).to_set()
  }
}

impl LiveTasks {
  pub closed spec fn ids(self) -> CtxIds {
    self.ids@
  }

  pub closed spec fn wf(self) -> bool {
    &&& self.set@.id() == self.ids().live && self.set@@ == self@
    &&& self.members@.id() == self.ids().members && self.members@@ == self@
    &&& self.here@@ == self.ids().thread
    &&& self.owners_wf()
  }

  pub open spec fn contains_all(self, tasks: Seq<nat>) -> bool {
    forall |i: int| 0 <= i < tasks.len() ==> self@.contains(#[trigger] tasks[i])
  }

  spec fn owners_wf(self) -> bool {
    &&& forall |i: int| #[trigger] self.owners@.contains_key(i) <==> 0 <= i < self.tasks@.len()
    &&& forall |i: int| 0 <= i < self.tasks@.len() ==> self.owner_ok(i)
    &&& forall |i: int, j: int| 0 <= i < j < self.tasks@.len() ==>
          #[trigger] self.tasks@[i]@.addr != #[trigger] self.tasks@[j]@.addr
  }

  spec fn index(self, r: nat) -> int {
    choose |i: int| 0 <= i < self.tasks@.len() && self.tasks@[i]@.addr == r
  }

  /// Which allocation the address `r` stands for.
  pub closed spec fn sm_id(self, r: nat) -> InstanceId {
    self.owners@[self.index(r)].sm_id()
  }

  spec fn owner_ok(self, i: int) -> bool {
    let owner = #[trigger] self.owners@[i];
    &&& owner.wf(self.tasks@[i])
    &&& owner.owner.value().1 == i
    &&& owner.header().ctx.ids() == self.ids()
    &&& owner.future.pollable()
  }
}


impl LiveTasks {
  pub fn new(here: Tracked<IsThread>, set: Tracked<TaskSet>, members: Tracked<TaskSet>, ids: Ghost<CtxIds>) -> (r: Self)
    requires
      here@@ == ids@.thread,
      set@.id() == ids@.live,
      set@@ == Set::<nat>::empty(),
      members@.id() == ids@.members,
      members@@ == Set::<nat>::empty(),
    ensures
      r.wf(),
      r.ids() == ids@,
      r@ == Set::<nat>::empty(),
  {
    let r = LiveTasks { tasks: Vec::new(), owners: Tracked(Map::tracked_empty()), here, set, members, ids };
    assert(r@ =~= Set::<nat>::empty());
    r
  }

  pub proof fn here(tracked &self) -> (tracked r: &IsThread)
    requires self.wf(),
    ensures r@ == self.ids().thread,
  {
    self.here.borrow()
  }

  pub(super) proof fn lemma_is_live(tracked &self, tracked live: &GhostSingleton<nat>)
    requires
      self.wf(),
      live.id() == self.ids().live,
    ensures
      self@.contains(live@),
  {
    live.agree(self.set.borrow());
  }

  pub(super) proof fn members(tracked &self) -> (tracked r: &TaskSet)
    requires self.wf(),
    ensures r@ == self@ && r.id() == self.ids().members,
  {
    self.members.borrow()
  }

  /// A contained address has an index.
  proof fn lemma_index_of(&self, r: nat) -> (i: int)
    requires self@.contains(r),
    ensures 0 <= i < self.tasks@.len() && self.tasks@[i]@.addr == r,
  {
    let addrs = self.tasks@.map_values(|p: *mut TaskHeader| p@.addr as nat);
    choose |i: int| 0 <= i < addrs.len() && addrs[i] == r
  }

  proof fn lemma_contains_index(&self, i: int)
    requires 0 <= i < self.tasks@.len(),
    ensures self@.contains(self.tasks@[i]@.addr as nat),
  {
    let addrs = self.tasks@.map_values(|p: *mut TaskHeader| p@.addr as nat);
    assert(addrs[i] == self.tasks@[i]@.addr as nat);
  }

  /// A reference with the address of the live task at index `i` is to that very task.
  proof fn lemma_same_task(tracked &self, tracked token: &RefToken, ptr: *mut TaskHeader, i: int)
    requires
      self.wf(),
      0 <= i < self.tasks@.len(),
      token.wf(ptr),
      ptr@.addr == self.tasks@[i]@.addr,
    ensures
      token.token.instance_id() == self.owners@[i].sm_id(),
      token.token.element() == self.owners@[i].owner.value().0,
      ptr == self.tasks@[i],
  {
    assert(self.owner_ok(i));
    let tracked owner = self.owners.borrow().tracked_borrow(i);
    same_address_same_task(token.header_perm(), owner.header_perm());
  }

  /// A reference with the address of a live task is to that very task.
  pub(super) proof fn lemma_same_token(tracked &self, tracked token: &RefToken, ptr: *mut TaskHeader)
    requires
      self.wf(),
      token.wf(ptr),
      self@.contains(ptr@.addr as nat),
    ensures
      token.token.instance_id() == self.sm_id(ptr@.addr as nat),
  {
    self.lemma_index_of(ptr@.addr as nat);
    self.lemma_same_task(token, ptr, self.index(ptr@.addr as nat));
  }

  pub(super) proof fn lemma_same_sm(tracked &self, tracked task: &TaskRef)
    requires
      self.wf(),
      self@.contains(task@),
    ensures
      task.sm_id() == self.sm_id(task@),
  {
    use_type_invariant(task);
    self.lemma_same_token(task.token.borrow(), task.ptr);
  }

  /// Takes in a new task and puts it into the local queue. The address cannot be in the set
  /// already: two owner references cannot share one. Refuses a task made for another executor.
  /// Returns the address.
  pub fn insert(&mut self, new: NewTask, ctx: &Arc<WakeCtx>, Tracked(seen): Tracked<&mut QueueSm::seen>)
    -> (r: Option<Ghost<nat>>)
    requires
      old(self).wf(),
      old(self).ids() == ctx.ids(),
      old(seen).instance_id() == ctx.ids().local.sm,
    ensures
      final(seen).instance_id() == old(seen).instance_id(),
      match r {
        Some(r) => final(seen).value().extends(old(seen).value())
          && final(seen).value().since(old(seen).value()).len() > 0
          && final(seen).value().history.last() == r@
          && !final(seen).value().queue().drop_last().contains(r@)
          && final(self).contains_all(final(seen).value().queue()),
        None => *final(seen) == *old(seen),
      },
      final(self).wf(),
      final(self).ids() == old(self).ids(),
      r is None ==> *final(self) == *old(self),
      r matches Some(r) ==> !old(self)@.contains(r@) && final(self)@ == old(self)@.insert(r@),
      forall |r: nat| old(self)@.contains(r) ==> #[trigger] final(self).sm_id(r) == old(self).sm_id(r),
  {
    proof { use_type_invariant(&new); }
    let NewTask { live, task, ticket: Tracked(ticket) } = new;
    if !task.header().ctx.is_same(ctx) {
      return None;
    }
    proof { use_type_invariant(&live); }
    proof { use_type_invariant(&task); }
    let ghost addr = live@;
    let (ptr, Tracked(mut token)) = live.into_parts();
    proof {
      same_address_same_task(task.token.borrow().header_perm(), token.header_perm());
      if self@.contains(addr) {
        let j = self.lemma_index_of(addr);
        assert(self.owner_ok(j));
        let tracked other = self.owners.borrow().tracked_borrow(j);
        same_address_same_task(token.header_perm(), other.header_perm());
        token.owner.unique(&other.owner);
      }
    }
    let idx = self.tasks.len();
    let Tracked(token) = Self::set_live_idx(ptr, Tracked(token), Tracked(self.here.borrow()), idx);
    self.admit(task, Tracked(ticket), Tracked(seen));
    self.tasks.push(ptr);
    proof {
      let ghost old_tasks = old(self).tasks@;
      self.owners.borrow_mut().tracked_insert(idx as int, token);
      assert forall |i: int| 0 <= i < self.tasks@.len() implies self.owner_ok(i) by {
        if i < idx { assert(old(self).owner_ok(i)); }
      }
      assert forall |i: int, j: int| 0 <= i < j < self.tasks@.len() implies
        #[trigger] self.tasks@[i]@.addr != #[trigger] self.tasks@[j]@.addr by {
        old(self).lemma_contains_index(i);
        assert(self.tasks@[i] == old_tasks[i]);
        if j < idx { assert(self.tasks@[j] == old_tasks[j]); }
      }
      assert(self@ =~= old(self)@.insert(addr)) by {
        assert forall |r: nat| self@.contains(r) <==> r == addr || old(self)@.contains(r) by {
          if self@.contains(r) {
            let i = self.lemma_index_of(r);
            if i < idx { old(self).lemma_contains_index(i); }
          }
          if old(self)@.contains(r) {
            let i = old(self).lemma_index_of(r);
            self.lemma_contains_index(i);
          }
          self.lemma_contains_index(idx as int);
        }
      }
    }
    proof {
      assert(self.tasks@[idx as int]@.addr == addr);
      assert(0 <= self.index(addr) < self.tasks@.len() && self.tasks@[self.index(addr)]@.addr == addr);
      assert(self.index(addr) == idx);
      assert forall |r: nat| old(self)@.contains(r) implies #[trigger] self.sm_id(r) == old(self).sm_id(r) by {
        let i = old(self).lemma_index_of(r);
        old(self).lemma_index_of(r);
        self.lemma_contains_index(i);
        self.lemma_index_of(r);
        assert(self.index(r) == i && old(self).index(r) == i);
      }
    }
    Some(Ghost(addr))
  }

  /// The step in which a new task becomes live and enters the local queue.
  fn admit(
    &mut self,
    task: TaskRef,
    Tracked(ticket): Tracked<TaskSm::ticket>,
    Tracked(seen): Tracked<&mut QueueSm::seen>,
  )
    requires
      old(self).members@.id() == old(self).ids().members,
      old(self).members@@ == old(self).set@@,
      old(seen).instance_id() == old(self).ids().local.sm,
      old(self).set@.id() == old(self).ids().live,
      old(self).here@@ == old(self).ids().thread,
      !old(self).set@@.contains(task@),
      task.spec_header().ctx.ids() == old(self).ids(),
      ticket.instance_id() == task.sm_id(),
      ticket.value() is None,
    ensures
      *final(self) == (LiveTasks { set: final(self).set, members: final(self).members, ..*old(self) }),
      final(self).members@.id() == old(self).members@.id(),
      final(self).members@@ == final(self).set@@,
      final(seen).instance_id() == old(seen).instance_id(),
      final(seen).value().extends(old(seen).value()),
      final(seen).value().since(old(seen).value()).len() > 0,
      final(seen).value().history.last() == task@,
      !final(seen).value().queue().drop_last().contains(task@),
      forall |i: int| 0 <= i < final(seen).value().queue().len() ==>
        final(self).set@@.contains(#[trigger] final(seen).value().queue()[i]),
      final(self).set@.id() == old(self).set@.id(),
      final(self).set@@ == old(self).set@@.insert(task@),
  {
    proof { use_type_invariant(&task); }
    let ghost addr = task@;
    let (ptr, Tracked(token)) = task.into_parts();
    let tracked shared = token.shared.dup();
    assert(shared.wf(token.token.element()));
    let tracked inv = shared.local.borrow(self.here.borrow());
    open_local_invariant!(inv => local => {
      let tracked entry;
      proof {
        shared.sm.ticket_means_woken(None, &local.ghost_state, &ticket, &local.holder);
        local.live = Some(self.set.borrow_mut().insert(addr));
        entry = WokenEntry { task: token, ticket, member: self.members.borrow_mut().insert(addr) };
      }
      WokenQueue::push_seen(
        ptr, Tracked(entry), Tracked(&mut local), Tracked(self.here.borrow()), Tracked(seen), Tracked(self.members.borrow()));
    });
  }

  fn set_live_idx(
    ptr: *mut TaskHeader,
    Tracked(token): Tracked<OwnerToken>,
    Tracked(here): Tracked<&IsThread>,
    idx: usize,
  ) -> (r: Tracked<OwnerToken>)
    requires
      token.wf(ptr),
      token.header().ctx.thread() == here@,
    ensures
      r@.wf(ptr),
      r@.header() == token.header(),
      r@.sm_id() == token.sm_id(),
      r@.owner.value().1 == idx,
      r@.future == token.future,
      r@.turn == token.turn,
  {
    let tracked OwnerToken { shared, owner, future, turn } = token;
    let ghost (h, i) = owner.value();
    let tracked mut moved = None;
    {
      let header = ptr_ref(ptr, Tracked(shared.sm.owner_guards_header(h, i, &owner)));
      let tracked inv = shared.local.borrow(here);
      open_local_invariant!(inv => local => {
        header.live_idx.write(Tracked(&mut local.live_idx), idx);
        proof { moved = Some(shared.sm.set_live_idx(h, i, idx, owner, &mut local.ghost_live_idx)); }
      });
    }
    Tracked(OwnerToken { shared, owner: moved.tracked_unwrap(), future, turn })
  }

  /// For an executor that goes away: takes out all tasks, in order, and empties their
  /// queues. Nothing can queue one of the tasks from now on.
  pub(crate) fn shut_down(
    &mut self,
    ctx: &WakeCtx,
    Tracked(local): Tracked<&mut QueueSm::seen>,
    Tracked(deferred): Tracked<&mut QueueSm::seen>,
  ) -> (r: Vec<LiveTask>)
    requires
      old(self).wf(),
      old(self).ids() == ctx.ids(),
      old(local).instance_id() == ctx.ids().local.sm,
      old(deferred).instance_id() == ctx.ids().deferred.sm,
  {
    let tracked here = *self.here.borrow();
    ctx.queue(WakeQueue::Local).shut_down(Tracked(&here), Tracked(local), Tracked(self.set.borrow_mut()), Tracked(self.members.borrow_mut()));
    ctx.queue(WakeQueue::Deferred).shut_down(Tracked(&here), Tracked(deferred), Tracked(self.set.borrow_mut()), Tracked(self.members.borrow_mut()));
    let mut r = Vec::new();
    let n = self.tasks.len();
    assert forall |j: int| 0 <= j < n implies self.owner_ok(j) by { assert(old(self).owner_ok(j)); }
    for i in 0..n
      invariant
        n == self.tasks@.len(),
        here@ == self.ids().thread,
        self.set@.id() == self.ids().live,
        self.members@.id() == self.ids().members,
        forall |j: int| #[trigger] self.owners@.contains_key(j) <==> i <= j < n,
        forall |j: int| i <= j < n ==> self.owner_ok(j),
    {
      let ghost before = *self;
      assert(self.owner_ok(i as int));
      let ptr = self.tasks[i];
      let tracked token = self.owners.borrow_mut().tracked_remove(i as int);
      Self::cancel(ptr, Tracked(&token), Tracked(&here), Tracked(self.set.borrow_mut()), Tracked(self.members.borrow_mut()));
      r.push(LiveTask { ptr, token: Tracked(token) });
      assert forall |j: int| i + 1 <= j < n implies self.owner_ok(j) by { assert(before.owner_ok(j)); }
    }
    self.tasks.clear();
    r
  }

  /// Finishes the task if it is idle. Otherwise it was in a queue, and is finished already.
  fn cancel(
    ptr: *mut TaskHeader,
    Tracked(token): Tracked<&OwnerToken>,
    Tracked(here): Tracked<&IsThread>,
    Tracked(set): Tracked<&mut TaskSet>,
    Tracked(members): Tracked<&mut TaskSet>,
  )
    requires
      token.wf(ptr),
      token.header().ctx.thread() == here@,
      token.header().ctx.ids().live == old(set).id(),
      token.header().ctx.ids().members == old(members).id(),
    ensures
      final(set).id() == old(set).id(),
      final(members).id() == old(members).id(),
  {
    let header = ptr_ref(ptr, Tracked(token.header_perm()));
    let tracked shared = &token.shared;
    let tracked inv = shared.local.borrow(here);
    open_local_invariant!(inv => local => {
      if let TaskState::Idle = header.state.read(Tracked(&local.state)) {
        header.state.write(Tracked(&mut local.state), TaskState::Finished);
        proof {
          shared.sm.no_holder_without_ticket(&local.ghost_state, &local.holder);
          shared.sm.cancel(&mut local.ghost_state);
          set.delete_singleton(local.live.tracked_take());
          members.delete_singleton(local.member.tracked_take());
        }
      }
    });
  }

  /// Polls a contained task and uses up its ticket. A finished task leaves the set and its
  /// future is dropped; one that was woken or yielded during the poll is queued again.
  /// If the poll or the future's destructor panicked, the caller must continue the panic. `set` is the one that lists
  /// the ticket.
  pub fn poll(&mut self, ticket: Turn, Tracked(set): Tracked<&mut TaskSet>)
    -> (r: (PollResult<()>, Option<PanicPayload>))
    requires
      old(self).wf(),
      old(self)@.contains(ticket@),
      ticket.holder() == Some(old(set).id()),
    ensures
      final(self).wf(),
      final(self).ids() == old(self).ids(),
      final(set).id() == old(set).id(),
      final(set)@ == old(set)@.remove(ticket@),
      r.0 == PollResult::<()>::Ready(()) && final(self)@ == old(self)@.remove(ticket@)
        || r.0 == PollResult::<()>::Pending && final(self)@ == old(self)@,
      forall |r: nat| final(self)@.contains(r) ==> #[trigger] final(self).sm_id(r) == old(self).sm_id(r),
  {
    proof { use_type_invariant(&ticket); }
    proof { use_type_invariant(&ticket.task); }
    let tracked here = *self.here.borrow();
    let ghost i = self.lemma_index_of(ticket@);
    proof { self.lemma_same_task(ticket.task.token.borrow(), ticket.task.ptr, i); }
    assert(self.owner_ok(i));
    let tracked mut owner = self.owners.borrow_mut().tracked_remove(i);

    let header = ticket.task.header();
    let tracked shared = &ticket.task.token.borrow().shared;
    let tracked inv = shared.local.borrow(&here);
    open_local_invariant!(inv => local => {
      header.state.write(Tracked(&mut local.state), TaskState::Running);
      proof {
        shared.sm.ticket_means_woken(ticket.holder(), &local.ghost_state, ticket.token.borrow(), &local.holder);
        shared.sm.start_poll(&mut local.ghost_state, &mut owner.turn);
      }
    });

    assert forall |j: int| 0 <= j < self.tasks@.len() && j != i implies self.owner_ok(j) by {
      assert(old(self).owner_ok(j));
    }
    let (result, panic, Tracked(polled)) =
      poll_future(&ticket.task, Tracked(&mut owner.future), Tracked(&owner.turn));
    match result {
      PollResult::Ready(()) => {
        let task = ticket.finish(Tracked(&here), Tracked(set), Tracked(self.set.borrow_mut()), Tracked(self.members.borrow_mut()), Tracked(&owner.future));
        assert forall |j: int| 0 <= j < self.tasks@.len() && j != i implies self.owner_ok(j) by {
          assert(old(self).owner_ok(j));
        }
        let drop_panic = self.remove(task, Ghost(i), Tracked(owner));
        (result, PanicPayload::first(panic, drop_panic))
      },
      _ => {
        ticket.end_poll(Tracked(&here), Tracked(set), Tracked(&owner.turn), Tracked(polled));
        proof {
          self.owners.borrow_mut().tracked_insert(i, owner);
          assert forall |j: int| 0 <= j < self.tasks@.len() implies self.owner_ok(j) by {
            assert(old(self).owner_ok(j));
          }
        }
        (result, panic)
      },
    }
  }

  /// Takes out the task at index `i`, whose owner token is out already, and drops its future.
  fn remove(&mut self, task: TaskRef, Ghost(i): Ghost<int>, Tracked(owner): Tracked<OwnerToken>)
    -> Option<PanicPayload>
    requires
      0 <= i < old(self).tasks@.len(),
      owner.wf(old(self).tasks@[i]) && owner.future.finished(),
      owner.owner.value().1 == i,
      owner.header().ctx.ids() == old(self).ids(),
      old(self).here@@ == old(self).ids().thread,
      old(self).set@.id() == old(self).ids().live,
      old(self).set@@ == old(self)@.remove(task@),
      old(self).members@.id() == old(self).ids().members,
      old(self).members@@ == old(self).set@@,
      old(self).tasks@[i] == task.ptr,
      task.sm_id() == owner.sm_id(),
      forall |j: int| #[trigger] old(self).owners@.contains_key(j) <==> 0 <= j < old(self).tasks@.len() && j != i,
      forall |j: int| 0 <= j < old(self).tasks@.len() && j != i ==> old(self).owner_ok(j),
      forall |i: int, j: int| 0 <= i < j < old(self).tasks@.len() ==>
        #[trigger] old(self).tasks@[i]@.addr != #[trigger] old(self).tasks@[j]@.addr,
    ensures
      final(self).wf(),
      final(self).ids() == old(self).ids(),
      final(self)@ == old(self)@.remove(task@),
      forall |r: nat| final(self)@.contains(r) ==> #[trigger] final(self).sm_id(r) == old(self).sm_id(r),
  {
    proof { use_type_invariant(&task); }
    let tracked here = *self.here.borrow();
    let ptr = task.ptr;
    let idx;
    {
      let header = task.header();
      proof { same_address_same_task(task.token.borrow().header_perm(), owner.header_perm()); }
      let tracked inv = task.token.borrow().shared.local.borrow(&here);
      open_local_invariant!(inv => local => {
        idx = header.live_idx.read(Tracked(&local.live_idx));
        proof {
          owner.shared.sm.owner_knows_live_idx(
            owner.owner.value().0, owner.owner.value().1, &owner.owner, &local.ghost_live_idx);
        }
      });
    }
    let ghost last = self.tasks@.len() - 1;
    let _ = self.tasks.swap_remove(idx);
    if idx < self.tasks.len() {
      assert(old(self).owner_ok(last));
      let tracked moved = self.owners.borrow_mut().tracked_remove(last);
      let Tracked(moved) = Self::set_live_idx(self.tasks[idx], Tracked(moved), Tracked(&here), idx);
      proof { self.owners.borrow_mut().tracked_insert(i, moved); }
    }
    proof {
      let old_tasks = old(self).tasks@;
      assert forall |j: int| 0 <= j < self.tasks@.len() implies self.owner_ok(j) by {
        assert(old(self).owner_ok(if j == i { last } else { j }));
      }
      assert(self@ =~= old(self)@.remove(task@)) by {
        assert forall |r: nat| self@.contains(r) <==> r != task@ && old(self)@.contains(r) by {
          if self@.contains(r) {
            let j = self.lemma_index_of(r);
            old(self).lemma_contains_index(if j == i { last } else { j });
          }
          if r != task@ && old(self)@.contains(r) {
            let j = old(self).lemma_index_of(r);
            self.lemma_contains_index(if j == last { i } else { j });
          }
        }
      }
    }
    proof {
      assert forall |r: nat| self@.contains(r) implies #[trigger] self.sm_id(r) == old(self).sm_id(r) by {
        let j = self.lemma_index_of(r);
        let k = if j == i { last } else { j };
        old(self).lemma_contains_index(k);
        old(self).lemma_index_of(r);
        assert(self.index(r) == j && old(self).index(r) == k);
      }
    }
    drop_owner(ptr, Tracked(owner))
  }
}

impl Turn {
  /// Puts the task into the local queue instead of polling it.
  pub fn requeue(self, live: &LiveTasks, Tracked(set): Tracked<&mut TaskSet>)
    requires
      live.wf(),
      self.thread() == live.ids().thread,
      self.holder() == Some(old(set).id()),
    ensures
      final(set).id() == old(set).id(),
      final(set)@ == old(set)@.remove(self@),
  {
    proof { use_type_invariant(&self); }
    proof { use_type_invariant(&self.task); }
    let tracked here = live.here();
    let Turn { task, token: Tracked(ticket), member: Tracked(member) } = self;
    let (ptr, Tracked(token)) = task.into_parts();
    let tracked shared = token.shared.dup();
    assert(shared.wf(token.token.element()));
    let tracked inv = shared.local.borrow(here);
    open_local_invariant!(inv => local => {
      let tracked entry;
      proof {
        shared.sm.ticket_means_woken(self.holder(), &local.ghost_state, &ticket, &local.holder);
        let tracked ticket = local.leave(inv.constant(), &shared.sm, ticket, set);
        entry = WokenEntry { task: token, ticket, member };
      }
      WokenQueue::push(ptr, Tracked(entry), Tracked(&mut local), WakeQueue::Local, Tracked(here));
    });
  }

  /// After the last poll.
  #[inline(always)]
  fn finish(
    self,
    Tracked(here): Tracked<&IsThread>,
    Tracked(set): Tracked<&mut TaskSet>,
    Tracked(live): Tracked<&mut TaskSet>,
    Tracked(members): Tracked<&mut TaskSet>,
    Tracked(future): Tracked<&FuturePerm>,
  ) -> (r: TaskRef)
    requires
      future.ptr() == self.task.ptr() && future.finished(),
      here@ == self.task.spec_header().ctx.thread(),
      self.holder() == Some(old(set).id()),
      old(live).id() == self.task.spec_header().ctx.ids().live,
      old(members).id() == self.task.spec_header().ctx.ids().members,
    ensures
      r == self.task,
      final(set).id() == old(set).id(),
      final(set)@ == old(set)@.remove(self@),
      final(live).id() == old(live).id(),
      final(live)@ == old(live)@.remove(self@),
      final(members).id() == old(members).id(),
      final(members)@ == old(members)@.remove(self@),
  {
    proof { use_type_invariant(&self); }
    proof { use_type_invariant(&self.task); }
    let Turn { task, token: Tracked(token), member: Tracked(member) } = self;
    {
      let header = task.header();
      let tracked shared = &task.token.borrow().shared;
      let tracked inv = shared.local.borrow(here);
      open_local_invariant!(inv => local => {
        proof {
          shared.sm.ticket_means_woken(token.value(), &local.ghost_state, &token, &local.holder);
          live.delete_singleton(local.live.tracked_take());
          members.delete_singleton(member);
          let tracked token = local.leave(inv.constant(), &shared.sm, token, set);
          shared.sm.use_up_ticket(TaskState::Finished, &mut local.ghost_state, token, &mut local.holder);
        }
        header.state.write(Tracked(&mut local.state), TaskState::Finished);
      });
    }
    task
  }

  /// After a poll that returned `Pending`: waits for a wake, or queues the task again.
  /// `polled` shows that there was one in this turn.
  #[inline(always)]
  fn end_poll(
    self,
    Tracked(here): Tracked<&IsThread>,
    Tracked(set): Tracked<&mut TaskSet>,
    Tracked(turn): Tracked<&TaskSm::turn>,
    Tracked(polled): Tracked<Polled>,
  )
    requires
      turn.instance_id() == self.task.sm_id(),
      polled.sm_id() == self.task.sm_id() && polled.turn() == turn.value(),
      here@ == self.task.spec_header().ctx.thread(),
      self.holder() == Some(old(set).id()),
    ensures
      final(set).id() == old(set).id(),
      final(set)@ == old(set)@.remove(self@),
  {
    proof { use_type_invariant(&self); }
    proof { use_type_invariant(&self.task); }
    let Turn { task, token: Tracked(ticket0), member: Tracked(member) } = self;
    let (ptr, Tracked(token)) = task.into_parts();
    let tracked shared = token.shared.dup();
    assert(shared.wf(token.token.element()));
    let tracked inv = shared.local.borrow(here);
    let tracked mut token = Some(token);
    let is_idle;
    open_local_invariant!(inv => local => {
      let header = ptr_ref(ptr, Tracked(token.tracked_borrow().header_perm()));
      let state = header.state.read(Tracked(&local.state));
      is_idle = matches!(state, TaskState::Running);
      let tracked ticket;
      proof {
        shared.sm.ticket_means_woken(self.holder(), &local.ghost_state, &ticket0, &local.holder);
        ticket = local.leave(inv.constant(), &shared.sm, ticket0, set);
      }
      if is_idle {
        header.state.write(Tracked(&mut local.state), TaskState::Idle);
        proof {
          shared.sm.use_up_ticket(TaskState::Idle, &mut local.ghost_state, ticket, &mut local.holder);
          local.member = Some(member);
        }
      } else {
        header.state.write(Tracked(&mut local.state), TaskState::Queued);
        let tracked entry;
        proof {
          shared.sm.keep_ticket(TaskState::Queued, &mut local.ghost_state);
          entry = WokenEntry { task: token.tracked_take(), ticket, member };
        }
        let to = if let TaskState::RunningDeferred = state { WakeQueue::Deferred } else { WakeQueue::Local };
        WokenQueue::push(ptr, Tracked(entry), Tracked(&mut local), to, Tracked(here));
      }
    });
    if is_idle {
      drop_ref(ptr, Tracked(token.tracked_unwrap()));
    }
  }
}

}
