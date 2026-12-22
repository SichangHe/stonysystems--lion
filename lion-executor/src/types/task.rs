//! 🧑 "we should put the task and the future in the same allocation"
//! 🧑 "Some sort of arc thing by hand."
//! One system allocation per task: a header with the reference count and the flags the
//! executor needs, then the future.
//!
//! `TaskRef` is a thin counted pointer to it, for wakers. `Ticket` is a `TaskRef` with the
//! right to poll the task next, for queues. `LiveTasks` owns the futures.
//! `task_state` says how these fit together, `task_raw` holds the trusted leaves.

use std::future::Future;
use std::sync::Arc;
use vstd::atomic::PAtomicUsize;
use vstd::cell::pcell::PCell;
use vstd::prelude::*;
use vstd::raw_ptr::ptr_ref;
use vstd::thread::{IsThread, ThreadId};
use vstd::tokens::{InstanceId, UniqueValueToken, ValueToken, ElementToken};
use vstd::{open_atomic_invariant, open_local_invariant};
use super::task_raw::*;
use super::task_state::*;
use super::waker::{push_woken, WakeQueue};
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

  pub closed spec fn vtable(self) -> &'static TaskVTable {
    self.spec_header().vtable
  }

  /// Trusted glue makes up the token: see `from_waker_data`.
  pub(super) fn from_raw(ptr: *mut TaskHeader, token: Tracked<RefToken>) -> Self
    requires
      token@.wf(ptr),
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

  /// Wakes the task if this is its thread and nobody has woken it yet: returns whether the
  /// caller now holds its ticket and must queue it.
  #[inline(always)]
  fn mark_woken(&self, Tracked(here): Tracked<&IsThread>) -> (r: (bool, Tracked<Option<TaskSm::ticket>>))
    requires
      here@ == self.spec_header().ctx.thread(),
    ensures
      r.0 ==> r.1@ is Some && r.1@->0.instance_id() == self.sm_id() && r.1@->0.value() is None,
  {
    proof { use_type_invariant(self); }
    let header = self.header();
    let tracked mut ticket = None;
    let tracked shared = &self.token.borrow().shared;
    let tracked inv = shared.local.borrow(here);
    let mut queue = false;
    open_local_invariant!(inv => local => {
      match header.state.read(Tracked(&local.state)) {
        TaskState::Idle => {
          header.state.write(Tracked(&mut local.state), TaskState::Queued);
          proof {
            shared.sm.no_holder_without_ticket(&local.ghost_state, &local.holder);
            ticket = Some(shared.sm.wake(&mut local.ghost_state, &mut local.holder));
          }
          queue = true;
        },
        TaskState::Running | TaskState::RunningDeferred => {
          header.state.write(Tracked(&mut local.state), TaskState::RunningWoken);
          proof { shared.sm.keep_ticket(TaskState::RunningWoken, &mut local.ghost_state); }
        },
        TaskState::BlockOn => tls::set_block_on_woken(true),
        TaskState::Queued | TaskState::RunningWoken | TaskState::Finished => { },
      }
    });
    (queue, Tracked(ticket))
  }

  pub fn wake(self, queue: WakeQueue) {
    let (is_here, Tracked(here)) = self.header().ctx.is_here();
    if is_here {
      let (is_new, Tracked(ticket)) = self.mark_woken(Tracked(&here));
      if is_new {
        push_woken(Ticket { task: self, token: Tracked(ticket.tracked_unwrap()) }, queue);
      }
    } else {
      self.header().ctx.send(self.clone());
    }
  }

  pub fn wake_by_ref(&self, queue: WakeQueue) {
    let (is_here, Tracked(here)) = self.header().ctx.is_here();
    if is_here {
      let (is_new, Tracked(ticket)) = self.mark_woken(Tracked(&here));
      if is_new {
        push_woken(Ticket { task: self.clone(), token: Tracked(ticket.tracked_unwrap()) }, queue);
      }
    } else {
      self.header().ctx.send(self.clone());
    }
  }

  /// The task yields: its poll is about to return `Pending`, and it wants to run again after
  /// the others.
  pub fn defer(&self) {
    let header = self.header();
    let (is_here, Tracked(here)) = header.ctx.is_here();
    if !is_here {
      return;
    }
    proof { use_type_invariant(self); }
    let tracked shared = &self.token.borrow().shared;
    let tracked inv = shared.local.borrow(&here);
    open_local_invariant!(inv => local => {
      match header.state.read(Tracked(&local.state)) {
        TaskState::Running => {
          header.state.write(Tracked(&mut local.state), TaskState::RunningDeferred);
          proof { shared.sm.keep_ticket(TaskState::RunningDeferred, &mut local.ghost_state); }
        },
        TaskState::BlockOn => tls::set_block_on_woken(true),
        _ => { },
      }
    });
  }
}

impl Clone for TaskRef {
  fn clone(&self) -> (r: Self)
    ensures
      r@ == self@,
      r.sm_id() == self.sm_id(),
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

/// The right to poll a woken task next. There is at most one per task. No `TicketSet` lists
/// this one, so nothing notices if it gets lost.
pub struct Ticket {
  task: TaskRef,
  token: Tracked<TaskSm::ticket>,
}

impl View for Ticket {
  type V = nat;

  closed spec fn view(&self) -> nat {
    self.task@
  }
}

impl Ticket {
  #[verifier::type_invariant]
  spec fn wf(self) -> bool {
    self.token@.instance_id() == self.task.sm_id() && self.token@.value() is None
  }

  pub closed spec fn sm_id(self) -> InstanceId {
    self.task.sm_id()
  }

  pub(super) fn ctx(&self) -> &Arc<WakeCtx> {
    &self.task.header().ctx
  }

  pub(super) fn split(self) -> (r: (TaskRef, Tracked<TaskSm::ticket>))
    ensures
      r.0@ == self@,
      r.0.sm_id() == self.sm_id(),
      r.1@.instance_id() == self.sm_id(),
      r.1@.value() is None,
  {
    proof { use_type_invariant(&self); }
    (self.task, self.token)
  }

  /// Uses up the ticket of a task that is not to be polled here. The task can be woken again.
  pub fn discard(self) {
    let _task = self.exchange(TaskState::Idle);
  }

  /// Uses up the ticket for one of the states without. Does nothing on other threads.
  fn exchange(self, state: TaskState) -> TaskRef
    requires
      !state.has_ticket(),
  {
    proof { use_type_invariant(&self); }
    let Ticket { task, token: Tracked(token) } = self;
    let (is_here, Tracked(here)) = task.header().ctx.is_here();
    if is_here {
      task.set_state_without_ticket(state, Tracked(token), Tracked(&here));
    }
    task
  }
}

/// A task popped from the local queue, to be polled now. The queue's set lists its ticket
/// until the poll ends.
pub struct Turn {
  task: TaskRef,
  token: Tracked<TaskSm::ticket>,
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
    self.token@.instance_id() == self.task.sm_id()
  }

  pub closed spec fn holder(self) -> Holder {
    self.token@.value()
  }

  pub(super) fn new(task: TaskRef, token: Tracked<TaskSm::ticket>) -> (r: Self)
    requires
      token@.instance_id() == task.sm_id(),
    ensures
      r@ == task@,
      r.holder() == token@.value(),
  {
    Turn { task, token }
  }
}

impl TaskRef {
  #[inline(always)]
  fn set_state_without_ticket(
    &self,
    state: TaskState,
    Tracked(ticket): Tracked<TaskSm::ticket>,
    Tracked(here): Tracked<&IsThread>,
  )
    requires
      !state.has_ticket(),
      ticket.instance_id() == self.sm_id(),
      ticket.value() is None,
      here@ == self.spec_header().ctx.thread(),
  {
    proof { use_type_invariant(self); }
    let header = self.header();
    let tracked shared = &self.token.borrow().shared;
    let tracked inv = shared.local.borrow(here);
    open_local_invariant!(inv => local => {
      header.state.write(Tracked(&mut local.state), state);
      proof {
        shared.sm.ticket_means_woken(None, &local.ghost_state, &ticket, &local.holder);
        shared.sm.use_up_ticket(state, &mut local.ghost_state, ticket, &mut local.holder);
      }
    });
  }
}

/// The live set's reference: counted like any other, and the only one that reaches the future.
pub tracked struct OwnerToken {
  pub tracked shared: TaskShared,
  pub tracked owner: TaskSm::owner,
  pub tracked future: FuturePerm,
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
pub(super) fn drop_owner(ptr: *mut TaskHeader, Tracked(token): Tracked<OwnerToken>)
  requires
    token.wf(ptr),
{
  let tracked OwnerToken { shared, owner, mut future } = token;
  let ghost (h, i) = owner.value();
  let panic = drop_future(ptr, Tracked(shared.sm.owner_guards_header(h, i, &owner)), Tracked(&mut future));
  let tracked token = shared.sm.retire(h, i, future, future, owner);
  drop_ref(ptr, Tracked(RefToken { shared, token }));
  if let Some(payload) = panic {
    payload.resume();
  }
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

/// A new task starts out woken, so its first ticket comes with it.
pub struct NewTask {
  live: LiveTask,
  ticket: Ticket,
}

impl NewTask {
  #[verifier::type_invariant]
  spec fn wf(self) -> bool {
    self.live@ == self.ticket@ && self.live.sm_id() == self.ticket.sm_id()
  }

  pub fn new<F: Future<Output = ()> + Send + 'static>(future: F, ctx: Arc<WakeCtx>) -> Self {
    let tracked (Tracked(sm), Tracked(mut n_refs), _, _, Tracked(live_idx), Tracked(mut state), _, Tracked(mut holder)) =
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
      Local { state: state_perm, ghost_state: state, live_idx: live_idx_perm, ghost_live_idx: live_idx, holder, member: None },
    );
    let tracked shared2 = shared.dup();
    NewTask {
      live: LiveTask { ptr, token: Tracked(OwnerToken { shared: shared2, owner, future }) },
      ticket: Ticket {
        task: TaskRef { ptr, token: Tracked(RefToken { shared, token: r }) },
        token: Tracked(ticket),
      },
    }
  }
}

impl NewTask {
  /// Turns the task into a stand-in for `block_on`'s future: it can be woken and deferred,
  /// but never polled or queued.
  pub fn into_block_on(self) -> TaskRef {
    let NewTask { live: _, ticket } = self;
    ticket.exchange(TaskState::BlockOn)
  }
}

/// The injected, unfinished tasks of one executor. Dropping it drops their futures.
pub struct LiveTasks {
  /// The task at index `i` has `live_idx == i`.
  tasks: Vec<*mut TaskHeader>,
  owners: Tracked<Map<int, OwnerToken>>,
  /// Tasks may only be polled on the owner thread, so the executor must stay there.
  here: Tracked<IsThread>,
}

/// The addresses of the tasks.
impl View for LiveTasks {
  type V = Set<nat>;

  closed spec fn view(&self) -> Set<nat> {
    self.tasks@.map_values(|p: *mut TaskHeader| p@.addr as nat).to_set()
  }
}

impl LiveTasks {
  pub closed spec fn wf(self) -> bool {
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
    &&& owner.header().ctx.thread() == self.here@@
    &&& owner.future.pollable()
  }
}


impl LiveTasks {
  pub fn new(Tracked(here): Tracked<IsThread>) -> (r: Self)
    ensures
      r.wf(),
      r@ == Set::<nat>::empty(),
  {
    let r = LiveTasks { tasks: Vec::new(), owners: Tracked(Map::tracked_empty()), here: Tracked(here) };
    assert(r@ =~= Set::<nat>::empty());
    r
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
  pub(super) proof fn lemma_same_sm(tracked &self, tracked task: &TaskRef)
    requires
      self.wf(),
      self@.contains(task@),
    ensures
      task.sm_id() == self.sm_id(task@),
  {
    use_type_invariant(task);
    self.lemma_index_of(task@);
    self.lemma_same_task(task.token.borrow(), task.ptr, self.index(task@));
  }

  /// Where `task` is in the set, if it is.
  fn index_of(&self, task: &TaskRef) -> (r: Option<usize>)
    requires
      self.wf(),
    ensures
      r is Some <==> self@.contains(task@),
      r matches Some(i) ==> i < self.tasks@.len() && self.tasks@[i as int]@.addr == task@,
  {
    proof { use_type_invariant(task); }
    let header = task.header();
    let (is_here, Tracked(here)) = header.ctx.is_here();
    let mut r = None;
    let ghost mut j = 0;
    proof {
      if self@.contains(task@) {
        j = self.lemma_index_of(task@);
        assert(self.owner_ok(j));
        self.lemma_same_task(task.token.borrow(), task.ptr, j);
        here.agrees(*self.here.borrow());
      }
    }
    if is_here {
      let tracked inv = task.token.borrow().shared.local.borrow(&here);
      let i;
      open_local_invariant!(inv => local => {
        i = header.live_idx.read(Tracked(&local.live_idx));
        proof {
          if self@.contains(task@) {
            let tracked owner = self.owners.borrow().tracked_borrow(j);
            owner.shared.sm.owner_knows_live_idx(
              owner.owner.value().0, owner.owner.value().1, &owner.owner, &local.ghost_live_idx);
          }
        }
      });
      if i < self.tasks.len() && self.tasks[i] as usize == task.ptr as usize {
        proof { self.lemma_contains_index(i as int); }
        r = Some(i);
      }
    }
    r
  }

  /// False also for a live task of another executor on this thread, which can show up
  /// here because the wake queues are per thread.
  pub fn contains(&self, task: &Ticket) -> (r: bool)
    requires
      self.wf(),
    ensures
      r == self@.contains(task@),
      r ==> task.sm_id() == self.sm_id(task@),
  {
    proof {
      if self@.contains(task@) { self.lemma_same_sm(&task.task); }
    }
    self.index_of(&task.task).is_some()
  }

  /// Takes in a new task and returns its ticket. The address cannot be in the set already:
  /// two owner references cannot share one. Refuses a task made for another thread.
  pub fn insert(&mut self, new: NewTask) -> (r: Option<Ticket>)
    requires
      old(self).wf(),
    ensures
      final(self).wf(),
      r is None ==> *final(self) == *old(self),
      r matches Some(ticket) ==> !old(self)@.contains(ticket@) && final(self)@ == old(self)@.insert(ticket@)
        && ticket.sm_id() == final(self).sm_id(ticket@),
      forall |r: nat| old(self)@.contains(r) ==> #[trigger] final(self).sm_id(r) == old(self).sm_id(r),
  {
    proof { use_type_invariant(&new); }
    let NewTask { live, ticket } = new;
    let (is_here, Tracked(here)) = ticket.task.header().ctx.is_here();
    if !is_here {
      return None;
    }
    proof { use_type_invariant(&live); }
    proof { use_type_invariant(&ticket.task); }
    let ghost addr = live@;
    let (ptr, Tracked(mut token)) = live.into_parts();
    proof {
      same_address_same_task(ticket.task.token.borrow().header_perm(), token.header_perm());
      here.agrees(*self.here.borrow());
      if self@.contains(addr) {
        let j = self.lemma_index_of(addr);
        assert(self.owner_ok(j));
        let tracked other = self.owners.borrow().tracked_borrow(j);
        same_address_same_task(token.header_perm(), other.header_perm());
        token.owner.unique(&other.owner);
      }
    }
    let idx = self.tasks.len();
    let Tracked(token) = Self::set_live_idx(ptr, Tracked(token), Tracked(&here), idx);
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
    Some(ticket)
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
  {
    let tracked OwnerToken { shared, owner, future } = token;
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
    Tracked(OwnerToken { shared, owner: moved.tracked_unwrap(), future })
  }

  /// Lists the ticket of a contained task in `set`.
  pub(super) fn list_ticket(
    &self,
    task: &TaskRef,
    Tracked(ticket): Tracked<TaskSm::ticket>,
    Tracked(set): Tracked<&mut TicketSet>,
  ) -> (r: Tracked<TaskSm::ticket>)
    requires
      self.wf(),
      self@.contains(task@),
      ticket.instance_id() == task.sm_id(),
      ticket.value() is None,
      !old(set)@.contains(task@),
    ensures
      r@.instance_id() == task.sm_id(),
      r@.value() == Some(final(set).id()),
      final(set).id() == old(set).id(),
      final(set)@ == old(set)@.insert(task@),
  {
    proof {
      use_type_invariant(task);
      let i = self.lemma_index_of(task@);
      self.lemma_same_task(task.token.borrow(), task.ptr, i);
      assert(self.owner_ok(i));
    }
    let tracked shared = &task.token.borrow().shared;
    let tracked inv = shared.local.borrow(self.here.borrow());
    let tracked mut listed = None;
    open_local_invariant!(inv => local => {
      proof { listed = Some(local.enter(inv.constant(), &shared.sm, ticket, set)); }
    });
    Tracked(listed.tracked_unwrap())
  }

  /// Takes out all tasks, in order. A wake of one that waits for a wake does nothing from
  /// now on: no executor would take the ticket out of its queue.
  pub(crate) fn take_all(&mut self) -> (r: Vec<LiveTask>)
    requires
      old(self).wf(),
    ensures
      final(self).wf(),
      final(self)@ == Set::<nat>::empty(),
  {
    let tracked here = *self.here.borrow();
    let mut r = Vec::new();
    let n = self.tasks.len();
    for i in 0..n
      invariant
        n == self.tasks@.len(),
        here@ == self.here@@,
        forall |j: int| #[trigger] self.owners@.contains_key(j) <==> i <= j < n,
        forall |j: int| i <= j < n ==> self.owner_ok(j),
    {
      let ghost before = *self;
      assert(self.owner_ok(i as int));
      let ptr = self.tasks[i];
      let tracked token = self.owners.borrow_mut().tracked_remove(i as int);
      Self::cancel(ptr, Tracked(&token), Tracked(&here));
      r.push(LiveTask { ptr, token: Tracked(token) });
      assert forall |j: int| i + 1 <= j < n implies self.owner_ok(j) by { assert(before.owner_ok(j)); }
    }
    self.tasks.clear();
    assert(self@ =~= Set::<nat>::empty());
    r
  }

  fn cancel(ptr: *mut TaskHeader, Tracked(token): Tracked<&OwnerToken>, Tracked(here): Tracked<&IsThread>)
    requires
      token.wf(ptr),
      token.header().ctx.thread() == here@,
  {
    let header = ptr_ref(ptr, Tracked(token.header_perm()));
    let tracked shared = &token.shared;
    let tracked inv = shared.local.borrow(here);
    open_local_invariant!(inv => local => {
      if let TaskState::Idle = header.state.read(Tracked(&local.state)) {
        header.state.write(Tracked(&mut local.state), TaskState::Finished);
        proof { shared.sm.cancel(&mut local.ghost_state); }
      }
    });
  }

  /// Polls a contained task and uses up its ticket. A finished task leaves the set and its
  /// future is dropped; one that was woken or yielded during the poll is queued again.
  /// If the poll panicked, the caller must continue the panic. `set` is the one that lists
  /// the ticket.
  pub fn poll(&mut self, ticket: Turn, Tracked(set): Tracked<&mut TicketSet>)
    -> (r: (PollResult<()>, Option<PanicPayload>))
    requires
      old(self).wf(),
      old(self)@.contains(ticket@),
      ticket.holder() == Some(old(set).id()),
    ensures
      final(self).wf(),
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

    let header = ticket.task.header();
    let tracked shared = &ticket.task.token.borrow().shared;
    let tracked inv = shared.local.borrow(&here);
    open_local_invariant!(inv => local => {
      header.state.write(Tracked(&mut local.state), TaskState::Running);
      proof {
        shared.sm.ticket_means_woken(ticket.holder(), &local.ghost_state, ticket.token.borrow(), &local.holder);
        shared.sm.keep_ticket(TaskState::Running, &mut local.ghost_state);
      }
    });

    let tracked mut owner = self.owners.borrow_mut().tracked_remove(i);
    assert forall |j: int| 0 <= j < self.tasks@.len() && j != i implies self.owner_ok(j) by {
      assert(old(self).owner_ok(j));
    }
    let (result, panic) = poll_future(&ticket.task, Tracked(&mut owner.future));
    match result {
      PollResult::Ready(()) => {
        let task = ticket.finish(Tracked(&here), Tracked(set));
        self.remove(task, Ghost(i), Tracked(owner));
      },
      _ => {
        proof {
          self.owners.borrow_mut().tracked_insert(i, owner);
          assert forall |j: int| 0 <= j < self.tasks@.len() implies self.owner_ok(j) by {
            assert(old(self).owner_ok(j));
          }
        }
        ticket.end_poll(Tracked(&here), Tracked(set));
      },
    }
    (result, panic)
  }

  /// Takes out the task at index `i`, whose owner token is out already, and drops its future.
  fn remove(&mut self, task: TaskRef, Ghost(i): Ghost<int>, Tracked(owner): Tracked<OwnerToken>)
    requires
      0 <= i < old(self).tasks@.len(),
      owner.wf(old(self).tasks@[i]),
      owner.owner.value().1 == i,
      owner.header().ctx.thread() == old(self).here@@,
      old(self).tasks@[i] == task.ptr,
      task.sm_id() == owner.sm_id(),
      forall |j: int| #[trigger] old(self).owners@.contains_key(j) <==> 0 <= j < old(self).tasks@.len() && j != i,
      forall |j: int| 0 <= j < old(self).tasks@.len() && j != i ==> old(self).owner_ok(j),
      forall |i: int, j: int| 0 <= i < j < old(self).tasks@.len() ==>
        #[trigger] old(self).tasks@[i]@.addr != #[trigger] old(self).tasks@[j]@.addr,
    ensures
      final(self).wf(),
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
    drop_owner(ptr, Tracked(owner));
  }
}

impl Turn {
  /// After the last poll.
  #[inline(always)]
  fn finish(self, Tracked(here): Tracked<&IsThread>, Tracked(set): Tracked<&mut TicketSet>) -> (r: TaskRef)
    requires
      here@ == self.task.spec_header().ctx.thread(),
      self.holder() == Some(old(set).id()),
    ensures
      r == self.task,
      final(set).id() == old(set).id(),
      final(set)@ == old(set)@.remove(self@),
  {
    proof { use_type_invariant(&self); }
    proof { use_type_invariant(&self.task); }
    let Turn { task, token: Tracked(token) } = self;
    {
      let header = task.header();
      let tracked shared = &task.token.borrow().shared;
      let tracked inv = shared.local.borrow(here);
      open_local_invariant!(inv => local => {
        header.state.write(Tracked(&mut local.state), TaskState::Finished);
        proof {
          // The cell is ahead of the ghost state for a moment, so `leave` cannot be used.
          shared.sm.ticket_means_woken(token.value(), &local.ghost_state, &token, &local.holder);
          set.delete_singleton(local.member.tracked_take());
          let tracked token = shared.sm.move_ticket(token.value(), None, token, &mut local.holder);
          shared.sm.use_up_ticket(TaskState::Finished, &mut local.ghost_state, token, &mut local.holder);
        }
      });
    }
    task
  }

  /// After a poll that returned `Pending`: waits for a wake, or queues the task again.
  #[inline(always)]
  fn end_poll(self, Tracked(here): Tracked<&IsThread>, Tracked(set): Tracked<&mut TicketSet>)
    requires
      here@ == self.task.spec_header().ctx.thread(),
      self.holder() == Some(old(set).id()),
    ensures
      final(set).id() == old(set).id(),
      final(set)@ == old(set)@.remove(self@),
  {
    proof { use_type_invariant(&self); }
    proof { use_type_invariant(&self.task); }
    let Turn { task, token: Tracked(token) } = self;
    let tracked mut token = Some(token);
    let state;
    {
      let header = task.header();
      let tracked shared = &task.token.borrow().shared;
      let tracked inv = shared.local.borrow(here);
      open_local_invariant!(inv => local => {
        proof { token = Some(local.leave(inv.constant(), &shared.sm, token.tracked_take(), set)); }
        state = header.state.read(Tracked(&local.state));
        if let TaskState::Running = state {
          header.state.write(Tracked(&mut local.state), TaskState::Idle);
          proof { shared.sm.use_up_ticket(TaskState::Idle, &mut local.ghost_state, token.tracked_take(), &mut local.holder); }
        } else {
          header.state.write(Tracked(&mut local.state), TaskState::Queued);
          proof {
            shared.sm.ticket_means_woken(None, &local.ghost_state, token.tracked_borrow(), &local.holder);
            shared.sm.keep_ticket(TaskState::Queued, &mut local.ghost_state);
          }
        }
      });
    }
    match state {
      TaskState::Running => { },
      TaskState::RunningDeferred =>
        push_woken(Ticket { task, token: Tracked(token.tracked_unwrap()) }, WakeQueue::Deferred),
      _ => push_woken(Ticket { task, token: Tracked(token.tracked_unwrap()) }, WakeQueue::Task),
    }
  }
}

}
