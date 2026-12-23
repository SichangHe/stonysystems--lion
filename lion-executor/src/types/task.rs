//! 🧑 "we should put the task and the future in the same allocation"
//! 🧑 "Some sort of arc thing by hand."
//! One system allocation per task: a header with the reference count and the flags the
//! executor needs, then the future.
//!
//! `TaskRef` is a thin counted pointer to it, for wakers. `Turn` is a `TaskRef` with the
//! right to poll the task now. `LiveTasks` owns the futures.
//! `task_state` says how these fit together, `task_raw` holds the trusted
//! leaves, `task_memory` what is built on them.

use std::future::Future;
use std::sync::Arc;
use vstd::atomic::{PAtomicU8, PAtomicUsize};
use vstd::cell::pcell::PCell;
use vstd::invariant::InvariantPredicate;
use vstd::prelude::*;
use vstd::raw_ptr::ptr_ref;
use vstd::resource::set::GhostSingleton;
use vstd::thread::{IsThread, ThreadId};
use vstd::tokens::{InstanceId, UniqueValueToken, ValueToken, ElementToken};
use vstd::{open_atomic_invariant, open_local_invariant};
use super::task_memory::*;
use super::task_raw::*;
use super::task_state::*;
use super::queues::{wake_into, LocalQueue, WokenEntry, WokenQueue};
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

  spec fn spec_header(self) -> TaskHeader {
    self.token@.header()
  }

  pub closed spec fn ref_token(self) -> RefToken {
    self.token@
  }

  pub closed spec fn ops(self) -> &'static dyn FutureOps {
    self.spec_header().ops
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
  pub(super) fn header(&self) -> (r: &TaskHeader)
    ensures
      *r == self.ref_token().header(),
      r.ops == self.ops(),
  {
    proof { use_type_invariant(self); }
    ptr_ref(self.ptr, Tracked(self.token.borrow().header_perm()))
  }

  /// Records a wake or yield of a task that is not idle; one during its poll goes into a plain
  /// flag. None if the task is idle: the caller must queue it.
  /// Only on the task's own thread. There the next poll sees what the waker wrote without the
  /// help of the state word, so nothing here writes to the word.
  #[inline(always)]
  fn note_wake(&self, to: WakeQueue, Tracked(here): Tracked<&IsThread>) -> (r: Option<Tracked<WakeNoted>>)
    requires
      here@ == self.spec_header().ctx.thread(),
    ensures
      r matches Some(noted) ==> noted@.sm_id() == self.sm_id(),
  {
    proof { use_type_invariant(self); }
    let header = self.header();
    let tracked shared = &self.token.borrow().shared;
    let tracked mut noted = None;
    let old;
    open_local_invariant!(shared.local.borrow(here) => local => {
      open_atomic_invariant!(shared.word.borrow() => word => {
        old = header.state.load(Tracked(&word.perm));
        proof {
          if old == RUNNING {
            shared.sm.ask_again(&mut local.ghost_again);
            noted = Some(word.noted_again(&local.ghost_again));
          } else if old != 0 {
            noted = Some(word.noted());
          }
        }
      });
      if old == RUNNING {
        // A wake on this thread goes before a yield: the task then runs before the others that
        // yielded. One from another thread does not change which queue a yield goes to.
        if let WakeQueue::Deferred = to {
          if let None = header.again.borrow(Tracked(&local.again)) {
            header.again.write(Tracked(&mut local.again), Some(WakeQueue::Deferred));
          }
        } else {
          header.again.write(Tracked(&mut local.again), Some(WakeQueue::Task));
        }
      }
    });
    if old == 0 {
      return None;
    }
    if old & BLOCK_ON != 0 {
      tls::set_block_on_woken(true);
    }
    Some(Tracked(noted.tracked_unwrap()))
  }

  /// Wakes the task on its own thread, handing this reference to the queue if it was idle.
  #[inline(always)]
  fn wake_here(self, to: WakeQueue, Tracked(here): Tracked<&IsThread>) -> (r: Tracked<WakeNoted>)
    requires
      here@ == self.spec_header().ctx.thread(),
      !to.is_remote(),
    ensures
      r@.sm_id() == self.sm_id(),
  {
    let (ptr, Tracked(token)) = self.into_parts();
    let Tracked(contents) = WokenQueue::contents_of(ptr, Tracked(&token), to);
    let step;
    open_local_invariant!(contents.borrow(here) => woken => {
      step = wake_into(ptr, Tracked(token), to, Tracked(&mut woken));
    });
    let (queued, Tracked(left), noted) = step;
    if !queued {
      // Another thread was faster.
      drop_ref(ptr, Tracked(left.tracked_unwrap()));
    }
    noted
  }

  /// Wakes the task from another thread. It is counted once more only if it was idle.
  fn wake_remote(&self) -> (r: Tracked<WakeNoted>)
    ensures r@.sm_id() == self.sm_id(),
  {
    proof { use_type_invariant(self); }
    let header = self.header();
    let tracked shared = &self.token.borrow().shared;
    let tracked mut noted = None;
    let old;
    open_atomic_invariant!(shared.word.borrow() => word => {
      old = header.state.load(Tracked(&word.perm));
      proof { if old != 0 && old != RUNNING { noted = Some(word.noted()); } }
    });
    if old == BLOCK_ON {
      // No queue. After each park `block_on` polls its future, so ending the park is enough.
      header.ctx.interrupt();
      return Tracked(noted.tracked_unwrap());
    }
    if old == FINISHED {
      return Tracked(noted.tracked_unwrap());
    }
    if old != 0 {
      // Due to be polled. This writes even if `WOKEN` is set already: only then does that poll
      // see what this thread wrote before the wake.
      let step;
      open_atomic_invariant!(shared.word.borrow() => word => {
        step = header.state.compare_exchange(Tracked(&mut word.perm), old, old | WOKEN);
        proof {
          if step is Ok {
            TaskState::lemma_woken(old);
            shared.sm.no_holder_without_ticket(&word.state, &word.holder);
            if word.state.value().has_ticket() {
              shared.sm.wake_again(&mut word.state);
            }
            if !(word.state.value() is Idle) { noted = Some(word.noted()); }
          }
        }
      });
      if step.is_ok() {
        return Tracked(noted.tracked_unwrap());
      }
    }
    let (ptr, token) = self.clone().into_parts();
    let (queued, noted) = header.ctx.remote().wake(ptr, token);
    if queued {
      // Only after the push: else a park could use up the interrupt and miss the task.
      header.ctx.interrupt();
    }
    noted
  }

  pub fn wake(self, queue: WakeQueue) -> (r: Tracked<WakeNoted>)
    requires !queue.is_remote(),
    ensures r@.sm_id() == self.sm_id(),
  {
    let (is_here, Tracked(here)) = self.header().ctx.is_here();
    if !is_here {
      return self.wake_remote();
    }
    match self.note_wake(queue, Tracked(&here)) {
      Some(noted) => noted,
      None => self.wake_here(queue, Tracked(&here)),
    }
  }

  /// Counts a new reference only if the task was idle.
  pub fn wake_by_ref(&self, queue: WakeQueue) -> (r: Tracked<WakeNoted>)
    requires !queue.is_remote(),
    ensures r@.sm_id() == self.sm_id(),
  {
    proof { use_type_invariant(self); }
    let header = self.header();
    let (is_here, Tracked(here)) = header.ctx.is_here();
    if !is_here {
      return self.wake_remote();
    }
    match self.note_wake(queue, Tracked(&here)) {
      Some(noted) => noted,
      None => self.clone().wake_here(queue, Tracked(&here)),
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
      return self.wake_remote();
    }
    match self.note_wake(WakeQueue::Deferred, Tracked(&here)) {
      Some(noted) => noted,
      None => self.clone().wake_here(WakeQueue::Deferred, Tracked(&here)),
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

/// A task with its ticket, on its way into or out of the local queue, whose set lists it.
/// Whoever pops it must poll it now.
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

  pub(super) fn split(self) -> (r: (TaskRef, Tracked<TaskSm::ticket>))
    ensures
      r.0@ == self@,
      r.1@.instance_id() == r.0.sm_id(),
      r.1@.value() == self.holder(),
  {
    proof { use_type_invariant(&self); }
    (self.task, self.token)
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
    !token.future.dropped(),
{
  let tracked OwnerToken { shared, owner, mut future, turn: _ } = token;
  let ghost (h, i) = owner.value();
  let ops = ptr_ref(ptr, Tracked(shared.sm.owner_guards_header(h, i, &owner))).ops;
  let panic = ops.drop_future(ptr as *mut u8, Tracked(&mut future));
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
    let tracked (Tracked(sm), Tracked(mut n_refs), _, _, Tracked(live_idx), Tracked(mut state), _, Tracked(mut holder), Tracked(turn), Tracked(ghost_again)) =
      TaskSm::Instance::initialize(None, None);
    let (c_n_refs, Tracked(n_refs_perm)) = PAtomicUsize::new(2);
    let (c_state, Tracked(state_perm)) = PAtomicU8::new(WOKEN);
    let (c_again, Tracked(again_perm)) = PCell::new(None);
    let (c_live_idx, Tracked(live_idx_perm)) = PCell::new(0usize);
    let (ptr, Tracked(header), Tracked(future)) =
      allocate(future, ctx, c_n_refs, c_state, c_again, c_live_idx, Ghost(sm.id()));
    let ghost h = header;
    let tracked (Tracked(r), Tracked(owner), Tracked(ticket)) =
      sm.allocate(h, &mut n_refs, header, &live_idx, &mut state, &mut holder);
    let tracked shared = TaskShared::new(
      h,
      sm,
      Count { perm: n_refs_perm, n_refs },
      Word { perm: state_perm, state, holder, listed: None, live: None },
      Local { live_idx: live_idx_perm, ghost_live_idx: live_idx, again: again_perm, ghost_again },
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
    let header = task.header();
    let tracked shared = &task.token.borrow().shared;
    open_atomic_invariant!(shared.word.borrow() => word => {
      header.state.store(Tracked(&mut word.perm), BLOCK_ON);
      proof {
        shared.sm.ticket_means_woken(None, &word.state, &ticket, &word.holder);
        shared.sm.use_up_ticket(TaskState::BlockOn, &mut word.state, ticket, &mut word.holder);
      }
    });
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
    &&& self.here@@ == self.ids().thread
    &&& self.owners_wf()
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
  pub fn new(here: Tracked<IsThread>, set: Tracked<TaskSet>, ids: Ghost<CtxIds>) -> (r: Self)
    requires
      here@@ == ids@.thread,
      set@.id() == ids@.live,
      set@@ == Set::<nat>::empty(),
    ensures
      r.wf(),
      r.ids() == ids@,
      r@ == Set::<nat>::empty(),
  {
    let r = LiveTasks { tasks: Vec::new(), owners: Tracked(Map::tracked_empty()), here, set, ids };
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

  /// Takes in a new task, for which `queue` now answers. The address cannot be in the set
  /// already: two owner references cannot share one. Refuses a task made for another executor.
  pub fn insert(&mut self, new: NewTask, ctx: &Arc<WakeCtx>, queue: &mut LocalQueue) -> (r: Option<Turn>)
    requires
      old(self).wf(),
      old(self).ids() == ctx.ids(),
      old(queue).wf(*old(self)),
      old(queue).no_turn(),
      old(queue).holder() == Some(ctx.ids().local),
    ensures
      final(self).wf(),
      final(self).ids() == old(self).ids(),
      r is None ==> *final(self) == *old(self) && *final(queue) == *old(queue),
      r matches Some(turn) ==> {
        &&& !old(self)@.contains(turn@) && final(self)@ == old(self)@.insert(turn@)
        &&& final(queue).wf(*final(self)) && final(queue).has_turn(turn@)
        &&& final(queue)@ == old(queue)@
        &&& final(queue).holder() == old(queue).holder() && turn.holder() == old(queue).holder()
      },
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
    proof {
      if queue@.contains(addr) {
        queue.lemma_live(*self);
        assert(exists |k: int| 0 <= k < queue@.len() && queue@[k] == addr);
      }
    }
    let Tracked(token) = Self::set_live_idx(ptr, Tracked(token), Tracked(self.here.borrow()), idx);
    let queue_set = queue.lend_set(Ghost(*old(self)), Ghost(addr));
    let Tracked(ticket) = self.admit(&task, Tracked(ticket), queue_set);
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
      queue.lemma_live_changed(*old(self), *self);
    }
    Some(Turn { task, token: Tracked(ticket) })
  }

  /// The step in which a new task becomes live and `queue` lists its ticket.
  fn admit(&mut self, task: &TaskRef, Tracked(ticket): Tracked<TaskSm::ticket>, Tracked(queue): Tracked<&mut TaskSet>)
    -> (r: Tracked<TaskSm::ticket>)
    requires
      old(self).set@.id() == old(self).ids().live,
      old(self).here@@ == old(self).ids().thread,
      !old(self).set@@.contains(task@),
      task.spec_header().ctx.ids() == old(self).ids(),
      ticket.instance_id() == task.sm_id(),
      ticket.value() is None,
      !old(queue)@.contains(task@),
      old(queue).id() == old(self).ids().local,
    ensures
      *final(self) == (LiveTasks { set: final(self).set, ..*old(self) }),
      final(self).set@.id() == old(self).set@.id(),
      final(self).set@@ == old(self).set@@.insert(task@),
      r@.instance_id() == task.sm_id(),
      r@.value() == Some(final(queue).id()),
      final(queue).id() == old(queue).id(),
      final(queue)@ == old(queue)@.insert(task@),
  {
    proof { use_type_invariant(task); }
    let tracked shared = &task.token.borrow().shared;
    let tracked mut listed = None;
    open_atomic_invariant!(shared.word.borrow() => word => {
      proof {
        shared.sm.ticket_means_woken(None, &word.state, &ticket, &word.holder);
        listed = Some(word.enter(shared.word@.constant(), &shared.sm, ticket, queue));
        word.live = Some(self.set.borrow_mut().insert(task@));
      }
    });
    Tracked(listed.tracked_unwrap())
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

  /// For an executor that goes away: takes out all tasks, in order, and empties the wake
  /// queues. Idle tasks come first: then no wake, from any thread, can queue one any more.
  pub(crate) fn shut_down(&mut self, ctx: &WakeCtx) -> (r: Vec<LiveTask>)
    requires
      old(self).wf(),
      old(self).ids() == ctx.ids(),
  {
    let tracked here = *self.here.borrow();
    let mut r = Vec::new();
    let n = self.tasks.len();
    assert forall |j: int| 0 <= j < n implies self.owner_ok(j) by { assert(old(self).owner_ok(j)); }
    for i in 0..n
      invariant
        n == self.tasks@.len(),
        here@ == self.ids().thread,
        self.set@.id() == self.ids().live,
        forall |j: int| #[trigger] self.owners@.contains_key(j) <==> i <= j < n,
        forall |j: int| i <= j < n ==> self.owner_ok(j),
    {
      let ghost before = *self;
      assert(self.owner_ok(i as int));
      let ptr = self.tasks[i];
      let tracked token = self.owners.borrow_mut().tracked_remove(i as int);
      Self::cancel(ptr, Tracked(&token), Tracked(self.set.borrow_mut()));
      r.push(LiveTask { ptr, token: Tracked(token) });
      assert forall |j: int| i + 1 <= j < n implies self.owner_ok(j) by { assert(before.owner_ok(j)); }
    }
    ctx.queue(WakeQueue::Task).shut_down(Tracked(&here), Tracked(self.set.borrow_mut()));
    ctx.queue(WakeQueue::Reactor).shut_down(Tracked(&here), Tracked(self.set.borrow_mut()));
    ctx.queue(WakeQueue::Deferred).shut_down(Tracked(&here), Tracked(self.set.borrow_mut()));
    ctx.remote().shut_down(Tracked(&here), Tracked(self.set.borrow_mut()));
    self.tasks.clear();
    r
  }

  /// Finishes the task if it is idle. Otherwise its ticket is in some queue, which goes away
  /// too, and it never gets idle again: no wake can queue it any more.
  fn cancel(
    ptr: *mut TaskHeader,
    Tracked(token): Tracked<&OwnerToken>,
    Tracked(set): Tracked<&mut TaskSet>,
  )
    requires
      token.wf(ptr),
      token.header().ctx.ids().live == old(set).id(),
    ensures
      final(set).id() == old(set).id(),
  {
    let header = ptr_ref(ptr, Tracked(token.header_perm()));
    let tracked shared = &token.shared;
    open_atomic_invariant!(shared.word.borrow() => word => {
      let step = header.state.compare_exchange(Tracked(&mut word.perm), 0, FINISHED);
      proof {
        if step is Ok {
          shared.sm.no_holder_without_ticket(&word.state, &word.holder);
          shared.sm.cancel(&mut word.state);
          set.delete_singleton(word.live.tracked_take());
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
      header.again.write(Tracked(&mut local.again), None);
      open_atomic_invariant!(shared.word.borrow() => word => {
        // Reads as well, so as to see what those wrote who set `WOKEN`.
        let _ = header.state.swap(Tracked(&mut word.perm), RUNNING);
        proof {
          shared.sm.ticket_means_woken(ticket.holder(), &word.state, ticket.token.borrow(), &word.holder);
          shared.sm.start_poll(&mut word.state, &mut owner.turn, &mut local.ghost_again);
        }
      });
    });

    assert forall |j: int| 0 <= j < self.tasks@.len() && j != i implies self.owner_ok(j) by {
      assert(old(self).owner_ok(j));
    }
    let (result, panic, Tracked(polled)) =
      poll_future(&ticket.task, Tracked(&mut owner.future), Tracked(&owner.turn));
    match result {
      PollResult::Ready(()) => {
        let task = ticket.finish(Tracked(set), Tracked(self.set.borrow_mut()), Tracked(&owner.future));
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
  /// After the last poll.
  #[inline(always)]
  fn finish(
    self,
    Tracked(set): Tracked<&mut TaskSet>,
    Tracked(live): Tracked<&mut TaskSet>,
    Tracked(future): Tracked<&FuturePerm>,
  ) -> (r: TaskRef)
    requires
      future.finished(),
      self.holder() == Some(old(set).id()),
      old(live).id() == self.task.spec_header().ctx.ids().live,
    ensures
      r == self.task,
      final(set).id() == old(set).id(),
      final(set)@ == old(set)@.remove(self@),
      final(live).id() == old(live).id(),
      final(live)@ == old(live)@.remove(self@),
  {
    proof { use_type_invariant(&self); }
    proof { use_type_invariant(&self.task); }
    let Turn { task, token: Tracked(token) } = self;
    {
      let header = task.header();
      let tracked shared = &task.token.borrow().shared;
      open_atomic_invariant!(shared.word.borrow() => word => {
        header.state.store(Tracked(&mut word.perm), FINISHED);
        proof {
          shared.sm.ticket_means_woken(token.value(), &word.state, &token, &word.holder);
          live.delete_singleton(word.live.tracked_take());
          let tracked token = word.leave(shared.word@.constant(), &shared.sm, token, set);
          shared.sm.use_up_ticket(TaskState::Finished, &mut word.state, token, &mut word.holder);
        }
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
    let Turn { task, token: Tracked(ticket0) } = self;
    let (ptr, Tracked(token)) = task.into_parts();
    let tracked shared = token.shared.dup();
    assert(shared.wf(token.token.element()));
    let tracked mut ticket = Some(ticket0);
    let mut is_idle = false;
    let again;
    open_local_invariant!(shared.local.borrow(here) => local => {
      let header = ptr_ref(ptr, Tracked(token.header_perm()));
      again = *header.again.borrow(Tracked(&local.again));
      if let None = again {
        let step;
        open_atomic_invariant!(shared.word.borrow() => word => {
          step = header.state.compare_exchange(Tracked(&mut word.perm), RUNNING, 0);
          proof {
            if step is Ok {
              let tracked t = ticket.tracked_take();
              shared.sm.ticket_means_woken(t.value(), &word.state, &t, &word.holder);
              let tracked t = word.leave(shared.word@.constant(), &shared.sm, t, set);
              shared.sm.go_idle(&mut word.state, t, &mut word.holder, &local.ghost_again);
            }
          }
        });
        is_idle = matches!(step, Ok(_));
      }
    });
    if is_idle {
      drop_ref(ptr, Tracked(token));
      return;
    }
    let to = match again { Some(to) => to, None => WakeQueue::Task };
    // Woken or yielded. The state word stays as it is until the next poll.
    let Tracked(contents) = WokenQueue::contents_of(ptr, Tracked(&token), to);
    let ghost k = contents.constant();
    open_local_invariant!(contents.borrow(here) => woken => {
      let tracked mut listed = None;
      open_atomic_invariant!(shared.word.borrow() => word => {
        proof {
          let tracked t = ticket.tracked_take();
          shared.sm.ticket_means_woken(t.value(), &word.state, &t, &word.holder);
          let tracked t = word.leave(shared.word@.constant(), &shared.sm, t, set);
          listed = Some(woken.list(k, ptr, &token, t, &mut word));
        }
      });
      let tracked entry = WokenEntry { task: token, ticket: listed.tracked_unwrap() };
      WokenQueue::push_listed(ptr, Tracked(entry), to, Tracked(&mut woken));
    });
  }
}

}
