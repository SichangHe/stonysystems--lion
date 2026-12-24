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
use vstd::atomic::{PAtomicU8, PAtomicUsize};
use vstd::cell::pcell::PCell;
use vstd::invariant::InvariantPredicate;
use vstd::multiset::Multiset;
use vstd::prelude::*;
use vstd::raw_ptr::ptr_ref;
use vstd::resource::set::GhostSingleton;
use vstd::thread::{IsThread, ThreadId};
use vstd::tokens::{InstanceId, UniqueValueToken, ValueToken, ElementToken};
use vstd::{open_atomic_invariant, open_local_invariant};
use super::task_raw::*;
use super::task_state::*;
use super::queues::{Entry, QueueSm, WokenEntry, WokenQueue};
#[cfg(verus_keep_ghost)]
use super::queues::seen_ok;
use super::waker::CtxIds;
use super::global_queue::{Arrival, IdLog, IdSm, IdSource, LiveIds};
use super::{PollResult, WakeCtx, TID};

verus! {

pub tracked struct RefToken {
  pub tracked shared: TaskShared,
  pub tracked token: TaskSm::refs,
  /// The task is no longer new.
  pub tracked accepted: Option<TaskSm::accepted>,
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
    &&& self.accepted matches Some(a) ==> a.instance_id() == self.shared.sm.id()
  }

  pub proof fn header_perm(tracked &self) -> (tracked r: &HeaderPerm)
    requires self.token.instance_id() == self.shared.sm.id(),
    ensures *r == self.token.element(),
  {
    self.shared.sm.ref_guards_header(self.token.element(), &self.token)
  }
}

impl RefToken {
  pub open spec fn bits_key(self) -> BitsKey {
    TaskShared::bits_key(self.token.element(), self.token.instance_id())
  }

  proof fn dup_accepted(tracked &self) -> (tracked r: Option<TaskSm::accepted>)
    ensures r == self.accepted,
  {
    match &self.accepted {
      Some(a) => Some(a.clone()),
      None => None,
    }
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

  /// How the logs name the task.
  pub closed spec fn id(self) -> TID {
    self.spec_header().id@
  }

  pub closed spec fn ctx_ids(self) -> CtxIds {
    self.spec_header().ctx.ids()
  }

  pub closed spec fn ref_token(self) -> RefToken {
    self.token@
  }

  pub closed spec fn vtable(self) -> &'static TaskVTable {
    self.spec_header().vtable
  }

  /// It is no longer new. Wakers point only to such tasks.
  pub closed spec fn accepted(self) -> bool {
    self.token@.accepted is Some
  }

  /// Trusted glue makes up the token: see `from_waker_data`.
  pub(super) fn from_raw(ptr: *mut TaskHeader, token: Tracked<RefToken>) -> (r: Self)
    requires
      token@.wf(ptr),
    ensures
      r.ptr() == ptr,
      r@ == ptr@.addr,
      r.ref_token() == token@,
      r.accepted() == token@.accepted is Some,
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

  /// Reads the bits. On the task's own thread that is enough if the task is queued or done:
  /// nobody else starts its next poll.
  #[inline(always)]
  fn peek(&self) -> (r: (u8, Tracked<Option<WakeNoted>>))
    requires
      self.accepted(),
    ensures
      r.0 != 0 && r.0 != RUNNING ==> (r.1@ matches Some(noted) && noted.sm_id() == self.sm_id()),
  {
    proof { use_type_invariant(self); }
    let header = self.header();
    let tracked token = self.token.borrow();
    let tracked shared = &token.shared;
    let tracked mut noted = None;
    let v;
    open_atomic_invariant!(shared.bits.borrow() => bits => {
      v = header.bits.load(Tracked(&bits.perm));
      proof {
        if v != 0 && v != 2 { noted = Some(bits.noted(token.bits_key())); }
      }
    });
    (v, Tracked(noted))
  }

  /// Sets `QUEUED`. If the task was idle, the wake is won, and the ticket is for the global queue.
  /// What this thread wrote before is visible to the task's next poll, also if another thread won:
  /// this changes the bits in any case, and the worker swaps them just before the poll.
  #[inline(always)]
  fn set_queued(&self) -> (r: (bool, Tracked<Option<(TaskSm::ticket, GhostSingleton<nat>)>>, Tracked<Option<WakeNoted>>))
    requires
      self.accepted(),
    ensures
      if r.0 {
        r.1@ matches Some((ticket, member)) && {
          &&& ticket.instance_id() == self.sm_id() && ticket.value() == Some(Place::Sent)
          &&& member.id() == self.ctx_ids().members && member@ == self@
        }
      } else {
        r.2@ matches Some(noted) && noted.sm_id() == self.sm_id()
      },
  {
    proof { use_type_invariant(self); }
    let header = self.header();
    let tracked token = self.token.borrow();
    let tracked shared = &token.shared;
    let tracked mut won = None;
    let tracked mut noted = None;
    let Tracked(wake_log) = header.ctx.local().wake_log();
    let v;
    // One step wins the wake and logs that the task is on its way.
    open_atomic_invariant!(shared.bits.borrow() => bits => {
      open_atomic_invariant!(wake_log.inv() => global => {
        let ghost before = bits;
        v = header.bits.fetch_or(Tracked(&mut bits.perm), QUEUED);
        proof {
          let k = token.bits_key();
          match bits.wake(k, &shared.sm, token.accepted.tracked_borrow(), before) {
            Some((ticket, member)) => {
              let tracked waking = wake_log.wake(k.id, &mut global);
              won = Some((bits.send(k, &shared.sm, ticket, &waking), member));
            },
            None => { },
          }
          noted = Some(bits.noted(k));
        }
      });
    });
    if v & BLOCK_ON != 0 {
      header.ctx.wake_block_on();
    }
    (v == 0, Tracked(won), Tracked(noted))
  }

  /// Puts the task, whose wake was just won, into the global queue, with a new reference.
  fn send(&self, Tracked(won): Tracked<(TaskSm::ticket, GhostSingleton<nat>)>) -> (r: Tracked<WakeNoted>)
    requires
      self.accepted(),
      won.0.instance_id() == self.sm_id() && won.0.value() == Some(Place::Sent),
      won.1.id() == self.ctx_ids().members && won.1@ == self@,
    ensures
      r@.sm_id() == self.sm_id(),
  {
    let tracked (ticket, member) = won;
    let turn = Turn::new(self.clone(), Tracked(ticket), Tracked(member));
    // This reference keeps the header until `send` returns.
    let Tracked(sent) = self.header().ctx.send(Arrival::Woken(turn), Tracked(None));
    Tracked(WakeNoted::sent(&sent, self))
  }

  /// Wakes the task on its own thread. If it is idle, this reference goes into the local queue.
  #[inline(always)]
  fn wake_here(self, Tracked(here): Tracked<&IsThread>) -> (r: Tracked<WakeNoted>)
    requires
      here@ == self.spec_header().ctx.thread(),
      self.accepted(),
    ensures
      r@.sm_id() == self.sm_id(),
  {
    let (ptr, Tracked(token)) = self.into_parts();
    let tracked shared = token.shared.dup();
    assert(shared.wf(token.token.element()));
    let Tracked(queue) = WokenQueue::inv_of(ptr, Tracked(&token));
    let tracked inv = queue.borrow(here);
    let tracked mut token = Some(token);
    let tracked mut noted = None;
    let v;
    open_local_invariant!(inv => woken => {
      let ghost before = woken;
      let ghost k = inv.constant();
      let tracked mut entry = None;
      let header = ptr_ref(ptr, Tracked(token.tracked_borrow().header_perm()));
      open_atomic_invariant!(shared.bits.borrow() => bits => {
        let ghost old_bits = bits;
        v = header.bits.fetch_or(Tracked(&mut bits.perm), QUEUED);
        proof {
          let bk = token->0.bits_key();
          let tracked won = bits.wake(bk, &shared.sm, token.tracked_borrow().accepted.tracked_borrow(), old_bits);
          noted = Some(bits.noted(bk));
          match won {
            Some((ticket, member)) => {
              let tracked task = token.tracked_take();
              let tracked ticket = woken.list(k, &mut bits, &task, ptr, ticket);
              entry = Some(WokenEntry { task, ticket, member });
            },
            None => { },
          }
        }
      });
      if v == 0 {
        WokenQueue::push(ptr, Tracked(entry.tracked_unwrap()), Tracked(&mut woken), Ghost(k), Ghost(before));
      }
    });
    if v != 0 {
      drop_ref(ptr, Tracked(token.tracked_unwrap()));
    }
    Tracked(noted.tracked_unwrap())
  }

  /// This and the next two are what a waker does: see `TaskRef::accepted`.
  pub fn wake(self) -> (r: Tracked<WakeNoted>)
    requires self.accepted(),
    ensures r@.sm_id() == self.sm_id(),
  {
    let (is_here, Tracked(here)) = self.header().ctx.is_here();
    if is_here {
      let (v, Tracked(noted)) = self.peek();
      if v == 0 {
        return self.wake_here(Tracked(&here));
      }
      if v != RUNNING && v & BLOCK_ON == 0 {
        return Tracked(noted.tracked_unwrap());
      }
    }
    let (won, Tracked(ticket), Tracked(noted)) = self.set_queued();
    if won {
      self.send(Tracked(ticket.tracked_unwrap()))
    } else {
      Tracked(noted.tracked_unwrap())
    }
  }

  /// Counts a new reference only if the task was idle.
  pub fn wake_by_ref(&self) -> (r: Tracked<WakeNoted>)
    requires self.accepted(),
    ensures r@.sm_id() == self.sm_id(),
  {
    let (is_here, Tracked(here)) = self.header().ctx.is_here();
    if is_here {
      let (v, Tracked(noted)) = self.peek();
      if v == 0 {
        return self.clone().wake_here(Tracked(&here));
      }
      if v != RUNNING && v & BLOCK_ON == 0 {
        return Tracked(noted.tracked_unwrap());
      }
    }
    let (won, Tracked(ticket), Tracked(noted)) = self.set_queued();
    if won {
      self.send(Tracked(ticket.tracked_unwrap()))
    } else {
      Tracked(noted.tracked_unwrap())
    }
  }

  /// The task yields: its poll is about to return `Pending`, and it wants to run again after
  /// others. Outside of its poll this is a wake.
  pub fn defer(&self) -> (r: Tracked<WakeNoted>)
    requires self.accepted(),
    ensures r@.sm_id() == self.sm_id(),
  {
    let (is_here, _) = self.header().ctx.is_here();
    if is_here {
      // It may have been woken in this poll already, by any thread.
      if let Some(noted) = self.set_yielded(RUNNING) {
        return noted;
      }
      if let Some(noted) = self.set_yielded(RUNNING_WOKEN) {
        return noted;
      }
    }
    self.wake_by_ref()
  }

  /// Marks the task, if its bits are `v`, as one that yields.
  #[inline(always)]
  fn set_yielded(&self, v: u8) -> (r: Option<Tracked<WakeNoted>>)
    requires v == 2 || v == 3,
    ensures r matches Some(noted) ==> noted@.sm_id() == self.sm_id(),
  {
    proof { use_type_invariant(self); }
    let header = self.header();
    let tracked token = self.token.borrow();
    let tracked shared = &token.shared;
    let tracked mut noted = None;
    let r;
    open_atomic_invariant!(shared.bits.borrow() => bits => {
      r = header.bits.compare_exchange(Tracked(&mut bits.perm), v, RUNNING_YIELDED);
      proof {
        if r is Ok {
          shared.sm.keep_ticket(TaskState::RunningYielded, &mut bits.state);
          noted = Some(bits.noted(token.bits_key()));
        }
      }
    });
    if r.is_ok() { Some(Tracked(noted.tracked_unwrap())) } else { None }
  }
}

impl Clone for TaskRef {
  fn clone(&self) -> (r: Self)
    ensures
      r@ == self@,
      r.sm_id() == self.sm_id(),
      r.ref_token().header() == self.ref_token().header(),
      r.accepted() == self.accepted(),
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
      token: Tracked(RefToken { shared: token.shared.dup(), token: new_ref.tracked_unwrap(), accepted: token.dup_accepted() }),
    }
  }
}

/// Gives one reference back; the last one frees the task.
pub(super) fn drop_ref(ptr: *mut TaskHeader, Tracked(token): Tracked<RefToken>)
  requires
    token.wf(ptr),
{
  let tracked RefToken { shared, token, accepted: _ } = token;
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
    &&& self.task.accepted()
  }

  pub closed spec fn holder(self) -> Holder {
    self.token@.value()
  }

  pub closed spec fn thread(self) -> ThreadId {
    self.task.spec_header().ctx.thread()
  }

  /// How the logs name the task.
  pub closed spec fn id(self) -> TID {
    self.task.id()
  }

  pub closed spec fn ctx_ids(self) -> CtxIds {
    self.task.ctx_ids()
  }

  pub(super) fn new(task: TaskRef, token: Tracked<TaskSm::ticket>, member: Tracked<GhostSingleton<nat>>) -> (r: Self)
    requires
      token@.instance_id() == task.sm_id(),
      member@@ == task@ && member@.id() == task.ref_token().header().ctx.ids().members,
      task.accepted(),
    ensures
      r@ == task@,
      r.holder() == token@.value(),
      r.thread() == task.ref_token().header().ctx.thread(),
      r.id() == task.ref_token().header().id@,
      r.ctx_ids() == task.ref_token().header().ctx.ids(),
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
  drop_ref(ptr, Tracked(RefToken { shared, token, accepted: None }));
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

  pub(super) fn new(ptr: *mut TaskHeader, token: Tracked<OwnerToken>) -> Self
    requires token@.wf(ptr) && token@.future.pollable(),
  {
    LiveTask { ptr, token }
  }

  pub closed spec fn sm_id(self) -> InstanceId {
    self.token@.sm_id()
  }

  pub closed spec fn spec_header(self) -> TaskHeader {
    self.token@.header()
  }
}

/// A new task. It has no ticket yet: a task gets its first one when it becomes live.
pub struct NewTask {
  live: LiveTask,
  task: TaskRef,
  newcomer: Tracked<TaskSm::newcomer>,
  /// That no log of the executor names the task yet.
  fresh: Tracked<IdSm::fresh>,
}

/// A new task that the executor is about to accept: its log names it, or will at the next event.
pub struct NewParts {
  live: LiveTask,
  task: TaskRef,
  newcomer: Tracked<TaskSm::newcomer>,
  waiting: Tracked<IdSm::waiting>,
}

impl View for NewParts {
  type V = nat;

  closed spec fn view(&self) -> nat {
    self.task@
  }
}

impl NewParts {
  pub closed spec fn id(self) -> TID {
    self.task.id()
  }

  pub closed spec fn ctx_ids(self) -> CtxIds {
    self.task.ctx_ids()
  }

  #[verifier::type_invariant]
  spec fn wf(self) -> bool {
    &&& self.live@ == self.task@ && self.live.sm_id() == self.task.sm_id()
    &&& self.newcomer@.instance_id() == self.task.sm_id()
    &&& self.waiting@.element() == self.id() && self.waiting@.instance_id() == self.ctx_ids().tasks
  }

  /// From its place in the local queue.
  pub(super) fn from_entry(
    ptr: *mut TaskHeader,
    Tracked(task): Tracked<RefToken>,
    Tracked(owner): Tracked<OwnerToken>,
    newcomer: Tracked<TaskSm::newcomer>,
    waiting: Tracked<IdSm::waiting>,
  ) -> (r: Self)
    requires
      task.wf(ptr),
      owner.wf(ptr) && owner.future.pollable(),
      owner.sm_id() == task.token.instance_id(),
      newcomer@.instance_id() == task.token.instance_id(),
      waiting@.element() == task.header().id@ && waiting@.instance_id() == task.header().ctx.ids().tasks,
    ensures
      r@ == ptr@.addr,
      r.id() == task.header().id@,
      r.ctx_ids() == task.header().ctx.ids(),
  {
    let live = LiveTask { ptr, token: Tracked(owner) };
    NewParts { live, task: TaskRef::from_raw(ptr, Tracked(task)), newcomer, waiting }
  }
}

impl NewTask {
  pub closed spec fn id(self) -> TID {
    self.task.id()
  }

  pub closed spec fn ctx_ids(self) -> CtxIds {
    self.task.ctx_ids()
  }

  #[verifier::type_invariant]
  spec fn wf(self) -> bool {
    &&& self.live@ == self.task@ && self.live.sm_id() == self.task.sm_id()
    &&& self.newcomer@.instance_id() == self.task.sm_id()
    &&& self.fresh@.element() == self.id() && self.fresh@.instance_id() == self.ctx_ids().tasks
  }

  /// The executor took it out of the global queue, and is about to name it to its log.
  pub fn log_spawn(self, Tracked(ids): Tracked<&mut IdLog>) -> (r: NewParts)
    requires
      old(ids).id() == self.ctx_ids().tasks,
    ensures
      r.id() == self.id() && r.ctx_ids() == self.ctx_ids(),
      final(ids).id() == old(ids).id(),
      !old(ids)@.contains(self.id()),
      final(ids)@ == old(ids)@.insert(self.id()),
  {
    proof { use_type_invariant(&self); }
    let NewTask { live, task, newcomer, fresh: Tracked(fresh) } = self;
    NewParts { live, task, newcomer, waiting: Tracked(ids.log_spawn(fresh)) }
  }

  /// All that its entry in the local queue stands for.
  pub(super) fn into_parts(self) -> (r: (
    *mut TaskHeader, Tracked<RefToken>, Tracked<OwnerToken>, Tracked<TaskSm::newcomer>, Tracked<IdSm::fresh>,
  ))
    ensures
      ({
        let (ptr, task, owner, newcomer, fresh) = (r.0, r.1@, r.2@, r.3@, r.4@);
        &&& task.wf(ptr) && task.accepted is None
        &&& task.header().ctx.ids() == self.ctx_ids()
        &&& owner.wf(ptr) && owner.future.pollable()
        &&& owner.sm_id() == task.token.instance_id()
        &&& owner.header().ctx == task.header().ctx && owner.header().id == task.header().id
        &&& newcomer.instance_id() == task.token.instance_id()
        &&& fresh.instance_id() == self.ctx_ids().tasks && fresh.element() == task.header().id@
      }),
  {
    proof { use_type_invariant(&self); }
    let NewTask { live, task, newcomer: Tracked(newcomer), fresh } = self;
    proof { use_type_invariant(&live); }
    proof { use_type_invariant(&task); }
    let (ptr, Tracked(owner)) = live.into_parts();
    let (ptr2, Tracked(mut token)) = task.into_parts();
    proof {
      same_address_same_task(token.header_perm(), owner.header_perm());
      token.accepted = None;
    }
    (ptr, Tracked(token), Tracked(owner), Tracked(newcomer), fresh)
  }

  pub fn new<F: Future<Output = ()> + Send + 'static>(future: F, ctx: Arc<WakeCtx>) -> (r: Self)
    ensures r.ctx_ids() == ctx.ids(),
  {
    let (id, Tracked(fresh)) = IdSource::fresh(ctx.local().ids());
    let tracked (Tracked(sm), Tracked(mut n_refs), _, _, Tracked(live_idx), Tracked(state), _, Tracked(newcomer), _, Tracked(holder), Tracked(turn)) =
      TaskSm::Instance::initialize(None, None);
    let (c_n_refs, Tracked(n_refs_perm)) = PAtomicUsize::new(2);
    let (c_bits, Tracked(bits_perm)) = PAtomicU8::new(NEW);
    let (c_live_idx, Tracked(live_idx_perm)) = PCell::new(0usize);
    let (ptr, Tracked(header), Tracked(future)) =
      allocate(future, ctx, c_n_refs, c_bits, c_live_idx, Ghost(sm.id()), id);
    let ghost h = header;
    let tracked (Tracked(r), Tracked(owner)) = sm.allocate(h, &mut n_refs, header, &live_idx);
    let tracked shared = TaskShared::new(
      h,
      sm,
      Count { perm: n_refs_perm, n_refs },
      Bits { perm: bits_perm, state, holder, listed: None, live: None, member: None, slot: None },
      LiveIdx { cell: live_idx_perm, idx: live_idx },
    );
    let tracked shared2 = shared.dup();
    NewTask {
      live: LiveTask { ptr, token: Tracked(OwnerToken { shared: shared2, owner, future, turn }) },
      task: TaskRef { ptr, token: Tracked(RefToken { shared, token: r, accepted: None }) },
      newcomer: Tracked(newcomer.tracked_unwrap()),
      fresh: Tracked(fresh),
    }
  }
}

impl NewTask {
  /// Turns the task into a stand-in for `block_on`'s future: it can be woken and can yield,
  /// but never polled or queued.
  pub fn into_block_on(self) -> (r: TaskRef)
    ensures r.accepted(),
  {
    let (ptr, Tracked(token), Tracked(owner), Tracked(newcomer), _) = self.into_parts();
    let tracked mut token = token;
    let tracked shared = token.shared.dup();
    assert(shared.wf(token.token.element()));
    let tracked mut accepted = None;
    {
      let header = ptr_ref(ptr, Tracked(token.header_perm()));
      open_atomic_invariant!(shared.bits.borrow() => bits => {
        header.bits.store(Tracked(&mut bits.perm), BLOCK_ON);
        proof {
          shared.sm.newcomer_is_new(&bits.state, &newcomer);
          shared.sm.no_holder_without_ticket(&bits.state, &bits.holder);
          accepted = Some(shared.sm.turn_away(TaskState::BlockOn, &mut bits.state, newcomer));
        }
      });
    }
    proof { token.accepted = Some(accepted.tracked_unwrap()); }
    let _future = LiveTask { ptr, token: Tracked(owner) };
    TaskRef::from_raw(ptr, Tracked(token))
  }
}

/// The accepted, unfinished tasks of one executor. `shut_down` must take them out: dropping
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
  /// Their IDs.
  live_ids: Tracked<LiveIds>,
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
    &&& self.live_ids@.wf() && self.live_ids@.id() == self.ids().tasks
    &&& self.owners_wf()
  }

  /// A task here has this ID.
  pub open spec fn has_id(self, id: TID) -> bool {
    exists |r: nat| #[trigger] self@.contains(r) && self.id(r) == id
  }

  /// The entry is of a task here, or of a new one with an ID that no task here has.
  pub open spec fn names_one(self, e: Entry) -> bool {
    if e.spawned { !self.has_id(e.id) } else { self@.contains(e.addr) && self.id(e.addr) == e.id }
  }

  /// And they are of different tasks.
  pub open spec fn names(self, entries: Seq<Entry>) -> bool {
    &&& forall |i: int| 0 <= i < entries.len() ==> self.names_one(#[trigger] entries[i])
    &&& forall |i: int, j: int| 0 <= i < j < entries.len() ==> (#[trigger] entries[i]).differs(#[trigger] entries[j])
  }

  /// The task at the address `r`, as the logs name it.
  pub closed spec fn id(self, r: nat) -> TID {
    self.owners@[self.index(r)].header().id@
  }

  /// Different tasks have different IDs.
  pub proof fn lemma_ids(&self)
    requires self.wf(),
    ensures
      forall |a: nat, b: nat| self@.contains(a) && self@.contains(b)
        && #[trigger] self.id(a) == #[trigger] self.id(b) ==> a == b,
  {
    assert forall |a: nat, b: nat| self@.contains(a) && self@.contains(b)
      && #[trigger] self.id(a) == #[trigger] self.id(b) implies a == b by {
      self.lemma_index_of(a);
      self.lemma_index_of(b);
      let (i, j) = (self.index(a), self.index(b));
      if i < j { assert(self.id_at(i) != self.id_at(j)); }
      if j < i { assert(self.id_at(j) != self.id_at(i)); }
    }
  }

  /// The tasks that are in both are the same.
  pub open spec fn keeps(self, old: Self) -> bool {
    forall |r: nat| self@.contains(r) && old@.contains(r) ==>
      #[trigger] self.id(r) == old.id(r) && self.sm_id(r) == old.sm_id(r)
  }

  spec fn id_at(self, i: int) -> TID {
    self.owners@[i].header().id@
  }

  spec fn owners_wf(self) -> bool {
    &&& forall |i: int| #[trigger] self.owners@.contains_key(i) <==> 0 <= i < self.tasks@.len()
    &&& forall |i: int| 0 <= i < self.tasks@.len() ==> self.owner_ok(i)
    &&& forall |i: int, j: int| 0 <= i < j < self.tasks@.len() ==>
          #[trigger] self.tasks@[i]@.addr != #[trigger] self.tasks@[j]@.addr
    &&& self.ids_ok()
  }

  /// `live_ids` has the IDs of these tasks.
  spec fn ids_ok(self) -> bool {
    &&& forall |i: int| 0 <= i < self.tasks@.len() ==> self.live_ids@@.contains(#[trigger] self.id_at(i))
    &&& forall |i: int, j: int| 0 <= i < j < self.tasks@.len() ==>
          #[trigger] self.id_at(i) != #[trigger] self.id_at(j)
    &&& forall |id: TID| #[trigger] self.live_ids@@.contains(id) ==>
          exists |i: int| 0 <= i < self.tasks@.len() && #[trigger] self.id_at(i) == id
  }

  /// `ids_ok`, but the task at index `i` is no longer live.
  spec fn ids_ok_without(self, i: int) -> bool {
    &&& self.live_ids@.wf() && self.live_ids@.id() == self.ids().tasks
    &&& forall |j: int| 0 <= j < self.tasks@.len() && j != i ==>
          self.live_ids@@.contains(#[trigger] self.id_at(j))
    &&& forall |j: int, k: int| 0 <= j < k < self.tasks@.len() && j != i && k != i ==>
          #[trigger] self.id_at(j) != #[trigger] self.id_at(k)
    &&& forall |id: TID| #[trigger] self.live_ids@@.contains(id) ==>
          exists |j: int| 0 <= j < self.tasks@.len() && j != i && #[trigger] self.id_at(j) == id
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
  pub fn new(
    here: Tracked<IsThread>,
    set: Tracked<TaskSet>,
    members: Tracked<TaskSet>,
    live_ids: Tracked<LiveIds>,
    ids: Ghost<CtxIds>,
  ) -> (r: Self)
    requires
      here@@ == ids@.thread,
      set@.id() == ids@.live,
      set@@ == Set::<nat>::empty(),
      members@.id() == ids@.members,
      members@@ == Set::<nat>::empty(),
      live_ids@.wf() && live_ids@.id() == ids@.tasks,
      live_ids@@ == Set::<TID>::empty(),
    ensures
      r.wf(),
      r.yielded() == live_ids@.yielded(),
      r.ids() == ids@,
      r@ == Set::<nat>::empty(),
  {
    let r = LiveTasks { tasks: Vec::new(), owners: Tracked(Map::tracked_empty()), here, set, members, live_ids, ids };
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

  /// Its ID is one of `live_ids`.
  proof fn lemma_has_id(&self, id: TID)
    requires self.wf(),
    ensures self.has_id(id) ==> self.live_ids@@.contains(id),
  {
    if self.has_id(id) {
      let r = choose |r: nat| #[trigger] self@.contains(r) && self.id(r) == id;
      self.lemma_index_of(r);
      assert(self.live_ids@@.contains(self.id_at(self.index(r))));
    }
  }

  /// The tasks that yielded and are in the global queue.
  pub closed spec fn yielded(self) -> Multiset<TID> {
    self.live_ids@.yielded()
  }

  pub(super) proof fn lemma_waiting(tracked &self, tracked waiting: &IdSm::waiting)
    requires
      self.wf(),
      waiting.instance_id() == self.ids().tasks,
    ensures
      !self.has_id(waiting.element()),
  {
    self.live_ids.borrow().lemma_waiting(waiting);
    self.lemma_has_id(waiting.element());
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
      token.header().id@ == self.id(ptr@.addr as nat),
      token.header().ctx.ids() == self.ids(),
  {
    self.lemma_index_of(ptr@.addr as nat);
    self.lemma_same_task(token, ptr, self.index(ptr@.addr as nat));
    assert(self.owner_ok(self.index(ptr@.addr as nat)));
  }

  pub(super) proof fn lemma_same_sm(tracked &self, tracked task: &TaskRef)
    requires
      self.wf(),
      self@.contains(task@),
    ensures
      task.sm_id() == self.sm_id(task@),
      task.id() == self.id(task@),
  {
    use_type_invariant(task);
    self.lemma_same_token(task.token.borrow(), task.ptr);
  }

  /// Takes in a new task, for a poll. The address cannot be in the set already: two owner
  /// references cannot share one.
  pub fn accept(&mut self, new: NewParts, Tracked(turn): Tracked<&mut TaskSet>) -> (r: Turn)
    requires
      old(self).wf(),
      old(self).ids() == new.ctx_ids(),
      old(turn).id() == old(self).ids().turn,
      old(turn)@ == Set::<nat>::empty(),
    ensures
      final(self).wf(),
      final(self).ids() == old(self).ids(),
      !old(self)@.contains(r@) && final(self)@ == old(self)@.insert(r@),
      r@ == new@,
      !old(self).has_id(new.id()),
      final(self).yielded() == old(self).yielded(),
      final(self).keeps(*old(self)),
      final(self).id(r@) == new.id(),
      r.id() == new.id(),
      r.ctx_ids() == final(self).ids(),
      r.holder() == Some(Place::Listed(final(turn).id())),
      final(turn).id() == old(turn).id(),
      final(turn)@ == old(turn)@.insert(r@),
  {
    proof { use_type_invariant(&new); }
    let NewParts { live, task, newcomer: Tracked(newcomer), waiting: Tracked(waiting) } = new;
    proof { self.lemma_waiting(&waiting); }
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
    let r = self.admit(task, Tracked(newcomer), Tracked(turn));
    self.tasks.push(ptr);
    proof {
      self.live_ids.borrow_mut().accept(waiting);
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
      assert forall |r: nat| old(self)@.contains(r) implies
        #[trigger] self.id(r) == old(self).id(r) && self.sm_id(r) == old(self).sm_id(r) by {
        let i = old(self).lemma_index_of(r);
        old(self).lemma_index_of(r);
        self.lemma_contains_index(i);
        self.lemma_index_of(r);
        assert(self.index(r) == i && old(self).index(r) == i);
      }
    }
    proof {
      assert(self.id_at(idx as int) == new.id());
      assert forall |i: int| 0 <= i < idx implies #[trigger] self.id_at(i) == old(self).id_at(i) by { }
      assert forall |id: TID| #[trigger] self.live_ids@@.contains(id) implies
        exists |i: int| 0 <= i < self.tasks@.len() && #[trigger] self.id_at(i) == id by {
        if id == new.id() {
          assert(self.id_at(idx as int) == id);
        } else {
          let i = choose |i: int| 0 <= i < idx && #[trigger] old(self).id_at(i) == id;
          assert(self.id_at(i) == id);
        }
      }
    }
    r
  }

  /// Takes back a task from the global queue, for a poll.
  pub fn resume(&mut self, sent: Turn, Tracked(turn): Tracked<&mut TaskSet>) -> (r: Turn)
    requires
      old(self).wf(),
      sent.ctx_ids() == old(self).ids(),
      sent.holder() == Some(Place::Sent) || sent.holder() == Some(Place::Yielded),
      old(turn).id() == old(self).ids().turn,
      old(turn)@ == Set::<nat>::empty(),
    ensures
      final(self).wf(),
      final(self).ids() == old(self).ids(),
      final(self)@ == old(self)@ && final(self).keeps(*old(self)),
      if sent.holder() == Some(Place::Yielded) {
        &&& old(self).yielded().count(sent.id()) > 0
        &&& final(self).yielded() == old(self).yielded().remove(sent.id())
      } else {
        final(self).yielded() == old(self).yielded()
      },
      final(self)@.contains(r@) && final(self).id(r@) == r.id(),
      r.id() == sent.id(),
      r.ctx_ids() == final(self).ids(),
      r.holder() == Some(Place::Listed(final(turn).id())),
      final(turn).id() == old(turn).id(),
      final(turn)@ == old(turn)@.insert(r@),
  {
    proof { use_type_invariant(&sent); }
    let Turn { task, token: Tracked(ticket), member: Tracked(member) } = sent;
    proof { use_type_invariant(&task); }
    proof {
      member.agree(self.members());
      self.lemma_same_sm(&task);
    }
    let tracked mut listed = None;
    {
      let tracked shared = &task.token.borrow().shared;
      open_atomic_invariant!(shared.bits.borrow() => bits => {
        proof {
          shared.sm.ticket_means_woken(ticket.value(), &bits.state, &ticket, &bits.holder);
          let k = task.token@.bits_key();
          let tracked ticket = if ticket.value() == Some(Place::Yielded) {
            bits.end_yield(k, &shared.sm, ticket, self.live_ids.borrow_mut())
          } else {
            bits.arrive(k, &shared.sm, ticket)
          };
          listed = Some(bits.enter(k, &shared.sm, ticket, turn));
        }
      });
    }
    proof {
      self.lemma_keeps(*old(self));
    }
    Turn::new(task, Tracked(listed.tracked_unwrap()), Tracked(member))
  }

  /// Only which tasks yielded changed.
  proof fn lemma_keeps(&self, old: Self)
    requires
      old.wf(),
      self == (LiveTasks { live_ids: self.live_ids, ..old }),
      self.live_ids@.wf() && self.live_ids@.id() == old.live_ids@.id() && self.live_ids@@ == old.live_ids@@,
    ensures
      self.wf(),
      self@ == old@ && self.keeps(old),
  {
    assert forall |i: int| 0 <= i < self.tasks@.len() implies self.owner_ok(i) by { assert(old.owner_ok(i)); }
    assert(self.ids_ok()) by {
      assert forall |i: int| 0 <= i < self.tasks@.len() implies #[trigger] self.id_at(i) == old.id_at(i) by { }
      assert forall |id: TID| #[trigger] self.live_ids@@.contains(id) implies
        exists |i: int| 0 <= i < self.tasks@.len() && #[trigger] self.id_at(i) == id by {
        let i = choose |i: int| 0 <= i < old.tasks@.len() && #[trigger] old.id_at(i) == id;
        assert(self.id_at(i) == id);
      }
    }
    assert forall |r: nat| self@.contains(r) implies
      #[trigger] self.id(r) == old.id(r) && self.sm_id(r) == old.sm_id(r) by {
      assert(self.index(r) == old.index(r));
    }
  }

  /// The step in which a new task becomes live. Its ticket is in `turn` from now on.
  fn admit(
    &mut self,
    task: TaskRef,
    Tracked(newcomer): Tracked<TaskSm::newcomer>,
    Tracked(turn): Tracked<&mut TaskSet>,
  ) -> (r: Turn)
    requires
      old(self).members@.id() == old(self).ids().members,
      old(self).members@@ == old(self).set@@,
      old(self).set@.id() == old(self).ids().live,
      old(self).here@@ == old(self).ids().thread,
      !old(self).set@@.contains(task@),
      task.spec_header().ctx.ids() == old(self).ids(),
      newcomer.instance_id() == task.sm_id(),
      !old(turn)@.contains(task@),
      old(turn).id() == old(self).ids().turn,
    ensures
      *final(self) == (LiveTasks { set: final(self).set, members: final(self).members, ..*old(self) }),
      final(self).members@.id() == old(self).members@.id(),
      final(self).members@@ == final(self).set@@,
      final(self).set@.id() == old(self).set@.id(),
      final(self).set@@ == old(self).set@@.insert(task@),
      r@ == task@,
      r.id() == task.id(),
      r.ctx_ids() == old(self).ids(),
      r.holder() == Some(Place::Listed(final(turn).id())),
      final(turn).id() == old(turn).id(),
      final(turn)@ == old(turn)@.insert(task@),
  {
    proof { use_type_invariant(&task); }
    let ghost addr = task@;
    let tracked member = self.members.borrow_mut().insert(addr);
    let tracked mut listed = None;
    let (ptr, Tracked(mut token)) = task.into_parts();
    {
      let tracked shared = token.shared.dup();
      assert(shared.wf(token.token.element()));
      let ghost k = token.bits_key();
      let tracked mut accepted = None;
      {
        let header = ptr_ref(ptr, Tracked(token.header_perm()));
        open_atomic_invariant!(shared.bits.borrow() => bits => {
          header.bits.store(Tracked(&mut bits.perm), QUEUED);
          proof {
            shared.sm.newcomer_is_new(&bits.state, &newcomer);
            shared.sm.no_holder_without_ticket(&bits.state, &bits.holder);
            let tracked (Tracked(ticket), Tracked(a)) =
              shared.sm.accept(&mut bits.state, newcomer, &mut bits.holder);
            accepted = Some(a);
            bits.live = Some(self.set.borrow_mut().insert(addr));
            listed = Some(bits.enter(k, &shared.sm, ticket, turn));
          }
        });
      }
      proof { token.accepted = Some(accepted.tracked_unwrap()); }
    }
    Turn::new(TaskRef::from_raw(ptr, Tracked(token)), Tracked(listed.tracked_unwrap()), Tracked(member))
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
      let tracked inv = shared.live_idx.borrow(here);
      open_local_invariant!(inv => live_idx => {
        header.live_idx.write(Tracked(&mut live_idx.cell), idx);
        proof { moved = Some(shared.sm.set_live_idx(h, i, idx, owner, &mut live_idx.idx)); }
      });
    }
    Tracked(OwnerToken { shared, owner: moved.tracked_unwrap(), future, turn })
  }

  /// For an executor that goes away: takes out all tasks, in order, and empties the
  /// local queue. Nothing can queue a task from now on.
  pub(crate) fn shut_down(
    &mut self,
    ctx: &WakeCtx,
    Tracked(local): Tracked<&mut QueueSm::seen>,
  ) -> (r: Vec<LiveTask>)
    requires
      old(self).wf(),
      old(self).ids() == ctx.ids(),
      old(local).instance_id() == ctx.ids().local.sm,
  {
    let tracked here = *self.here.borrow();
    let mut new = Vec::new();
    ctx.local().shut_down(
      Tracked(&here), Tracked(local), Tracked(self.set.borrow_mut()), Tracked(self.members.borrow_mut()), &mut new);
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
      Self::cancel(ptr, Tracked(&token), Tracked(self.set.borrow_mut()), Tracked(self.members.borrow_mut()));
      r.push(LiveTask { ptr, token: Tracked(token) });
      assert forall |j: int| i + 1 <= j < n implies self.owner_ok(j) by { assert(before.owner_ok(j)); }
    }
    self.tasks.clear();
    r.append(&mut new);
    r
  }

  /// Cancels the task if it is idle. If it was in the local queue, it is cancelled already. If it
  /// is in the global queue, or about to go there, it stays queued, so later wakes do nothing
  /// either.
  fn cancel(
    ptr: *mut TaskHeader,
    Tracked(token): Tracked<&OwnerToken>,
    Tracked(set): Tracked<&mut TaskSet>,
    Tracked(members): Tracked<&mut TaskSet>,
  )
    requires
      token.wf(ptr),
      token.header().ctx.ids().live == old(set).id(),
      token.header().ctx.ids().members == old(members).id(),
    ensures
      final(set).id() == old(set).id(),
      final(members).id() == old(members).id(),
  {
    let header = ptr_ref(ptr, Tracked(token.header_perm()));
    let tracked shared = &token.shared;
    open_atomic_invariant!(shared.bits.borrow() => bits => {
      let r = header.bits.compare_exchange(Tracked(&mut bits.perm), 0, DONE);
      proof {
        if r is Ok {
          shared.sm.no_holder_without_ticket(&bits.state, &bits.holder);
          shared.sm.cancel(&mut bits.state);
          set.delete_singleton(bits.live.tracked_take());
          members.delete_singleton(bits.member.tracked_take());
        }
      }
    });
  }

  /// Polls a contained task and uses up its ticket. A finished task leaves the set and its
  /// future is dropped; one that was woken during the poll is queued again. One that yielded
  /// comes back, for the caller to put into the global queue.
  /// If the poll or the future's destructor panicked, the caller must continue the panic. `set` is the one that lists
  /// the ticket.
  pub fn poll(&mut self, ticket: Turn, Tracked(set): Tracked<&mut TaskSet>)
    -> (r: (PollResult<()>, Option<PanicPayload>, Option<Turn>))
    requires
      old(self).wf(),
      old(self)@.contains(ticket@),
      ticket.holder() == Some(Place::Listed(old(set).id())),
    ensures
      final(self).wf(),
      final(self).ids() == old(self).ids(),
      final(set).id() == old(set).id(),
      final(set)@ == old(set)@.remove(ticket@),
      r.0 == PollResult::<()>::Ready(()) && final(self)@ == old(self)@.remove(ticket@)
        || r.0 == PollResult::<()>::Pending && final(self)@ == old(self)@,
      match r.2 {
        Some(t) => {
          &&& r.0 == PollResult::<()>::Pending
          &&& t.id() == old(self).id(ticket@) && t.holder() == Some(Place::Yielded) && t.ctx_ids() == old(self).ids()
          &&& final(self).yielded() == old(self).yielded().insert(old(self).id(ticket@))
        },
        None => final(self).yielded() == old(self).yielded(),
      },
      final(self).keeps(*old(self)),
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
    open_atomic_invariant!(shared.bits.borrow() => bits => {
      // A swap, not a store: the poll must see what those wrote before who woke the task.
      let _ = header.bits.swap(Tracked(&mut bits.perm), RUNNING);
      proof {
        shared.sm.ticket_means_woken(ticket.holder(), &bits.state, ticket.token.borrow(), &bits.holder);
        shared.sm.start_poll(&mut bits.state, &mut owner.turn);
      }
    });

    assert forall |j: int| 0 <= j < self.tasks@.len() && j != i implies self.owner_ok(j) by {
      assert(old(self).owner_ok(j));
    }
    let (result, panic, Tracked(polled)) =
      poll_future(&ticket.task, Tracked(&mut owner.future), Tracked(&owner.turn));
    match result {
      PollResult::Ready(()) => {
        let task = {
          assert(owner.header().id@ == old(self).id_at(i));
          proof { self.live_ids.borrow_mut().finish(ticket.id()); }
          ticket.finish(
            Tracked(set), Tracked(self.set.borrow_mut()), Tracked(self.members.borrow_mut()), Tracked(&owner.future))
        };
        assert forall |j: int| 0 <= j < self.tasks@.len() && j != i implies self.owner_ok(j) by {
          assert(old(self).owner_ok(j));
        }
        proof {
          assert forall |j: int| 0 <= j < self.tasks@.len() && j != i implies
            #[trigger] self.id_at(j) == old(self).id_at(j) by { }
          assert forall |id: TID| #[trigger] self.live_ids@@.contains(id) implies
            exists |j: int| 0 <= j < self.tasks@.len() && j != i && #[trigger] self.id_at(j) == id by {
            let j = choose |j: int| 0 <= j < self.tasks@.len() && #[trigger] old(self).id_at(j) == id;
            assert(j != i && self.id_at(j) == id);
          }
        }
        let ghost before = *self;
        let drop_panic = self.remove(task, Ghost(i), Tracked(owner));
        proof {
          assert forall |r: nat| self@.contains(r) implies
            #[trigger] self.id(r) == old(self).id(r) && self.sm_id(r) == old(self).sm_id(r) by {
            old(self).lemma_index_of(r);
            assert(before.index(r) == old(self).index(r));
            assert(before.id(r) == old(self).id(r));
          }
        }
        (result, PanicPayload::first(panic, drop_panic), None)
      },
      _ => {
        let yielded = ticket.end_poll(
          Tracked(&here), Tracked(set), Tracked(&owner.turn), Tracked(polled), Tracked(self.live_ids.borrow_mut()));
        proof {
          self.owners.borrow_mut().tracked_insert(i, owner);
          assert forall |j: int| 0 <= j < self.tasks@.len() implies self.owner_ok(j) by {
            assert(old(self).owner_ok(j));
          }
          assert forall |j: int| 0 <= j < self.tasks@.len() implies
            #[trigger] self.id_at(j) == old(self).id_at(j) by { }
          assert(self.ids_ok()) by {
            assert forall |id: TID| #[trigger] self.live_ids@@.contains(id) implies
              exists |j: int| 0 <= j < self.tasks@.len() && #[trigger] self.id_at(j) == id by {
              let j = choose |j: int| 0 <= j < self.tasks@.len() && #[trigger] old(self).id_at(j) == id;
              assert(self.id_at(j) == id);
            }
          }
          assert forall |r: nat| self@.contains(r) implies
            #[trigger] self.id(r) == old(self).id(r) && self.sm_id(r) == old(self).sm_id(r) by {
            old(self).lemma_index_of(r);
            let j = old(self).index(r);
            assert(self.index(r) == j);
            assert(self.id_at(j) == old(self).id_at(j));
          }
        }
        (result, panic, yielded)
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
      old(self).ids_ok_without(i),
      forall |i: int, j: int| 0 <= i < j < old(self).tasks@.len() ==>
        #[trigger] old(self).tasks@[i]@.addr != #[trigger] old(self).tasks@[j]@.addr,
    ensures
      final(self).wf(),
      final(self).ids() == old(self).ids(),
      final(self)@ == old(self)@.remove(task@),
      final(self).yielded() == old(self).yielded(),
      final(self).keeps(*old(self)),
  {
    proof { use_type_invariant(&task); }
    let tracked here = *self.here.borrow();
    let ptr = task.ptr;
    let idx;
    {
      let header = task.header();
      proof { same_address_same_task(task.token.borrow().header_perm(), owner.header_perm()); }
      let tracked inv = task.token.borrow().shared.live_idx.borrow(&here);
      open_local_invariant!(inv => live_idx => {
        idx = header.live_idx.read(Tracked(&live_idx.cell));
        proof {
          owner.shared.sm.owner_knows_live_idx(
            owner.owner.value().0, owner.owner.value().1, &owner.owner, &live_idx.idx);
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
      assert forall |j: int| 0 <= j < self.tasks@.len() implies
        #[trigger] self.id_at(j) == old(self).id_at(if j == i { last } else { j }) by { }
      assert(self.ids_ok()) by {
        assert forall |id: TID| #[trigger] self.live_ids@@.contains(id) implies
          exists |j: int| 0 <= j < self.tasks@.len() && #[trigger] self.id_at(j) == id by {
          let j = choose |j: int| 0 <= j <= last && j != i && #[trigger] old(self).id_at(j) == id;
          assert(self.id_at(if j == last { i } else { j }) == id);
        }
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
      assert forall |r: nat| self@.contains(r) implies
        #[trigger] self.id(r) == old(self).id(r) && self.sm_id(r) == old(self).sm_id(r) by {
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
  pub fn requeue(
    self,
    live: &LiveTasks,
    Tracked(set): Tracked<&mut TaskSet>,
    Tracked(seen): Tracked<&mut QueueSm::seen>,
    Tracked(ids): Tracked<&mut IdLog>,
  )
    requires
      live.wf(),
      self.ctx_ids() == live.ids(),
      self.holder() == Some(Place::Listed(old(set).id())),
      old(seen).instance_id() == live.ids().local.sm,
      old(ids).id() == live.ids().tasks,
    ensures
      final(set).id() == old(set).id(),
      final(set)@ == old(set)@.remove(self@),
      final(seen).instance_id() == old(seen).instance_id(),
      seen_ok(live, live.ids(), *old(seen), *old(ids), final(seen).value(), *final(ids)),
      final(seen).value().since(old(seen).value()).len() > 0,
      final(seen).value().history.last() == (Entry { addr: self@, id: self.id(), spawned: false }),
  {
    proof { use_type_invariant(&self); }
    proof { use_type_invariant(&self.task); }
    let Turn { task, token: Tracked(ticket), member: Tracked(member) } = self;
    let (ptr, Tracked(token)) = task.into_parts();
    WokenQueue::push_seen(
      ptr, Tracked(token), Tracked(ticket), Tracked(member), Tracked(set), live, Tracked(seen), Tracked(ids));
  }

  /// After the last poll.
  #[inline(always)]
  fn finish(
    self,
    Tracked(set): Tracked<&mut TaskSet>,
    Tracked(live): Tracked<&mut TaskSet>,
    Tracked(members): Tracked<&mut TaskSet>,
    Tracked(future): Tracked<&FuturePerm>,
  ) -> (r: TaskRef)
    requires
      future.ptr() == self.task.ptr() && future.finished(),
      self.holder() == Some(Place::Listed(old(set).id())),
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
      let ghost k = task.token@.bits_key();
      open_atomic_invariant!(shared.bits.borrow() => bits => {
        header.bits.store(Tracked(&mut bits.perm), DONE);
        proof {
          shared.sm.ticket_means_woken(token.value(), &bits.state, &token, &bits.holder);
          live.delete_singleton(bits.live.tracked_take());
          members.delete_singleton(member);
          let tracked token = bits.leave(k, &shared.sm, token, set);
          shared.sm.use_up_ticket(TaskState::Done, &mut bits.state, token, &mut bits.holder);
        }
      });
    }
    task
  }

  /// After a poll that returned `Pending`: waits for a wake, or queues the task again. If it
  /// yielded, it comes back, for the caller to put into the global queue.
  /// `polled` shows that there was one in this turn.
  #[inline(always)]
  fn end_poll(
    self,
    Tracked(here): Tracked<&IsThread>,
    Tracked(set): Tracked<&mut TaskSet>,
    Tracked(turn): Tracked<&TaskSm::turn>,
    Tracked(polled): Tracked<Polled>,
    Tracked(ids): Tracked<&mut LiveIds>,
  ) -> (r: Option<Turn>)
    requires
      old(ids).wf() && old(ids).id() == self.ctx_ids().tasks,
      turn.instance_id() == self.task.sm_id(),
      polled.sm_id() == self.task.sm_id() && polled.turn() == turn.value(),
      here@ == self.task.spec_header().ctx.thread(),
      self.holder() == Some(Place::Listed(old(set).id())),
    ensures
      final(set).id() == old(set).id(),
      final(set)@ == old(set)@.remove(self@),
      final(ids).wf() && final(ids).id() == old(ids).id() && final(ids)@ == old(ids)@,
      match r {
        Some(t) => {
          &&& t.id() == self.id() && t.holder() == Some(Place::Yielded) && t.ctx_ids() == self.ctx_ids()
          &&& final(ids).yielded() == old(ids).yielded().insert(self.id())
        },
        None => final(ids).yielded() == old(ids).yielded(),
      },
  {
    proof { use_type_invariant(&self); }
    proof { use_type_invariant(&self.task); }
    let Turn { task, token: Tracked(ticket0), member: Tracked(member) } = self;
    let (ptr, Tracked(token)) = task.into_parts();
    let tracked shared = token.shared.dup();
    assert(shared.wf(token.token.element()));
    let Tracked(queue) = WokenQueue::inv_of(ptr, Tracked(&token));
    let tracked inv = queue.borrow(here);
    let tracked mut token = Some(token);
    let tracked mut yielded = None;
    let v;
    open_local_invariant!(inv => woken => {
      let ghost before = woken;
      let ghost k = inv.constant();
      let tracked mut entry = None;
      let header = ptr_ref(ptr, Tracked(token.tracked_borrow().header_perm()));
      open_atomic_invariant!(shared.bits.borrow() => bits => {
        v = header.bits.fetch_and(Tracked(&mut bits.perm), AFTER_POLL);
        proof {
          lemma_after_poll();
          let bk = token->0.bits_key();
          shared.sm.ticket_means_woken(self.holder(), &bits.state, &ticket0, &bits.holder);
          let tracked ticket = bits.leave(bk, &shared.sm, ticket0, set);
          if v == 2 {
            shared.sm.use_up_ticket(TaskState::Idle, &mut bits.state, ticket, &mut bits.holder);
            bits.member = Some(member);
          } else {
            shared.sm.keep_ticket(TaskState::Queued, &mut bits.state);
            if v == 7 {
              yielded = Some((bits.begin_yield(bk, &shared.sm, ticket, ids), member));
            } else {
              let tracked task = token.tracked_take();
              let tracked ticket = woken.list(k, &mut bits, &task, ptr, ticket);
              entry = Some(WokenEntry { task, ticket, member });
            }
          }
        }
      });
      if v != RUNNING && v != RUNNING_YIELDED {
        WokenQueue::push(ptr, Tracked(entry.tracked_unwrap()), Tracked(&mut woken), Ghost(k), Ghost(before));
      }
    });
    if v == RUNNING {
      drop_ref(ptr, Tracked(token.tracked_unwrap()));
      None
    } else if v == RUNNING_YIELDED {
      let tracked (ticket, member) = yielded.tracked_unwrap();
      Some(Turn::new(TaskRef::from_raw(ptr, Tracked(token.tracked_unwrap())), Tracked(ticket), Tracked(member)))
    } else {
      None
    }
  }
}

}
