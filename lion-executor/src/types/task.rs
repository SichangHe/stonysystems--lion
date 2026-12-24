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
use vstd::prelude::*;
use vstd::raw_ptr::ptr_ref;
use vstd::resource::set::GhostSingleton;
use vstd::thread::{IsThread, ThreadId};
use vstd::tokens::{InstanceId, UniqueValueToken, ValueToken, ElementToken};
use vstd::{open_atomic_invariant, open_local_invariant};
use super::task_raw::*;
use super::task_state::*;
use super::queue_state::{Entry, QueueSm};
use super::queues::WokenQueue;
use super::waker::CtxIds;
use super::ids::{IdSm, IdSource, LiveIds};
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
  pub open spec fn flags_key(self) -> FlagsKey {
    TaskShared::flags_key(self.token.element(), self.token.instance_id())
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

  pub closed spec fn ticket_issuer(self) -> InstanceId {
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

  /// It is no longer new. Wakers wake only such tasks: see `abort` in `join_handle.rs`.
  pub closed spec fn accepted(self) -> bool {
    self.token@.accepted is Some
  }

  pub(super) proof fn lemma_token(tracked &self)
    ensures
      self.ref_token().wf(self.ptr()) && self@ == self.ptr()@.addr,
      self.ticket_issuer() == self.ref_token().token.instance_id(),
      self.id() == self.ref_token().header().id@,
      self.ctx_ids() == self.ref_token().header().ctx.ids(),
      self.accepted() == self.ref_token().accepted is Some,
  {
    use_type_invariant(self);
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
      r.ticket_issuer() == token@.token.instance_id(),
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

  /// Whether the task was woken already. On the task's own thread that is enough if the task is queued or done:
  /// nobody else starts its next poll. Gives `one` back if the task is idle or running, or stands for the
  /// future of `block_on`.
  #[inline(always)]
  fn peek(&self, Tracked(one): Tracked<OneWake>) -> (r: (bool, Tracked<Result<WakeNoted, OneWake>>))
    requires
      self.accepted(),
    ensures
      if r.0 {
        r.1@ matches Ok(noted) && noted.ticket_issuer() == self.ticket_issuer()
      } else {
        r.1@ is Err
      },
  {
    proof { use_type_invariant(self); }
    let header = self.header();
    let tracked token = self.token.borrow();
    let tracked shared = &token.shared;
    let tracked mut r = None;
    let v;
    open_atomic_invariant!(shared.flags.borrow() => flags => {
      v = header.flags.load(Tracked(&flags.perm));
      proof {
        r = Some(if v != 0 && v != RUNNING && v & BLOCK_ON == 0 { Ok(flags.noted(token.flags_key(), one)) } else { Err(one) });
      }
    });
    (v != 0 && v != RUNNING && v & BLOCK_ON == 0, Tracked(r.tracked_unwrap()))
  }

  /// Sets `QUEUED`. If the task was idle, the wake is won, and this thread must put the task into the
  /// queue. What this thread wrote before is visible to the task's next poll, also if another
  /// thread won: this changes the flags in any case, and the worker swaps them just before the poll.
  #[inline(always)]
  fn set_queued(&self, Tracked(one): Tracked<OneWake>) -> (r: (bool, Tracked<Result<Won, WakeNoted>>))
    requires
      self.accepted(),
    ensures
      if r.0 {
        r.1@ matches Ok(won) && won.of(*self)
      } else {
        r.1@ matches Err(noted) && noted.ticket_issuer() == self.ticket_issuer()
      },
  {
    proof { use_type_invariant(self); }
    let header = self.header();
    let tracked token = self.token.borrow();
    let tracked shared = &token.shared;
    let tracked mut r = None;
    let Tracked(log) = header.ctx.queue().log();
    let v;
    // One step wins the wake and logs that the task is on its way.
    open_atomic_invariant!(shared.flags.borrow() => flags => {
      open_atomic_invariant!(log.inv() => events => {
        let ghost before = flags;
        v = header.flags.fetch_or(Tracked(&mut flags.perm), QUEUED);
        proof {
          let k = token.flags_key();
          match flags.wake(k, &shared.sm, token.accepted.tracked_borrow(), before, one) {
            Ok((ticket, member)) => {
              let tracked slot = log.wake(k.id, &mut events);
              r = Some(Ok(Won { ticket: flags.send(k, &shared.sm, ticket, &slot), member, slot }));
            },
            Err(noted) => { r = Some(Err(noted)); },
          }
        }
      });
    });
    if v & BLOCK_ON != 0 {
      header.ctx.wake_block_on();
    }
    (v == 0, Tracked(r.tracked_unwrap()))
  }

  /// This and the next are what a waker does: see `TaskRef::accepted`.
  // TODO: slow: a wake on the worker's thread could hand this reference to the queue, instead of
  // counting a new one there and dropping this one, two atomic changes. A `std` mutex cannot lie in
  // memory that this reference alone keeps, as unlocking may still touch it.
  pub fn wake(self, one: Tracked<OneWake>) -> (r: Tracked<WakeNoted>)
    requires self.accepted(),
    ensures r@.ticket_issuer() == self.ticket_issuer(),
  {
    self.wake_by_ref(one)
  }

  /// Counts a new reference only if the task was idle. During its own poll this is how a task yields:
  /// it goes to the back of the queue afterwards.
  pub fn wake_by_ref(&self, Tracked(one): Tracked<OneWake>) -> (r: Tracked<WakeNoted>)
    requires self.accepted(),
    ensures r@.ticket_issuer() == self.ticket_issuer(),
  {
    let ctx = &self.header().ctx;
    let (is_here, Tracked(here)) = ctx.is_here();
    let tracked mut one = one;
    if is_here {
      let (woken, Tracked(r)) = self.peek(Tracked(one));
      if woken {
        return Tracked(r.tracked_unwrap());
      }
      proof { one = r.tracked_unwrap_err(); }
    }
    let (won, Tracked(r)) = self.set_queued(Tracked(one));
    if !won {
      return Tracked(r.tracked_unwrap_err());
    }
    let tracked Won { ticket, member, slot } = r.tracked_unwrap();
    let task = self.clone();
    match ctx.queue().push_woken(task, Tracked(ticket), Tracked(member), Tracked(slot)) {
      Err(gone) => Tracked(WakeNoted::gone(gone.borrow(), self)),
      Ok(joined) => {
        if is_here {
          Tracked(WakeNoted::joined_here(joined.borrow(), &here, self))
        } else {
          let Tracked(told) = ctx.tell(joined);
          Tracked(WakeNoted::told(&told, self))
        }
      },
    }
  }
}

/// What a thread has that won a wake.
pub tracked struct Won {
  pub tracked ticket: TaskSm::ticket,
  pub tracked member: GhostSingleton<nat>,
  /// Joining the queue uses this up.
  pub tracked slot: QueueSm::on_the_way,
}

impl Won {
  pub open spec fn of(self, task: TaskRef) -> bool {
    let k = task.ctx_ids();
    &&& self.ticket.instance_id() == task.ticket_issuer() && self.ticket.value() == Some(Place::Sent)
    &&& self.member.id() == k.members && self.member@ == task@
    &&& self.slot.instance_id() == k.queue.sm && self.slot.value() == task.id()
  }
}

impl Clone for TaskRef {
  fn clone(&self) -> (r: Self)
    ensures
      r@ == self@,
      r.ticket_issuer() == self.ticket_issuer(),
      r.id() == self.id() && r.ctx_ids() == self.ctx_ids(),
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
    &&& self.token@.instance_id() == self.task.ticket_issuer()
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
      token@.instance_id() == task.ticket_issuer(),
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

/// The live task list's reference: counted like any other, and the only one that reaches the future.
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

  pub open spec fn ticket_issuer(self) -> InstanceId {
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

/// Gives the live task list's reference back, dropping the future at once even if other references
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

/// A task on its way into a live task list.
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

  pub closed spec fn ticket_issuer(self) -> InstanceId {
    self.token@.ticket_issuer()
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
    &&& self.live@ == self.task@ && self.live.ticket_issuer() == self.task.ticket_issuer()
    &&& self.newcomer@.instance_id() == self.task.ticket_issuer()
    &&& self.waiting@.element() == self.id() && self.waiting@.instance_id() == self.ctx_ids().tasks
  }

  /// From its place in the queue.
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
      owner.ticket_issuer() == task.token.instance_id(),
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
    &&& self.live@ == self.task@ && self.live.ticket_issuer() == self.task.ticket_issuer()
    &&& self.newcomer@.instance_id() == self.task.ticket_issuer()
    &&& self.fresh@.element() == self.id() && self.fresh@.instance_id() == self.ctx_ids().tasks
  }

  /// All that its entry in the queue stands for.
  pub(super) fn into_parts(self) -> (r: (
    *mut TaskHeader, Tracked<RefToken>, Tracked<OwnerToken>, Tracked<TaskSm::newcomer>, Tracked<IdSm::fresh>,
  ))
    ensures
      ({
        let (ptr, task, owner, newcomer, fresh) = (r.0, r.1@, r.2@, r.3@, r.4@);
        &&& task.wf(ptr) && task.accepted is None
        &&& task.header().ctx.ids() == self.ctx_ids()
        &&& owner.wf(ptr) && owner.future.pollable()
        &&& owner.ticket_issuer() == task.token.instance_id()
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
    let (id, Tracked(fresh)) = IdSource::fresh(ctx.queue().ids());
    let tracked (Tracked(sm), Tracked(mut n_refs), _, _, Tracked(live_idx), Tracked(state), _, Tracked(newcomer), _, Tracked(holder), Tracked(turn)) =
      TaskSm::Instance::initialize(None, None);
    let (c_n_refs, Tracked(n_refs_perm)) = PAtomicUsize::new(2);
    let (c_flags, Tracked(flags_perm)) = PAtomicU8::new(NEW);
    let (c_live_idx, Tracked(live_idx_perm)) = PCell::new(0usize);
    let (ptr, Tracked(header), Tracked(future)) =
      allocate(future, ctx, c_n_refs, c_flags, c_live_idx, Ghost(sm.id()), id);
    let ghost h = header;
    let tracked (Tracked(r), Tracked(owner)) = sm.allocate(h, &mut n_refs, header, &live_idx);
    let tracked shared = TaskShared::new(
      h,
      sm,
      Count { perm: n_refs_perm, n_refs },
      Flags { perm: flags_perm, state, holder, listed: None, live: None, member: None },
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
  pub fn task(&self) -> &TaskRef {
    &self.task
  }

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
      open_atomic_invariant!(shared.flags.borrow() => flags => {
        header.flags.store(Tracked(&mut flags.perm), BLOCK_ON);
        proof {
          shared.sm.newcomer_is_new(&flags.state, &newcomer);
          shared.sm.no_holder_without_ticket(&flags.state, &flags.holder);
          accepted = Some(shared.sm.turn_away(TaskState::BlockOn, &mut flags.state, newcomer));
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
      #[trigger] self.id(r) == old.id(r) && self.ticket_issuer(r) == old.ticket_issuer(r)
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
  pub closed spec fn ticket_issuer(self, r: nat) -> InstanceId {
    self.owners@[self.index(r)].ticket_issuer()
  }

  /// How often the task's poll was begun.
  pub closed spec fn n_turns(self, r: nat) -> nat {
    self.owners@[self.index(r)].turn.value()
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
      token.token.instance_id() == self.owners@[i].ticket_issuer(),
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
      token.token.instance_id() == self.ticket_issuer(ptr@.addr as nat),
      token.header().id@ == self.id(ptr@.addr as nat),
      token.header().ctx.ids() == self.ids(),
  {
    self.lemma_index_of(ptr@.addr as nat);
    self.lemma_same_task(token, ptr, self.index(ptr@.addr as nat));
    assert(self.owner_ok(self.index(ptr@.addr as nat)));
  }

  pub(super) proof fn lemma_same_ticket_issuer(tracked &self, tracked task: &TaskRef)
    requires
      self.wf(),
      self@.contains(task@),
    ensures
      task.ticket_issuer() == self.ticket_issuer(task@),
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
        #[trigger] self.id(r) == old(self).id(r) && self.ticket_issuer(r) == old(self).ticket_issuer(r) by {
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
      newcomer.instance_id() == task.ticket_issuer(),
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
      let ghost k = token.flags_key();
      let tracked mut accepted = None;
      {
        let header = ptr_ref(ptr, Tracked(token.header_perm()));
        open_atomic_invariant!(shared.flags.borrow() => flags => {
          header.flags.store(Tracked(&mut flags.perm), QUEUED);
          proof {
            shared.sm.newcomer_is_new(&flags.state, &newcomer);
            shared.sm.no_holder_without_ticket(&flags.state, &flags.holder);
            let tracked (Tracked(ticket), Tracked(a)) =
              shared.sm.accept(&mut flags.state, newcomer, &mut flags.holder);
            accepted = Some(a);
            flags.live = Some(self.set.borrow_mut().insert(addr));
            listed = Some(flags.enter(k, &shared.sm, ticket, turn));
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
      r@.ticket_issuer() == token.ticket_issuer(),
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
  /// queue. Nothing can queue a task from now on.
  pub(crate) fn shut_down(
    &mut self,
    ctx: &WakeCtx,
    Tracked(seen): Tracked<&mut QueueSm::seen>,
  ) -> (r: Vec<LiveTask>)
    requires
      old(self).wf(),
      old(self).ids() == ctx.ids(),
      old(seen).instance_id() == ctx.ids().queue.sm,
  {
    let tracked here = *self.here.borrow();
    let mut new = Vec::new();
    ctx.queue().shut_down(
      Tracked(seen), Tracked(self.set.borrow_mut()), Tracked(self.members.borrow_mut()), &mut new);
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

  /// Cancels the task if it is idle. If it was in the queue, it is cancelled already. If a thread won
  /// its wake and has not put it into the queue yet, it stays queued, so later wakes do nothing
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
    open_atomic_invariant!(shared.flags.borrow() => flags => {
      let r = header.flags.compare_exchange(Tracked(&mut flags.perm), 0, DONE);
      proof {
        if r is Ok {
          shared.sm.no_holder_without_ticket(&flags.state, &flags.holder);
          shared.sm.cancel(&mut flags.state);
          set.delete_singleton(flags.live.tracked_take());
          members.delete_singleton(flags.member.tracked_take());
        }
      }
    });
  }

  /// Polls a contained task and uses up its ticket. A finished task leaves the set and its
  /// future is dropped; one that was woken during the poll goes to the back of the queue.
  /// If the poll or the future's destructor panicked, the caller must continue the panic. `set` is the one that lists
  /// the ticket.
  pub fn poll(
    &mut self,
    ctx: &WakeCtx,
    ticket: Turn,
    Tracked(set): Tracked<&mut TaskSet>,
    Tracked(seen): Tracked<&mut QueueSm::seen>,
  ) -> (r: (PollResult<()>, Option<PanicPayload>, Tracked<Polled>))
    requires
      ctx.ids() == old(self).ids(),
      old(seen).instance_id() == ctx.ids().queue.sm,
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
      *final(seen) == *old(seen),
      // The receipt of a real poll, of this task and in this turn.
      r.2@.ticket_issuer() == old(self).ticket_issuer(ticket@),
      r.2@.turn() == old(self).n_turns(ticket@) + 1,
      r.0 is Pending ==> final(self).n_turns(ticket@) == r.2@.turn(),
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
    open_atomic_invariant!(shared.flags.borrow() => flags => {
      // A swap, not a store: the poll must see what those wrote before who woke the task.
      let _ = header.flags.swap(Tracked(&mut flags.perm), RUNNING);
      proof {
        shared.sm.ticket_means_woken(ticket.holder(), &flags.state, ticket.token.borrow(), &flags.holder);
        shared.sm.start_poll(&mut flags.state, &mut owner.turn);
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
            #[trigger] self.id(r) == old(self).id(r) && self.ticket_issuer(r) == old(self).ticket_issuer(r) by {
            old(self).lemma_index_of(r);
            assert(before.index(r) == old(self).index(r));
            assert(before.id(r) == old(self).id(r));
          }
        }
        (result, PanicPayload::first(panic, drop_panic), Tracked(polled))
      },
      _ => {
        ticket.end_poll(ctx.queue(), Tracked(set), Tracked(seen), Tracked(&owner.turn), Tracked(&polled));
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
            #[trigger] self.id(r) == old(self).id(r) && self.ticket_issuer(r) == old(self).ticket_issuer(r) by {
            old(self).lemma_index_of(r);
            let j = old(self).index(r);
            assert(self.index(r) == j);
            assert(self.id_at(j) == old(self).id_at(j));
          }
        }
        (result, panic, Tracked(polled))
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
      task.ticket_issuer() == owner.ticket_issuer(),
      forall |j: int| #[trigger] old(self).owners@.contains_key(j) <==> 0 <= j < old(self).tasks@.len() && j != i,
      forall |j: int| 0 <= j < old(self).tasks@.len() && j != i ==> old(self).owner_ok(j),
      old(self).ids_ok_without(i),
      forall |i: int, j: int| 0 <= i < j < old(self).tasks@.len() ==>
        #[trigger] old(self).tasks@[i]@.addr != #[trigger] old(self).tasks@[j]@.addr,
    ensures
      final(self).wf(),
      final(self).ids() == old(self).ids(),
      final(self)@ == old(self)@.remove(task@),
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
        #[trigger] self.id(r) == old(self).id(r) && self.ticket_issuer(r) == old(self).ticket_issuer(r) by {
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
      let ghost k = task.token@.flags_key();
      open_atomic_invariant!(shared.flags.borrow() => flags => {
        header.flags.store(Tracked(&mut flags.perm), DONE);
        proof {
          shared.sm.ticket_means_woken(token.value(), &flags.state, &token, &flags.holder);
          live.delete_singleton(flags.live.tracked_take());
          members.delete_singleton(member);
          let tracked token = flags.leave(k, &shared.sm, token, set);
          shared.sm.use_up_ticket(TaskState::Done, &mut flags.state, token, &mut flags.holder);
        }
      });
    }
    task
  }

  /// After a poll that returned `Pending`: waits for a wake, or queues the task again if it was woken
  /// during the poll. `polled` shows that there was one in this turn.
  #[inline(always)]
  fn end_poll(
    self,
    queue: &WokenQueue,
    Tracked(set): Tracked<&mut TaskSet>,
    Tracked(seen): Tracked<&mut QueueSm::seen>,
    Tracked(turn): Tracked<&TaskSm::turn>,
    Tracked(polled): Tracked<&Polled>,
  )
    requires
      queue.key() == self.ctx_ids(),
      old(seen).instance_id() == queue.key().queue.sm,
      turn.instance_id() == self.task.ticket_issuer(),
      polled.ticket_issuer() == self.task.ticket_issuer() && polled.turn() == turn.value(),
      self.holder() == Some(Place::Listed(old(set).id())),
    ensures
      final(set).id() == old(set).id(),
      final(set)@ == old(set)@.remove(self@),
      *final(seen) == *old(seen),
  {
    proof { use_type_invariant(&self); }
    proof { use_type_invariant(&self.task); }
    let Turn { task, token: Tracked(ticket), member: Tracked(member) } = self;
    let (ptr, Tracked(token)) = task.into_parts();
    let tracked shared = token.shared.dup();
    assert(shared.wf(token.token.element()));
    let Tracked(log) = queue.log();
    // Set if the task was woken.
    let tracked mut again = None;
    let v;
    {
      let header = ptr_ref(ptr, Tracked(token.header_perm()));
      open_atomic_invariant!(shared.flags.borrow() => flags => {
        open_atomic_invariant!(log.inv() => events => {
          v = header.flags.fetch_and(Tracked(&mut flags.perm), AFTER_POLL);
          proof {
            lemma_after_poll();
            let k = token.flags_key();
            shared.sm.ticket_means_woken(self.holder(), &flags.state, &ticket, &flags.holder);
            if v == 2 {
              let tracked ticket = flags.leave(k, &shared.sm, ticket, set);
              shared.sm.use_up_ticket(TaskState::Idle, &mut flags.state, ticket, &mut flags.holder);
              flags.member = Some(member);
            } else {
              shared.sm.keep_ticket(TaskState::Queued, &mut flags.state);
              again = Some((ticket, member, log.wake(k.id, &mut events)));
            }
          }
        });
      });
    }
    if v == RUNNING {
      drop_ref(ptr, Tracked(token));
    } else {
      let tracked (ticket, member, slot) = again.tracked_unwrap();
      queue.requeue(
        ptr, Tracked(token), Tracked(ticket), Tracked(member), Tracked(slot), Tracked(set), Tracked(seen));
    }
  }
}

}
