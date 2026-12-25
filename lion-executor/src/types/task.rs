//! One system allocation per task: a header with the reference count and the flags the
//! executor needs, then the future.
//!
//! `TaskRef` is a thin counted pointer to it, for wakers. The live task list has a reference of its own, which goes
//! with the right to the future. `Turn` is that reference while the worker polls the task.
//! `task_state` says how these fit together, `task_raw` holds the trusted leaves.

use std::future::Future;
use std::sync::Arc;
use vstd::atomic::{PAtomicU64, PAtomicUsize};
use vstd::cell::pcell::{self, PCell};
use vstd::invariant::InvariantPredicate;
use vstd::open_atomic_invariant;
use vstd::prelude::*;
use vstd::raw_ptr::ptr_ref;
use vstd::tokens::{ElementToken, InstanceId, ValueToken};
use super::task_raw::*;
use super::task_state::*;
use super::table::{RuntimeIds, Table};
use super::ids::{IdSm, IdSource};
use super::queues::{trial, Woken};
use super::{PollResult, TID, WorkerId};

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

  pub closed spec fn ctx_ids(self) -> RuntimeIds {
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

  /// It stands in for `block_on`'s future.
  pub closed spec fn is_block_on(self) -> bool {
    self.token@.accepted matches Some(a) && a.value()
  }

  pub(super) proof fn token(tracked &self) -> (tracked r: &RefToken)
    ensures
      *r == self.ref_token(),
      self.ref_token().wf(self.ptr()) && self@ == self.ptr()@.addr,
      self.ticket_issuer() == self.ref_token().token.instance_id(),
      self.id() == self.ref_token().header().id@,
      self.ctx_ids() == self.ref_token().header().ctx.ids(),
      self.accepted() == self.ref_token().accepted is Some,
      self.is_block_on() == (self.ref_token().accepted matches Some(a) && a.value()),
  {
    use_type_invariant(self);
    self.token.borrow()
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
  pub(super) fn header(&self) -> (r: &TaskHeader)
    ensures *r == self.ref_token().header(),
  {
    proof { use_type_invariant(self); }
    ptr_ref(self.ptr, Tracked(self.token.borrow().header_perm()))
  }

  /// This and the next are what a waker does: see `TaskRef::accepted`.
  pub fn wake(self, one: Tracked<OneWake>) -> (r: Tracked<WakeNoted>)
    requires self.accepted(),
    ensures r@.ticket_issuer() == self.ticket_issuer(),
  {
    self.wake_by_ref(one)
  }

  /// During its own poll this is how a task yields: it goes to the back of the queue afterwards.
  ///
  /// Only a task that is done lets a wake return without the lock. Whoever finds the task woken already has held the
  /// lock all the same: that orders what this thread wrote before the task's next poll.
  // TODO: slow: several threads that wake a task which is woken already wait for the lock: 90 ns per wake with 3
  // threads, not 6. A yield takes it, too. Better: a byte `woken` beside the flags, or a note for the thread that polls the task.
  pub fn wake_by_ref(&self, Tracked(one): Tracked<OneWake>) -> (r: Tracked<WakeNoted>)
    requires self.accepted(),
    ensures r@.ticket_issuer() == self.ticket_issuer(),
  {
    proof { use_type_invariant(self); }
    let header = self.header();
    let tracked token = self.token.borrow();
    let tracked mut noted = None;
    let tracked mut unused = None;
    let tracked mut seen = None;
    let mut word;
    open_atomic_invariant!(token.shared.word.borrow() => held => {
      word = header.word.load(Tracked(&held.perm));
      proof {
        let tracked accepted = token.accepted.tracked_borrow();
        token.shared.sm.accepted_is_not_new(accepted.value(), &held.word, accepted);
        if held.word.value() is At {
          unused = Some(one);
          seen = Some(token.shared.sm.see_owner(&held.word));
        } else {
          noted = Some(WakeNoted::not_live(&held.word, one));
        }
      }
    });
    if !has_place(word) {
      if word != DONE {
        header.ctx.worker(owner_in(word)).wake_block_on();
      }
      return Tracked(noted.tracked_unwrap());
    }
    loop
      invariant
        self.wf() && self.accepted() && !self.is_block_on(),
        *header == self.ref_token().header(),
        word & 0x6_0000 == 0,
        place_in(word).n_steals <= MAX_STEALS,
        self.ctx_ids().of(place_in(word).owner) is Some,
        seen matches Some(s) && self.has_seen(word, s),
        unused is Some,
      decreases MAX_STEALS - place_in(word).n_steals,
    {
      let ctx = header.ctx.worker(owner_in(word));
      let here = trial::takes_over(&header.ctx, owner_in(word));
      let (ctx, woken) = match here {
        Some(here) => (header.ctx.worker(here), trial::take_over(&header.ctx, owner_in(word), here, self)),
        None => (ctx, ctx.queue().wake(self, word, Tracked(seen.tracked_unwrap()), Tracked(unused.tracked_unwrap()))),
      };
      match woken {
        Woken::Already(noted) => return noted,
        Woken::Joined(joined, n_waiting) => {
          let Tracked(told) = ctx.tell(joined, n_waiting);
          return Tracked(WakeNoted::told(&told, self));
        },
        // It was stolen meanwhile, so it was stolen more often. Again, with its new owner.
        Woken::Elsewhere(now, now_seen, one) => {
          word = now;
          proof {
            seen = Some(now_seen.get());
            unused = Some(one.get());
          }
        },
      }
    }
  }

  /// The word was read, and names the owner.
  pub open spec fn has_seen(self, word: u64, seen: TaskSm::owners) -> bool {
    &&& seen.instance_id() == self.ticket_issuer()
    &&& seen.key() == place_in(word).n_steals && seen.value() == place_in(word).owner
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
      r.is_block_on() == self.is_block_on(),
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

/// The live task list's reference: counted like any other, and the only one that reaches the future. Giving it up
/// uses up `owner`. So the task's memory stays as long as somebody has this, whatever becomes of its wakers.
pub tracked struct OwnerToken {
  pub tracked shared: TaskShared,
  pub tracked owner: TaskSm::owner,
  pub tracked future: FuturePerm,
  pub tracked turn: TaskSm::turn,
  /// Here while no live task list has the task.
  pub tracked unlisted: Option<TaskSm::unlisted>,
}

impl OwnerToken {
  pub open spec fn is_unlisted(self) -> bool {
    self.unlisted matches Some(t) && t.instance_id() == self.owner.instance_id()
  }

  pub open spec fn header(self) -> TaskHeader {
    self.owner.value().value()
  }

  pub open spec fn ticket_issuer(self) -> InstanceId {
    self.owner.instance_id()
  }

  pub open spec fn wf(self, ptr: *mut TaskHeader) -> bool {
    &&& self.owner.value().ptr() == ptr
    &&& self.owner.instance_id() == self.shared.sm.id()
    &&& self.turn.instance_id() == self.shared.sm.id()
    &&& self.shared.wf(self.owner.value())
    &&& self.future.fits(self.owner.value())
  }

  pub proof fn header_perm(tracked &self) -> (tracked r: &HeaderPerm)
    requires self.owner.instance_id() == self.shared.sm.id(),
    ensures *r == self.owner.value(),
  {
    self.shared.sm.owner_guards_header(self.owner.value(), &self.owner)
  }
}

/// Gives the live task list's reference back. The future stays until the last reference goes.
pub(super) fn retire(ptr: *mut TaskHeader, Tracked(token): Tracked<OwnerToken>)
  requires
    token.wf(ptr) && token.is_unlisted(),
{
  let tracked OwnerToken { shared, owner, future, turn: _, unlisted } = token;
  let tracked token = shared.sm.retire(owner.value(), future, future, owner, unlisted.tracked_borrow());
  drop_ref(ptr, Tracked(RefToken { shared, token, accepted: None }));
}

/// `retire`, but drops the future at once even if other references
/// remain: a future that stores its own waker would otherwise keep itself alive.
/// If the future's destructor panicked, the caller must continue the panic.
pub(super) fn drop_owner(ptr: *mut TaskHeader, Tracked(token): Tracked<OwnerToken>) -> Option<PanicPayload>
  requires
    token.wf(ptr) && token.is_unlisted(),
{
  let tracked OwnerToken { shared, owner, mut future, turn, unlisted } = token;
  let panic = drop_future(ptr, Tracked(shared.sm.owner_guards_header(owner.value(), &owner)), Tracked(&mut future));
  retire(ptr, Tracked(OwnerToken { shared, owner, future, turn, unlisted }));
  panic
}

/// A task that no live task list has: it is new, or its executor went away.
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
    self.token@.wf(self.ptr) && self.token@.is_unlisted() && self.token@.future.pollable()
  }

  pub(super) fn new(ptr: *mut TaskHeader, token: Tracked<OwnerToken>) -> (r: Self)
    requires token@.wf(ptr) && token@.is_unlisted() && token@.future.pollable(),
    ensures r.ticket_issuer() == token@.ticket_issuer(),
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

/// What makes a new task live.
pub tracked struct Newcomer {
  pub tracked newcomer: TaskSm::newcomer,
  /// No other task has its ID.
  pub tracked owned: IdSm::owned,
  /// No log names the task yet.
  pub tracked fresh: IdSm::fresh,
  pub tracked flags: pcell::PointsTo<Flags>,
  pub tracked live_idx: pcell::PointsTo<usize>,
}

impl Newcomer {
  pub open spec fn fits(self, h: HeaderPerm) -> bool {
    &&& self.newcomer.instance_id() == h.value().ticket_issuer@
    &&& self.owned.element() == h.value().id@ && self.owned.instance_id() == h.value().ctx.ids().tasks
    &&& self.fresh.element() == h.value().id@ && self.fresh.instance_id() == h.value().ctx.ids().tasks
    &&& self.flags.id() == h.value().flags.id() && *self.flags.value() is Queued
    &&& self.live_idx.id() == h.value().live_idx.id()
  }
}

/// A new task, for the queue. Its one reference is that of the live task list, which it joins there.
pub struct NewTask {
  live: LiveTask,
  parts: Tracked<Newcomer>,
}

impl NewTask {
  pub closed spec fn id(self) -> TID {
    self.live.spec_header().id@
  }

  pub closed spec fn ticket_issuer(self) -> InstanceId {
    self.live.ticket_issuer()
  }

  pub closed spec fn ctx_ids(self) -> RuntimeIds {
    self.live.spec_header().ctx.ids()
  }

  #[verifier::type_invariant]
  spec fn wf(self) -> bool {
    self.parts@.fits(self.live.token@.owner.value())
  }

  /// The worker that is to get it.
  pub closed spec fn owner(self) -> WorkerId {
    self.parts@.newcomer.value()
  }

  pub(super) fn into_parts(self) -> (r: (*mut TaskHeader, Tracked<OwnerToken>, Tracked<Newcomer>))
    ensures
      r.1@.wf(r.0) && r.1@.is_unlisted() && r.1@.future.pollable(),
      r.2@.fits(r.1@.owner.value()) && r.2@.newcomer.value() == self.owner(),
      r.1@.ticket_issuer() == self.ticket_issuer(),
      r.1@.header().id@ == self.id(),
      r.1@.header().ctx.ids() == self.ctx_ids(),
  {
    proof { use_type_invariant(&self); }
    let NewTask { live, parts } = self;
    proof { use_type_invariant(&live); }
    let ghost t = live.token@;
    let (ptr, token) = live.into_parts();
    (ptr, token, parts)
  }

  pub fn new<F: Future<Output = ()> + Send + 'static>(future: F, ctx: Arc<Table>, worker: u16) -> (r: Self)
    requires ctx.ids().of(worker as WorkerId) is Some,
    ensures r.ctx_ids() == ctx.ids() && r.owner() == worker,
  {
    let (id, Tracked(owned), Tracked(fresh)) = IdSource::fresh(ctx.worker(worker).queue().ids());
    let tracked (Tracked(sm), Tracked(mut n_refs), _, _, Tracked(word), Tracked(newcomer), _, _, Tracked(unlisted), _, _, _, Tracked(turn)) =
      TaskSm::Instance::initialize(worker as WorkerId, None, None);
    let (c_n_refs, Tracked(n_refs_perm)) = PAtomicUsize::new(1);
    let (c_word, Tracked(word_perm)) = PAtomicU64::new(new_word(worker));
    let (c_flags, Tracked(flags)) = PCell::new(Flags::Queued);
    let (c_live_idx, Tracked(live_idx)) = PCell::new(0usize);
    let (ptr, Tracked(header), Tracked(future)) =
      allocate(future, ctx, c_n_refs, c_word, c_flags, c_live_idx, Ghost(sm.id()), id);
    let ghost h = header;
    let tracked owner = sm.allocate(h, &mut n_refs, header, newcomer.tracked_borrow());
    let tracked shared = TaskShared::new(
      h, sm, Count { perm: n_refs_perm, n_refs }, WordHeld { perm: word_perm, word, member: None });
    NewTask {
      live: LiveTask { ptr, token: Tracked(OwnerToken { shared, owner, future, turn, unlisted }) },
      parts: Tracked(Newcomer { newcomer: newcomer.tracked_unwrap(), owned, fresh, flags, live_idx }),
    }
  }

  /// One more reference, for a waker.
  pub fn task(&self) -> (r: TaskRef)
    ensures r.ticket_issuer() == self.ticket_issuer(),
  {
    proof { use_type_invariant(self); use_type_invariant(&self.live); }
    let tracked owner = self.live.token.borrow();
    let ptr = self.live.ptr;
    let header = ptr_ref(ptr, Tracked(owner.header_perm()));
    let tracked mut new_ref = None;
    open_atomic_invariant!(owner.shared.count.borrow() => count => {
      count_new_ref(&header.n_refs, Tracked(&mut count.perm));
      proof { new_ref = Some(owner.shared.sm.clone_owner(owner.owner.value(), &mut count.n_refs, &owner.owner)); }
    });
    TaskRef::from_raw(ptr, Tracked(RefToken { shared: owner.shared.dup(), token: new_ref.tracked_unwrap(), accepted: None }))
  }

  /// Turns the task into a stand-in for `block_on`'s future: it can be woken and can yield,
  /// but never polled or queued.
  pub fn into_block_on(self, worker: u16) -> (r: TaskRef)
    requires self.owner() == worker && self.ctx_ids().of(worker as WorkerId) is Some,
    ensures r.accepted(),
  {
    let task = self.task();
    let (_future, Tracked(accepted)) = self.turn_away(Some(worker));
    let (ptr, Tracked(token)) = task.into_parts();
    let tracked mut token = token;
    proof { token.accepted = Some(accepted); }
    TaskRef::from_raw(ptr, Tracked(token))
  }

  /// The task never becomes live. Its wakes do nothing from now on, or are those of `block_on`'s future.
  pub(super) fn turn_away(self, block_on: Option<u16>) -> (r: (LiveTask, Tracked<TaskSm::accepted>))
    requires
      block_on matches Some(w) ==> self.owner() == w && self.ctx_ids().of(w as WorkerId) is Some,
    ensures
      r.0.ticket_issuer() == self.ticket_issuer(),
      r.1@.instance_id() == self.ticket_issuer() && r.1@.value() == (block_on is Some),
  {
    let (ptr, Tracked(token), Tracked(parts)) = self.into_parts();
    let tracked mut accepted = None;
    let word = match block_on { Some(w) => block_on_word(w), None => DONE };
    {
      let header = ptr_ref(ptr, Tracked(token.header_perm()));
      let tracked shared = &token.shared;
      open_atomic_invariant!(shared.word.borrow() => held => {
        header.word.store(Tracked(&mut held.perm), word);
        proof {
          let w = match block_on { Some(w) => Word::BlockOn(w as WorkerId), None => Word::Done };
          accepted = Some(shared.sm.turn_away(w, &mut held.word, parts.newcomer));
        }
      });
    }
    (LiveTask::new(ptr, Tracked(token)), Tracked(accepted.tracked_unwrap()))
  }
}

/// A task that the worker took out of the queue for a poll, with the live task list's reference. `Locked::end_poll` takes it
/// back.
pub struct Turn {
  pub(super) ptr: *mut TaskHeader,
  pub(super) token: Tracked<OwnerToken>,
  pub(super) accepted: Tracked<TaskSm::accepted>,
}

impl Turn {
  pub open(super) spec fn wf(self) -> bool {
    &&& self.token@.wf(self.ptr)
    &&& self.accepted@.instance_id() == self.token@.ticket_issuer() && !self.accepted@.value()
  }

  /// Names the task, and nothing else ever.
  pub open(super) spec fn header(self) -> HeaderPerm {
    self.token@.owner.value()
  }

  /// How the logs name the task.
  pub open spec fn id(self) -> TID {
    self.header().value().id@
  }

  /// The number of the poll, counted from 1.
  pub open(super) spec fn turn(self) -> nat {
    self.token@.turn.value()
  }

  pub open(super) spec fn pollable(self) -> bool {
    self.token@.future.pollable()
  }

  /// No live task list has the task any more.
  pub open(super) spec fn is_unlisted(self) -> bool {
    self.token@.is_unlisted()
  }

  /// The receipt is for this very poll.
  pub open spec fn has_receipt(self, polled: Polled) -> bool {
    polled.ticket_issuer() == self.header().value().ticket_issuer@ && polled.turn() == self.turn()
  }

  /// This very poll was the last.
  pub open spec fn has_finished(self, finished: Option<Finished>) -> bool {
    finished matches Some(f) && f.ticket_issuer() == self.header().value().ticket_issuer@ && f.turn() == self.turn()
  }

  /// Gives the reference of a finished task back, which may free the task. The caller must not have the lock.
  pub fn retire(self)
    requires self.wf() && self.is_unlisted(),
  {
    let Turn { ptr, token, accepted: _ } = self;
    retire(ptr, token)
  }

  /// Polls the task, and drops its future if it finished. Both run code of the user, so the caller must not have the
  /// lock.
  pub fn poll(self) -> (r: Ended)
    requires
      self.wf() && self.pollable(),
    ensures
      r.wf(),
      r.turn.header() == self.header(),
  {
    let Turn { ptr, token: Tracked(token), accepted: Tracked(accepted) } = self;
    let tracked OwnerToken { shared, owner, mut future, turn, unlisted } = token;
    let (result, panic, polled) = poll_future(
      ptr, Tracked(&shared), Tracked(&owner), Tracked(&accepted), Tracked(&mut future), Tracked(&turn));
    let mut panic = panic;
    let tracked mut finished = None;
    if let PollResult::Ready(()) = result {
      proof { finished = Some(Finished::new(&future, &turn)); }
      let drop_panic = drop_future(ptr, Tracked(shared.sm.owner_guards_header(owner.value(), &owner)), Tracked(&mut future));
      panic = PanicPayload::first(panic, drop_panic);
    }
    let turn = Turn { ptr, token: Tracked(OwnerToken { shared, owner, future, turn, unlisted }), accepted: Tracked(accepted) };
    Ended { turn, result, panic, polled, finished: Tracked(finished) }
  }
}

/// Shows that a task's future finished in the task's turn number `turn()`. The future may be dropped since.
pub tracked struct Finished {
  ghost ticket_issuer: InstanceId,
  ghost turn: nat,
}

impl Finished {
  pub closed spec fn ticket_issuer(self) -> InstanceId {
    self.ticket_issuer
  }

  pub closed spec fn turn(self) -> nat {
    self.turn
  }

  proof fn new(tracked future: &FuturePerm, tracked turn: &TaskSm::turn) -> (tracked r: Self)
    requires future.finished(),
    ensures r.ticket_issuer() == turn.instance_id() && r.turn() == turn.value(),
  {
    Finished { ticket_issuer: turn.instance_id(), turn: turn.value() }
  }
}

/// A turn whose poll is over, but which the queue still counts as running: see `Locked::end_poll`.
pub struct Ended {
  pub turn: Turn,
  pub result: PollResult<()>,
  /// From the poll or from the future's destructor. Whoever ends the poll must continue it afterwards.
  pub panic: Option<PanicPayload>,
  pub polled: Tracked<Polled>,
  pub finished: Tracked<Option<Finished>>,
}

impl Ended {
  pub open spec fn wf(self) -> bool {
    &&& self.turn.wf() && self.turn.has_receipt(self.polled@)
    &&& self.result == PollResult::<()>::Ready(()) && self.turn.has_finished(self.finished@)
      || self.result == PollResult::<()>::Pending && self.turn.pollable()
  }
}

}
