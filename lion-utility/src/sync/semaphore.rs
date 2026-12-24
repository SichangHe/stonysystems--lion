//! `Semaphore`. The verified `PermitKernel` counts, and the queue is first come, first served.
//!
//! Verified: each `Permit` has a `Grant` from its own semaphore's kernel, also if it had to wait.
//! What is outside `verus!` is not; it only passes on, or could at worst lose a permit.

use crate::sync::block_on;
use crate::sync::guarded::{Invariant, Lock};
use crate::sync::owner::HasSemaphore;
use crate::sync::permit_kernel::{Grant, PermitKernel, PermitsId};
#[cfg(verus_keep_ghost)]
use crate::sync::queue::none_missed;
use crate::sync::queue::{clone_waker, Gives, Look, Queue, Wakers, USED_UP};
use lion_executor::coop;
use std::future::Future;
use std::pin::Pin;
use std::sync::Arc;
use std::task::{Context, Poll, Waker};
use vstd::prelude::*;

verus! {

#[derive(Debug, PartialEq, Eq)]
pub struct AcquireError(());

#[derive(Debug, PartialEq, Eq)]
pub enum TryAcquireError {
  Closed,
  NoPermits,
}

}

impl std::fmt::Display for AcquireError {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    write!(f, "semaphore closed")
  }
}

impl std::error::Error for AcquireError {}

impl std::fmt::Display for TryAcquireError {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    match self {
      TryAcquireError::Closed => write!(f, "semaphore closed"),
      TryAcquireError::NoPermits => write!(f, "no permits available"),
    }
  }
}

impl std::error::Error for TryAcquireError {}

verus! {

struct State {
  permits: PermitKernel,
  queue: Queue<Grant>,
  is_closed: bool,
}

spec fn grants_of(id: PermitsId) -> spec_fn(u64, Grant) -> bool {
  |n: u64, grant: Grant| grant.id() == id && grant.n() == n
}

impl Invariant for State {
  type Id = PermitsId;

  closed spec fn inv(self, id: PermitsId) -> bool {
    &&& self.permits.wf() && self.permits.id() == id
    &&& self.queue.wf() && self.queue.gives() == grants_of(id) && !self.queue.has_permit()
    &&& none_missed(self.queue.next(), self.permits)
  }
}

impl Gives<Grant> for PermitKernel {
  type Id = PermitsId;

  open spec fn source(self) -> PermitsId {
    self.id()
  }

  open spec fn is_whole(self) -> bool {
    self.wf()
  }

  closed spec fn gives(self) -> spec_fn(u64, Grant) -> bool {
    grants_of(self.id())
  }

  open spec fn gave(self, after: Self, n: u64, is_given: bool) -> bool {
    &&& is_given == (n <= self.free() && n <= u32::MAX)
    &&& after.free() == self.free() - if is_given { n as int } else { 0 }
    &&& after.total() == self.total()
  }

  #[inline(always)]
  fn give(&mut self, n: u64) -> Option<Grant> {
    if n > u32::MAX as u64 { None } else { self.take(n as u32) }
  }
}

enum Step {
  /// With the ID in the queue.
  Waits(u64),
  Has(Grant),
  Closed,
  /// As `Look::NeedsWaker`.
  NeedsWaker,
  /// See `queue::USED_UP`.
  UsedUp,
}

impl State {
  /// Not before those who wait.
  #[inline(always)]
  fn try_take(&mut self, n: u32) -> (r: Result<Grant, TryAcquireError>)
    requires old(self).inv(old(self).permits.id()),
    ensures
      final(self).permits.id() == old(self).permits.id() && final(self).inv(old(self).permits.id()),
      r matches Ok(grant) ==> grant.id() == old(self).permits.id() && grant.n() == n,
      final(self).permits.free() == old(self).permits.free() - if r is Ok { n as int } else { 0 },
      final(self).queue == old(self).queue,
      (r matches Err(TryAcquireError::Closed)) == old(self).is_closed,
      r matches Err(TryAcquireError::NoPermits) ==>
        n > old(self).permits.free() || n > 0 && old(self).queue.next() is Some,
  {
    if self.is_closed {
      return Err(TryAcquireError::Closed);
    }
    if n == 0 || self.queue.is_empty() {
      if let Some(grant) = self.permits.take(n) {
        return Ok(grant);
      }
    }
    Err(TryAcquireError::NoPermits)
  }

  /// `own` as in `Queue::poll`.
  fn poll(&mut self, waits: Option<u64>, n: u32, waker: &Waker, own: &mut Option<Waker>) -> (r: Step)
    requires old(self).inv(old(self).permits.id()),
    ensures
      final(self).inv(old(self).permits.id()),
      r matches Step::Has(grant) ==> grant.id() == old(self).permits.id(),
      (*old(own)) is Some ==> !(r is NeedsWaker),
  {
    match waits {
      Some(id) => match self.queue.poll(id, waker, own) {
        Look::Pending => Step::Waits(id),
        Look::Ready(Some(grant)) => Step::Has(grant),
        Look::Ready(None) => Step::Closed,
        Look::NeedsWaker => Step::NeedsWaker,
      },
      None => match self.try_take(n) {
        Ok(grant) => Step::Has(grant),
        Err(TryAcquireError::Closed) => Step::Closed,
        Err(TryAcquireError::NoPermits) => match own.take() {
          Some(waker) => match self.queue.park(n as u64, waker) {
            Ok(id) => Step::Waits(id),
            Err(waker) => {
              *own = Some(waker);
              Step::UsedUp
            }
          },
          None => Step::NeedsWaker,
        },
      },
    }
  }

  #[inline(always)]
  fn give_back(&mut self, grant: Grant) -> Option<Wakers>
    requires old(self).inv(grant.id()),
    ensures final(self).inv(grant.id()),
  {
    self.permits.give_back(grant);
    self.queue.serve_all(&mut self.permits)
  }

  /// Also gives the waker of the one that left.
  fn leave(&mut self, id: u64) -> (Option<Wakers>, Option<Waker>)
    requires old(self).inv(old(self).permits.id()),
    ensures final(self).inv(old(self).permits.id()),
  {
    let (unseen, waker) = self.queue.leave(id);
    if let Some(unseen) = unseen {
      self.permits.give_back(unseen);
    }
    // Also if it got nothing: it may have been in the way of smaller ones.
    (self.queue.serve_all(&mut self.permits), waker)
  }

  /// `Err` if there would be more than `Semaphore::MAX_PERMITS`.
  fn add(&mut self, n: usize) -> (r: Result<Option<Wakers>, ()>)
    requires old(self).inv(old(self).permits.id()) && old(self).permits.id().limit is None,
    ensures final(self).inv(old(self).permits.id()),
  {
    if self.permits.free() > MAX_PERMITS as u64 || n as u64 > MAX_PERMITS as u64 - self.permits.free() {
      return Err(());
    }
    self.permits.add(n as u64);
    Ok(self.queue.serve_all(&mut self.permits))
  }
}

const MAX_PERMITS: usize = usize::MAX >> 3;

pub struct Semaphore {
  state: Lock<State>,
}

#[inline(always)]
fn wake(wakers: Option<Wakers>) {
  if let Some(wakers) = wakers {
    wakers.wake();
  }
}

impl Semaphore {
  /// Which semaphore, and how many permits it can have.
  pub closed spec fn id(&self) -> PermitsId {
    self.state.id()
  }

  const fn with_limit(n_permits: usize, Ghost(limit): Ghost<Option<nat>>) -> (r: Self)
    requires limit matches Some(limit) ==> n_permits <= limit,
    ensures r.id().limit == limit,
  {
    let permits = PermitKernel::new(n_permits as u64, Ghost(limit));
    let ghost id = permits.id();
    let state = State { permits, queue: Queue::new(Ghost(grants_of(id))), is_closed: false };
    Semaphore { state: Lock::new(state, Ghost(id)) }
  }

  const fn without_limit(n_permits: usize) -> (r: Self)
    ensures r.id().limit is None,
  {
    Self::with_limit(n_permits, Ghost(None))
  }

  /// With one permit for ever.
  pub(crate) const fn single() -> (r: Self)
    ensures r.id().limit == Some(1nat),
  {
    Self::with_limit(1, Ghost(Some(1nat)))
  }

  /// Also gives back `own`, or the waker that it replaced: both are dropped without the lock.
  fn poll_with(&self, waits: Option<u64>, n: u32, waker: &Waker, own: Option<Waker>) -> (r: (Step, Option<Waker>))
    ensures
      r.0 matches Step::Has(grant) ==> grant.id() == self.id(),
      own is Some ==> !(r.0 is NeedsWaker),
  {
    let ghost id = self.id();
    self.state.with(|state: &mut State| -> (r: (Step, Option<Waker>))
      requires old(state).inv(id),
      ensures
        final(state).inv(id),
        r.0 matches Step::Has(grant) ==> grant.id() == id,
        own is Some ==> !(r.0 is NeedsWaker),
      {
        let mut own = own;
        let step = state.poll(waits, n, waker, &mut own);
        (step, own)
      })
  }

  #[inline(always)]
  fn poll(&self, waits: Option<u64>, n: u32, waker: &Waker) -> (r: Step)
    ensures
      r matches Step::Has(grant) ==> grant.id() == self.id() && grant.n() == n,
      !(r is NeedsWaker),
  {
    if waits.is_none() {
      match self.try_take(n) {
        Ok(grant) => return Step::Has(grant),
        Err(TryAcquireError::Closed) => return Step::Closed,
        Err(TryAcquireError::NoPermits) => {}
      }
    }
    self.poll_waiting(waits, n, waker)
  }

  #[cold]
  fn poll_waiting(&self, waits: Option<u64>, n: u32, waker: &Waker) -> (r: Step)
    ensures
      r matches Step::Has(grant) ==> grant.id() == self.id() && grant.n() == n,
      !(r is NeedsWaker),
  {
    let own = if waits.is_none() { Some(clone_waker(waker)) } else { None };
    let (step, _) = self.poll_with(waits, n, waker, own);
    let step = if let Step::NeedsWaker = step {
      self.poll_with(waits, n, waker, Some(clone_waker(waker))).0
    } else {
      step
    };
    match step {
      // Cannot be: the queue finds the waiter by its ID, and its number is this `n`. But that this
      // `Acquire` has the ID it got for `n` is not proven.
      Step::Has(grant) if grant.n() != n => {
        self.give_back(grant);
        Step::Closed
      }
      step => step,
    }
  }

  #[inline(always)]
  fn try_take(&self, n: u32) -> (r: Result<Grant, TryAcquireError>)
    ensures r matches Ok(grant) ==> grant.id() == self.id() && grant.n() == n,
  {
    let ghost id = self.id();
    self.state.with(|state: &mut State| -> (r: Result<Grant, TryAcquireError>)
      requires old(state).inv(id),
      ensures
        final(state).inv(id),
        r matches Ok(grant) ==> grant.id() == id && grant.n() == n,
      { state.try_take(n) })
  }

  /// Not inlined, so that dropping a guard is small and is inlined: else the guard goes through memory.
  #[inline(never)]
  fn give_back(&self, grant: Grant)
    requires grant.id() == self.id(),
  {
    let ghost id = self.id();
    wake(self.state.with(|state: &mut State| -> (r: Option<Wakers>)
      requires old(state).inv(id),
      ensures final(state).inv(id),
      { state.give_back(grant) }))
  }

  fn leave(&self, waiter: u64) {
    let ghost id = self.id();
    let (wakers, _waker) = self.state.with(|state: &mut State| -> (r: (Option<Wakers>, Option<Waker>))
      requires old(state).inv(id),
      ensures final(state).inv(id),
      { state.leave(waiter) });
    wake(wakers)
  }

  fn forget(&self, grant: Grant)
    requires grant.id() == self.id(),
  {
    let ghost id = self.id();
    self.state.with(|state: &mut State| -> (r: ())
      requires old(state).inv(id),
      ensures final(state).inv(id),
      { state.permits.forget_held(grant) })
  }

  /// Not for a mutex's semaphore, which nobody else can reach.
  fn try_add(&self, n: usize) -> (r: Result<(), ()>)
    requires self.id().limit is None,
  {
    let ghost id = self.id();
    let wakers = self.state.with(|state: &mut State| -> (r: Result<Option<Wakers>, ()>)
      requires old(state).inv(id),
      ensures final(state).inv(id),
      { state.add(n) })?;
    wake(wakers);
    Ok(())
  }

  /// Takes away up to `n` free permits. Says how many.
  pub fn forget_permits(&self, n: usize) -> usize {
    let ghost id = self.id();
    self.state.with(|state: &mut State| -> (r: usize)
      requires old(state).inv(id),
      ensures final(state).inv(id),
      { state.permits.forget_free(n as u64) as usize })
  }

  pub fn available_permits(&self) -> usize {
    let ghost id = self.id();
    self.state.with(|state: &mut State| -> (r: usize)
      requires old(state).inv(id),
      ensures final(state).inv(id),
      { state.permits.free() as usize })
  }

  pub fn close(&self) {
    let ghost id = self.id();
    self.state.with(|state: &mut State| -> (r: Wakers)
      requires old(state).inv(id),
      ensures final(state).inv(id),
      {
        state.is_closed = true;
        state.queue.send_away()
      }).wake()
  }

  pub fn is_closed(&self) -> bool {
    let ghost id = self.id();
    self.state.with(|state: &mut State| -> (r: bool)
      requires old(state).inv(id),
      ensures final(state).inv(id),
      { state.is_closed })
  }

  #[verifier::external_body]
  fn is_same(&self, other: &Self) -> (r: bool)
    ensures r ==> self == other,
  {
    std::ptr::eq(self, other)
  }
}

}

impl std::fmt::Debug for Semaphore {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    f.debug_struct("Semaphore").field("permits", &self.available_permits()).finish()
  }
}

impl Semaphore {
  /// As Tokio's.
  pub const MAX_PERMITS: usize = MAX_PERMITS;

  pub const fn new(n_permits: usize) -> Self {
    assert!(n_permits <= Self::MAX_PERMITS, "too many permits");
    Self::without_limit(n_permits)
  }

  pub const fn const_new(n_permits: usize) -> Self {
    Self::new(n_permits)
  }

  pub fn add_permits(&self, n: usize) {
    self.try_add(n).expect("too many permits");
  }

  pub fn acquire(&self) -> Acquire<&Self> {
    Acquire::new(self, 1)
  }

  pub fn acquire_many(&self, n: u32) -> Acquire<&Self> {
    Acquire::new(self, n)
  }

  pub fn acquire_owned(self: Arc<Self>) -> Acquire<Arc<Self>> {
    Acquire::new(self, 1)
  }

  pub fn acquire_many_owned(self: Arc<Self>, n: u32) -> Acquire<Arc<Self>> {
    Acquire::new(self, n)
  }

  pub fn try_acquire(&self) -> Result<SemaphorePermit<'_>, TryAcquireError> {
    Permit::try_new(self, 1)
  }

  pub fn try_acquire_many(&self, n: u32) -> Result<SemaphorePermit<'_>, TryAcquireError> {
    Permit::try_new(self, n)
  }

  pub fn try_acquire_owned(self: Arc<Self>) -> Result<OwnedSemaphorePermit, TryAcquireError> {
    Permit::try_new(self, 1)
  }

  pub fn try_acquire_many_owned(self: Arc<Self>, n: u32) -> Result<OwnedSemaphorePermit, TryAcquireError> {
    Permit::try_new(self, n)
  }

  pub fn blocking_acquire(&self) -> Result<SemaphorePermit<'_>, AcquireError> {
    block_on(self.acquire())
  }

  pub fn blocking_acquire_many(&self, n: u32) -> Result<SemaphorePermit<'_>, AcquireError> {
    block_on(self.acquire_many(n))
  }

  pub fn blocking_acquire_owned(self: Arc<Self>) -> Result<OwnedSemaphorePermit, AcquireError> {
    block_on(self.acquire_owned())
  }

  pub fn blocking_acquire_many_owned(self: Arc<Self>, n: u32) -> Result<OwnedSemaphorePermit, AcquireError> {
    block_on(self.acquire_many_owned(n))
  }
}

verus! {

impl HasSemaphore for &Semaphore {
  open spec fn permits_id(&self) -> PermitsId {
    self.id()
  }

  #[inline(always)]
  fn semaphore(&self) -> &Semaphore {
    self
  }

  fn share(&self) -> Self {
    *self
  }
}

impl HasSemaphore for Arc<Semaphore> {
  open spec fn permits_id(&self) -> PermitsId {
    (**self).id()
  }

  #[inline(always)]
  fn semaphore(&self) -> &Semaphore {
    &**self
  }

  fn share(&self) -> Self {
    self.clone()
  }
}

/// Dropping it leaves the queue.
#[must_use = "futures do nothing unless polled"]
pub struct Acquire<S: HasSemaphore> {
  /// `None` once it is done.
  owner: Option<S>,
  n: u32,
  /// Its ID, while it is in the queue.
  waits: Option<u64>,
}

impl<S: HasSemaphore> Acquire<S> {
  pub(crate) fn new(owner: S, n: u32) -> Self {
    Acquire { owner: Some(owner), n, waits: None }
  }

  /// Must not be done. `None` as `Step::UsedUp`.
  #[inline(always)]
  fn step(&mut self, waker: &Waker) -> (r: Option<Poll<Result<Permit<S>, AcquireError>>>)
    ensures r matches Some(Poll::Ready(Ok(permit))) ==> permit.n() == old(self).n,
  {
    let step = match &self.owner {
      Some(owner) => owner.semaphore().poll(self.waits, self.n, waker),
      None => return Some(Poll::Ready(Err(AcquireError(())))),
    };
    match step {
      Step::Waits(id) => {
        self.waits = Some(id);
        return Some(Poll::Pending);
      }
      Step::UsedUp => return None,
      _ => {}
    }
    self.waits = None;
    match (self.owner.take(), step) {
      (Some(owner), Step::Has(grant)) => Some(Poll::Ready(Ok(Permit { owner, grant }))),
      _ => Some(Poll::Ready(Err(AcquireError(())))),
    }
  }
}

/// Gives its permits back when dropped.
#[must_use]
pub struct Permit<S: HasSemaphore> {
  pub(super) owner: S,
  pub(super) grant: Grant,
}

impl<S: HasSemaphore> Permit<S> {
  #[verifier::type_invariant]
  pub(super) open spec fn wf(self) -> bool {
    self.grant.id() == self.owner.permits_id()
  }

  pub closed spec fn n(self) -> u32 {
    self.grant.n()
  }

  pub(crate) fn try_new(owner: S, n: u32) -> (r: Result<Self, TryAcquireError>)
    ensures r matches Ok(permit) ==> permit.n() == n,
  {
    let grant = owner.semaphore().try_take(n)?;
    Ok(Permit { owner, grant })
  }

  /// Leaves none.
  #[inline(always)]
  pub(super) fn take_all(&mut self) -> (r: Grant)
    ensures
      r.id() == final(self).owner.permits_id() && r.n() == old(self).grant.n(),
      final(self).owner == old(self).owner,
    opens_invariants none
    no_unwind
  {
    proof { use_type_invariant(&*self); }
    self.grant.take_all()
  }

  #[inline(always)]
  fn give_back(&mut self) {
    let grant = self.take_all();
    if grant.n() > 0 {
      self.owner.semaphore().give_back(grant);
    }
  }

  /// The semaphore has fewer permits from now on.
  pub fn forget(mut self) {
    let grant = self.take_all();
    self.owner.semaphore().forget(grant);
  }

  fn join(&mut self, grant: Grant) -> (r: Result<(), Grant>)
    requires grant.id() == old(self).owner.permits_id(),
    ensures
      final(self).owner == old(self).owner,
      r matches Err(back) ==> back == grant,
    opens_invariants none
    no_unwind
  {
    proof { use_type_invariant(&*self); }
    self.grant.merge(grant)
  }

  fn try_merge(&mut self, mut other: Self) -> Result<(), &'static str> {
    if !self.owner.semaphore().is_same(other.owner.semaphore()) {
      return Err("merging permits from different semaphore instances");
    }
    let grant = other.take_all();
    match self.join(grant) {
      Ok(()) => Ok(()),
      Err(grant) => {
        self.owner.semaphore().give_back(grant);
        Err("too many permits")
      }
    }
  }

  fn split_grant(&mut self, n: u32) -> (r: Option<Grant>)
    ensures
      final(self).owner == old(self).owner,
      r matches Some(grant) ==> grant.id() == old(self).owner.permits_id(),
    opens_invariants none
    no_unwind
  {
    proof { use_type_invariant(&*self); }
    self.grant.split(n)
  }

  /// `None` if it has fewer than `n`.
  pub fn split(&mut self, n: usize) -> Option<Self>
  where
    S: Clone,
  {
    if n > u32::MAX as usize {
      return None;
    }
    let owner = self.owner.share();
    let grant = self.split_grant(n as u32)?;
    Some(Permit { owner, grant })
  }

  pub fn num_permits(&self) -> usize {
    self.grant.n() as usize
  }
}

}

impl<S: HasSemaphore> Unpin for Acquire<S> {}

impl<S: HasSemaphore> Future for Acquire<S> {
  type Output = Result<Permit<S>, AcquireError>;

  fn poll(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Self::Output> {
    let this = self.get_mut();
    coop::limited(cx, coop::CHEAP, |cx| {
      assert!(this.owner.is_some(), "polled after it was done");
      this.step(cx.waker()).expect(USED_UP)
    })
  }
}

impl<S: HasSemaphore> Drop for Acquire<S> {
  fn drop(&mut self) {
    if let (Some(owner), Some(id)) = (&self.owner, self.waits) {
      owner.semaphore().leave(id);
    }
  }
}

pub type SemaphorePermit<'a> = Permit<&'a Semaphore>;
pub type OwnedSemaphorePermit = Permit<Arc<Semaphore>>;

impl<S: HasSemaphore> Permit<S> {
  pub fn merge(&mut self, other: Self) {
    self.try_merge(other).unwrap_or_else(|e| panic!("{e}"));
  }

  pub fn semaphore(&self) -> &S {
    &self.owner
  }
}

impl<S: HasSemaphore> std::fmt::Debug for Permit<S> {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    f.debug_struct("SemaphorePermit").field("permits", &self.grant.n()).finish_non_exhaustive()
  }
}

// Verus lets no `drop` panic, as a waker may.
impl<S: HasSemaphore> Drop for Permit<S> {
  #[inline]
  fn drop(&mut self) {
    self.give_back();
  }
}
