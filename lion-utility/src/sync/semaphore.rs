//! `Semaphore`. The verified `PermitKernel` counts, and the queue is first come, first served.
//!
//! Verified: each `Permit` has a `Grant` from its own semaphore's kernel, also if it had to wait. And each step under the lock does what it says.
//! The way from there to the caller is proven only in part: what the functions below promise (listed in `TCB_and_limitations.md`). The rest,
//! as all that is outside `verus!`, is at most tested. A fault there could lose permits, leave a dropped `Acquire` in the line, or not close.

use crate::sync::block_on;
use crate::sync::guarded::{Invariant, Lock};
use crate::sync::owner::HasSemaphore;
use crate::sync::permit_kernel::{Grant, PermitKernel, PermitsId};
#[cfg(verus_keep_ghost)]
use crate::sync::queue::{all_of, called_by, is_at, is_in, lemma_unseen_positive, lemma_unseen_push, lemma_unseen_remove, lemma_unseen_update,
  n_unseen, none_missed, woken, Turn, Waiter};
use crate::sync::queue::{clone_waker, Called, Gives, Look, Queue, Wakers, USED_UP};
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
    // Nobody waits for more than `PermitKernel::give` can give at once.
    &&& forall |i: int| 0 <= i < self.queue.line().len() ==> (#[trigger] self.queue.line()[i]).n <= u32::MAX
  }

  /// So that `served::everyone_is_served` is about this code.
  closed spec fn may_become(self, after: Self) -> bool {
    exists |m: Move| #[trigger] moved(self, after, m)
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

  open spec fn n_left(self) -> Option<int> {
    Some(self.free() as int)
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
  /// The permits that nobody has who asked for them and looked.
  spec fn stock(self) -> int {
    self.permits.free() + n_unseen(self.queue.line())
  }
}

/// `n` permits came to the stock, and none was lost. Not promised beyond 2^64 permits, see `PermitKernel::give_back`.
spec fn stocked(before: State, after: State, n: int) -> bool {
  before.stock() + n <= u64::MAX ==> after.stock() == before.stock() + n
}

/// The next one in the line gets the same ID in both. So whoever makes this step gives none.
spec fn same_ids(before: State, after: State) -> bool {
  after.queue.next_id() == before.queue.next_id()
}

/// `n` permits came. Some who waited were served, with their wakers in `wakers`. Nobody left.
spec fn served(before: State, after: State, n: int, wakers: Seq<Waker>) -> bool {
  &&& stocked(before, after, n) && same_ids(before, after)
  &&& after.is_closed == before.is_closed && woken(before.queue.line(), after.queue.line(), wakers)
}

/// The waiter `id` left, if it was there, and nobody else. What it got but did not see is given back. Then some were served, with their wakers in `wakers`.
spec fn left(before: State, after: State, id: u64, wakers: Seq<Waker>) -> bool {
  let (line, line_after) = (before.queue.line(), after.queue.line());
  &&& after.is_closed == before.is_closed && stocked(before, after, 0) && same_ids(before, after)
  &&& is_in(line, id) ==> exists |i: int| #[trigger] is_at(line, i, id) && woken(line.remove(i), line_after, wakers)
  &&& !is_in(line, id) ==> woken(line, line_after, wakers)
}

/// All who waited were sent away, with their wakers in `wakers`. Who was served, but did not look, stays.
spec fn closed(before: State, after: State, wakers: Seq<Waker>) -> bool {
  let (line, line_after) = (before.queue.line(), after.queue.line());
  &&& after.is_closed && after.stock() == before.stock() && same_ids(before, after)
  &&& forall |i: int| 0 <= i < line_after.len() ==> (#[trigger] line_after[i]).turn is Served && line.contains(line_after[i])
  &&& forall |i: int| 0 <= i < line.len() ==> match #[trigger] line[i].turn {
    Turn::Waits(waker) => wakers.contains(waker),
    Turn::Served(_) => line_after.contains(line[i]),
  }
}

spec fn waiting(id: u64, n: u64, waker: Waker) -> Waiter<Grant> {
  Waiter { id, n, turn: Turn::Waits(waker) }
}

/// What a poll of `Acquire` does to the line: nobody else leaves, and a grant is that of the waiter `waits`. Who joins the line gets an ID that
/// nobody had before. `UsedUp` is said only if there are no more.
spec fn polled(before: State, after: State, waits: Option<u64>, n: u32, step: Step) -> bool {
  let (line, line_after) = (before.queue.line(), after.queue.line());
  &&& after.is_closed == before.is_closed
  &&& after.stock() == before.stock() - if let Step::Has(grant) = step { grant.n() as int } else { 0 }
  &&& after.queue.next_id() == before.queue.next_id() + if waits is None && step is Waits { 1int } else { 0 }
  &&& step is UsedUp ==> waits is None && before.queue.is_used_up()
  &&& match (waits, step) {
    (Some(id), Step::Has(grant)) => exists |i: int| #[trigger] is_at(line, i, id)
      && line[i].turn == Turn::Served(grant) && line_after == line.remove(i),
    (Some(id), Step::Waits(same)) => same == id && exists |i: int| #[trigger] is_at(line, i, id) && line[i].turn is Waits
      && (line_after == line || exists |waker: Waker|
        line_after == line.update(i, #[trigger] waiting(id, line[i].n, waker))),
    (Some(id), Step::Closed) => !is_in(line, id) && line_after == line,
    (None, Step::Waits(id)) => id == before.queue.next_id() && !is_in(line, id) && exists |waker: Waker|
      line_after == line.push(#[trigger] waiting(id, n as u64, waker)),
    (None, Step::Closed) => before.is_closed && line_after == line,
    (None, Step::Has(grant)) => line_after == line && grant.n() == n && (n > 0 ==> before.queue.next() is None),
    (Some(id), _) => line_after == line && exists |i: int| #[trigger] is_at(line, i, id) && line[i].turn is Waits,
    _ => line_after == line,
  }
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
      final(self).queue == old(self).queue && final(self).is_closed == old(self).is_closed,
      r is Ok && n > 0 ==> old(self).queue.next() is None,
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
      polled(*old(self), *final(self), waits, n, r),
  {
    match waits {
      Some(id) => match self.queue.poll(id, waker, own) {
        Look::Pending => {
          proof {
            let line = old(self).queue.line();
            let i = choose |i: int| #[trigger] is_at(line, i, id) && line[i].turn is Waits
              && (self.queue.line() == line || *old(own) is Some
                && self.queue.line() == line.update(i, waiting(id, line[i].n, (*old(own)).unwrap())));
            assert(is_at(line, i, id));
            if self.queue.line() != line {
              lemma_unseen_update(line, i, waiting(id, line[i].n, (*old(own)).unwrap()));
            }
          }
          Step::Waits(id)
        }
        Look::Ready(Some(grant)) => {
          proof {
            let line = old(self).queue.line();
            let i = choose |i: int| #[trigger] is_at(line, i, id) && line[i].turn == Turn::Served(grant)
              && grants_of(old(self).permits.id())(line[i].n, grant) && self.queue.line() == line.remove(i);
            lemma_unseen_remove(line, i);
          }
          Step::Has(grant)
        }
        Look::Ready(None) => Step::Closed,
        Look::NeedsWaker => Step::NeedsWaker,
      },
      None => match self.try_take(n) {
        Ok(grant) => Step::Has(grant),
        Err(TryAcquireError::Closed) => Step::Closed,
        Err(TryAcquireError::NoPermits) => match own.take() {
          Some(waker) => match self.queue.park(n as u64, waker) {
            Ok(id) => {
              assert(self.queue.line() == old(self).queue.line().push(waiting(id, n as u64, (*old(own)).unwrap())));
              proof { lemma_unseen_push(old(self).queue.line(), waiting(id, n as u64, (*old(own)).unwrap())); }
              Step::Waits(id)
            }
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
  fn give_back(&mut self, grant: Grant) -> (r: Option<Wakers>)
    requires old(self).inv(grant.id()),
    ensures final(self).inv(grant.id()) && served(*old(self), *final(self), grant.n() as int, all_of(r)),
  {
    proof { lemma_unseen_positive(self.queue.line()); }
    self.permits.give_back(grant);
    self.queue.serve_all(&mut self.permits)
  }

  /// Also gives the waker of the one that left.
  fn leave(&mut self, id: u64) -> (r: (Option<Wakers>, Option<Waker>))
    requires old(self).inv(old(self).permits.id()),
    ensures final(self).inv(old(self).permits.id()) && left(*old(self), *final(self), id, all_of(r.0)),
  {
    let ghost line = self.queue.line();
    let (unseen, waker) = self.queue.leave(id);
    proof {
      if is_in(line, id) {
        let i = choose |i: int| #[trigger] is_at(line, i, id) && self.queue.line() == line.remove(i)
          && (unseen is Some == line[i].turn is Served)
          && (unseen matches Some(grant) ==> grants_of(self.permits.id())(line[i].n, grant));
        lemma_unseen_remove(line, i);
      }
      lemma_unseen_positive(self.queue.line());
    }
    if let Some(unseen) = unseen {
      self.permits.give_back(unseen);
    }
    // Also if it got nothing: it may have been in the way of smaller ones.
    (self.queue.serve_all(&mut self.permits), waker)
  }

  /// `Err` if there would be more than `Semaphore::MAX_PERMITS` free ones, and only then.
  fn add(&mut self, n: usize) -> (r: Result<Option<Wakers>, ()>)
    requires old(self).inv(old(self).permits.id()) && old(self).permits.id().limit is None,
    ensures
      final(self).inv(old(self).permits.id()),
      r matches Ok(wakers) ==> served(*old(self), *final(self), n as int, all_of(wakers)),
      r is Err ==> *final(self) == *old(self),
      r is Err <==> old(self).permits.free() + n > MAX_PERMITS,
  {
    if self.permits.free() > MAX_PERMITS as u64 || n as u64 > MAX_PERMITS as u64 - self.permits.free() {
      return Err(());
    }
    self.permits.add(n as u64);
    Ok(self.queue.serve_all(&mut self.permits))
  }

  fn close(&mut self) -> (r: Wakers)
    requires old(self).inv(old(self).permits.id()),
    ensures final(self).inv(old(self).permits.id()) && closed(*old(self), *final(self), r.all()),
  {
    self.is_closed = true;
    self.queue.send_away()
  }
}

const MAX_PERMITS: usize = usize::MAX >> 3;

pub struct Semaphore {
  state: Lock<State>,
}

/// Not inlined, so that a release for which nobody waits saves fewer registers.
///
/// TODO: with 64 tasks that wait, an acquire and release takes 3 to 5% longer (4 to 7 of 126 ns) than without
/// the care that a panic of one waker spares the others. Inlined, a free semaphore takes 2 to 5% longer instead (0.5 of 14 ns). The cause of the first is not known.
#[inline(never)]
fn wake_all(wakers: Wakers) -> (r: Tracked<Called>)
  ensures r@.wakers() == wakers.all(),
{
  wakers.wake()
}

#[inline(always)]
fn wake(wakers: Option<Wakers>) -> (r: Tracked<Option<Called>>)
  ensures called_by(r@) == all_of(wakers),
{
  match wakers {
    Some(wakers) => {
      let Tracked(called) = wake_all(wakers);
      Tracked(Some(called))
    }
    None => Tracked(None),
  }
}

impl Semaphore {
  /// Which semaphore, and how many permits it can have.
  pub closed spec fn id(&self) -> PermitsId {
    self.state.id()
  }

  /// `n` permits came back, or are new.
  pub closed spec fn has_got_back(&self, n: int) -> bool {
    exists |before: State, after: State, wakers: Seq<Waker>|
      #[trigger] self.state.has_changed(before, after) && #[trigger] served(before, after, n, wakers)
  }

  /// Somebody had the lock, and changed neither the line nor the free permits.
  pub closed spec fn has_looked(&self) -> bool {
    exists |before: State, after: State| #[trigger] self.state.has_changed(before, after) && moved(before, after, Move::Look)
  }

  /// `try_acquire` took `n` permits.
  spec fn has_taken(&self, n: int) -> bool {
    exists |before: State, after: State| #[trigger] self.state.has_changed(before, after) && took(before, after, n)
  }

  /// `try_acquire` found that it may not have `n` permits, and changed nothing.
  pub(crate) closed spec fn has_refused(&self, n: u32, error: TryAcquireError) -> bool {
    exists |before: State, after: State| #[trigger] self.state.has_changed(before, after) && moved(before, after, Move::Look)
      && match error {
        TryAcquireError::Closed => before.is_closed,
        TryAcquireError::NoPermits => n > before.permits.free() || n > 0 && before.queue.next() is Some,
      }
  }

  /// With `n` more there would be more than `MAX_PERMITS` free ones. So none were added, and nothing changed.
  spec fn has_refused_to_add(&self, n: int) -> bool {
    exists |before: State, after: State| #[trigger] self.state.has_changed(before, after) && moved(before, after, Move::Look)
      && before.permits.free() + n > MAX_PERMITS
  }

  /// A poll for `n` permits, by `waits` if it was in the line already, came to `step`.
  spec fn has_polled(&self, waits: Option<u64>, n: u32, step: Step) -> bool {
    exists |before: State, after: State| #[trigger] self.state.has_changed(before, after) && polled(before, after, waits, n, step)
  }

  /// What `poll` may tell its caller: what a step under the lock came to. So a poll that does no more than this loses no permit.
  spec fn may_say(&self, waits: Option<u64>, n: u32, step: Step) -> bool {
    self.has_polled(waits, n, step) || match step {
      Step::Has(grant) => waits is None && self.has_taken(n as int),
      Step::Closed => waits is None && self.has_refused(n, TryAcquireError::Closed) || self.has_given_back_wrong(waits, n),
      _ => false,
    }
  }

  /// A poll got another number than `n`, and gave it back.
  spec fn has_given_back_wrong(&self, waits: Option<u64>, n: u32) -> bool {
    exists |grant: Grant| #[trigger] self.has_polled(waits, n, Step::Has(grant)) && grant.n() != n && self.has_got_back(grant.n() as int)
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
      self.has_polled(waits, n, r.0),
  {
    let ghost id = self.id();
    self.state.with(|state: &mut State| -> (r: (Step, Option<Waker>))
      requires old(state).inv(id),
      ensures
        final(state).inv(id),
        r.0 matches Step::Has(grant) ==> grant.id() == id,
        own is Some ==> !(r.0 is NeedsWaker),
        moved(*old(state), *final(state), Move::Poll(waits, n, r.0)),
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
      self.may_say(waits, n, r),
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
      self.may_say(waits, n, r),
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
    ensures
      r matches Ok(grant) ==> grant.id() == self.id() && grant.n() == n,
      match r {
        Ok(_) => self.has_taken(n as int),
        Err(error) => self.has_refused(n, error),
      },
  {
    let ghost id = self.id();
    self.state.with(|state: &mut State| -> (r: Result<Grant, TryAcquireError>)
      requires old(state).inv(id),
      ensures
        final(state).inv(id),
        r matches Ok(grant) ==> grant.id() == id && grant.n() == n,
        moved(*old(state), *final(state), if r is Ok { Move::Take(n as int) } else { Move::Look }),
        r matches Err(TryAcquireError::Closed) ==> old(state).is_closed,
        r matches Err(TryAcquireError::NoPermits) ==> n > old(state).permits.free() || n > 0 && old(state).queue.next() is Some,
      { state.try_take(n) })
  }

  /// Not inlined, so that dropping a guard is small and is inlined: else the guard goes through memory.
  #[inline(never)]
  fn give_back(&self, grant: Grant) -> (r: Tracked<Option<Called>>)
    requires grant.id() == self.id(),
    ensures
      self.has_got_back(grant.n() as int),
      exists |before: State, after: State|
        #[trigger] self.state.has_changed(before, after) && served(before, after, grant.n() as int, called_by(r@)),
  {
    let ghost id = self.id();
    wake(self.state.with(|state: &mut State| -> (r: Option<Wakers>)
      requires old(state).inv(id),
      ensures final(state).inv(id) && moved(*old(state), *final(state), Move::Come(grant.n() as int, all_of(r))),
      { state.give_back(grant) }))
  }

  fn leave(&self, waiter: u64) -> (r: Tracked<Option<Called>>)
    ensures exists |before: State, after: State|
        #[trigger] self.state.has_changed(before, after) && left(before, after, waiter, called_by(r@)),
  {
    let ghost id = self.id();
    let (wakers, _waker) = self.state.with(|state: &mut State| -> (r: (Option<Wakers>, Option<Waker>))
      requires old(state).inv(id),
      ensures final(state).inv(id) && moved(*old(state), *final(state), Move::Leave(waiter, all_of(r.0))),
      { state.leave(waiter) });
    wake(wakers)
  }

  fn forget(&self, grant: Grant)
    requires grant.id() == self.id(),
    ensures self.has_looked(),
  {
    let ghost id = self.id();
    self.state.with(|state: &mut State| -> (r: ())
      requires old(state).inv(id),
      ensures final(state).inv(id) && moved(*old(state), *final(state), Move::Look),
      { state.permits.forget_held(grant) })
  }

  /// Not for a mutex's semaphore, which nobody else can reach.
  fn try_add(&self, n: usize) -> (r: Result<Tracked<Option<Called>>, ()>)
    requires self.id().limit is None,
    ensures
      r matches Ok(called) ==> exists |before: State, after: State|
        #[trigger] self.state.has_changed(before, after) && served(before, after, n as int, called_by(called@)),
      r is Err ==> self.has_refused_to_add(n as int),
  {
    let ghost id = self.id();
    let wakers = self.state.with(|state: &mut State| -> (r: Result<Option<Wakers>, ()>)
      requires old(state).inv(id),
      ensures
        final(state).inv(id),
        moved(*old(state), *final(state), if let Ok(wakers) = r { Move::Come(n as int, all_of(wakers)) } else { Move::Look }),
        r is Err ==> old(state).permits.free() + n > MAX_PERMITS,
      { state.add(n) })?;
    Ok(wake(wakers))
  }

  /// Takes away up to `n` free permits. Says how many.
  pub fn forget_permits(&self, n: usize) -> usize {
    let ghost id = self.id();
    self.state.with(|state: &mut State| -> (r: usize)
      requires old(state).inv(id),
      ensures final(state).inv(id) && moved(*old(state), *final(state), Move::Forget),
      { state.permits.forget_free(n as u64) as usize })
  }

  pub fn available_permits(&self) -> usize
    ensures self.has_looked(),
  {
    let ghost id = self.id();
    self.state.with(|state: &mut State| -> (r: usize)
      requires old(state).inv(id),
      ensures final(state).inv(id) && moved(*old(state), *final(state), Move::Look),
      { state.permits.free() as usize })
  }

  fn send_away(&self) -> (r: Tracked<Called>)
    ensures exists |before: State, after: State|
        #[trigger] self.state.has_changed(before, after) && closed(before, after, r@.wakers()),
  {
    let ghost id = self.id();
    self.state.with(|state: &mut State| -> (r: Wakers)
      requires old(state).inv(id),
      ensures final(state).inv(id) && moved(*old(state), *final(state), Move::Close(r.all())),
      { state.close() }).wake()
  }

  pub fn is_closed(&self) -> bool
    ensures self.has_looked(),
  {
    let ghost id = self.id();
    self.state.with(|state: &mut State| -> (r: bool)
      requires old(state).inv(id),
      ensures final(state).inv(id) && moved(*old(state), *final(state), Move::Look),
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

  pub fn close(&self) {
    let _ = self.send_away();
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
  /// It asks for `n` permits, and is not in the line.
  pub(crate) closed spec fn is_new(self, owner: S, n: u32) -> bool {
    self.owner == Some(owner) && self.n == n && self.waits is None
  }

  pub(crate) fn new(owner: S, n: u32) -> (r: Self)
    ensures r.is_new(owner, n),
  {
    Acquire { owner: Some(owner), n, waits: None }
  }

  /// Must not be done. `None` as `Step::UsedUp`.
  #[inline(always)]
  fn step(&mut self, waker: &Waker) -> (r: Option<Poll<Result<Permit<S>, AcquireError>>>)
    ensures
      r matches Some(Poll::Ready(Ok(permit))) ==> permit.n() == old(self).n,
      // It keeps its ID, and tells what the poll came to.
      r is None ==> *final(self) == *old(self) && old(self).owner is Some && exists |semaphore: Semaphore|
        semaphore.id() == old(self).owner.unwrap().permits_id() && #[trigger] semaphore.may_say(old(self).waits, old(self).n, Step::UsedUp),
      r matches Some(Poll::Pending) ==> {
        &&& final(self).owner == old(self).owner && final(self).owner is Some && final(self).n == old(self).n && final(self).waits is Some
        &&& exists |semaphore: Semaphore| semaphore.id() == final(self).owner.unwrap().permits_id()
          && #[trigger] semaphore.may_say(old(self).waits, old(self).n, Step::Waits(final(self).waits.unwrap()))
      },
      r matches Some(Poll::Ready(Ok(permit))) ==> old(self).owner == Some(permit.owner) && exists |semaphore: Semaphore|
        semaphore.id() == permit.owner.permits_id() && #[trigger] semaphore.may_say(old(self).waits, old(self).n, Step::Has(permit.grant)),
      r matches Some(Poll::Ready(Err(_))) ==> old(self).owner matches Some(owner) ==> exists |semaphore: Semaphore|
        semaphore.id() == owner.permits_id() && #[trigger] semaphore.may_say(old(self).waits, old(self).n, Step::Closed),
  {
    let step = match &self.owner {
      Some(owner) => owner.semaphore().poll(self.waits, self.n, waker),
      None => return Some(Poll::Ready(Err(AcquireError(())))),
    };
    match step {
      Step::Waits(id) => {
        assert(exists |semaphore: Semaphore| semaphore.id() == self.owner.unwrap().permits_id()
          && #[trigger] semaphore.may_say(self.waits, self.n, Step::Waits(id)));
        self.waits = Some(id);
        assert(self.waits.unwrap() == id);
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

  pub closed spec fn semaphore_id(self) -> PermitsId {
    self.owner.permits_id()
  }

  pub(crate) fn try_new(owner: S, n: u32) -> (r: Result<Self, TryAcquireError>)
    ensures
      r matches Ok(permit) ==> permit.n() == n,
      r matches Err(error) ==> exists |semaphore: Semaphore|
        semaphore.id() == owner.permits_id() && #[trigger] semaphore.has_refused(n, error),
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
  fn give_back(&mut self)
    ensures old(self).grant.n() > 0 ==> exists |semaphore: Semaphore|
      semaphore.id() == old(self).owner.permits_id() && #[trigger] semaphore.has_got_back(old(self).grant.n() as int),
  {
    let grant = self.take_all();
    if grant.n() > 0 {
      self.owner.semaphore().give_back(grant);
    }
  }

  /// The semaphore has fewer permits from now on.
  pub fn forget(mut self)
    ensures exists |semaphore: Semaphore| semaphore.id() == self.semaphore_id() && #[trigger] semaphore.has_looked(),
  {
    let grant = self.take_all();
    self.owner.semaphore().forget(grant);
  }

  fn join(&mut self, grant: Grant) -> (r: Result<(), Grant>)
    requires grant.id() == old(self).owner.permits_id(),
    ensures
      final(self).owner == old(self).owner,
      r is Ok ==> final(self).n() == old(self).n() + grant.n(),
      r matches Err(back) ==> back == grant && final(self).n() == old(self).n(),
    opens_invariants none
    no_unwind
  {
    proof { use_type_invariant(&*self); }
    self.grant.merge(grant)
  }

  /// What is too much goes back. Not proven where the error is the first one: Verus does not check that the semaphores differ then, nor that
  /// `other` is dropped.
  fn try_merge(&mut self, mut other: Self) -> (r: Result<(), &'static str>)
    ensures
      final(self).owner == old(self).owner,
      final(self).n() == old(self).n() + if r is Ok { other.n() as int } else { 0 },
      r matches Err(error) ==> error@ == "merging permits from different semaphore instances"@ || exists |semaphore: Semaphore|
        semaphore.id() == old(self).owner.permits_id() && #[trigger] semaphore.has_got_back(other.n() as int),
  {
    if !self.owner.semaphore().is_same(other.owner.semaphore()) {
      return Err("merging permits from different semaphore instances");
    }
    let ghost n = other.n();
    let grant = other.take_all();
    match self.join(grant) {
      Ok(()) => Ok(()),
      Err(grant) => {
        self.owner.semaphore().give_back(grant);
        assert(exists |semaphore: Semaphore| semaphore.id() == self.owner.permits_id() && #[trigger] semaphore.has_got_back(n as int));
        Err("too many permits")
      }
    }
  }

  fn split_grant(&mut self, n: u32) -> (r: Option<Grant>)
    ensures
      final(self).owner == old(self).owner,
      r matches Some(grant) ==> grant.id() == old(self).owner.permits_id() && grant.n() == n && final(self).n() == old(self).n() - n,
      r is None ==> n > old(self).n() && final(self).n() == old(self).n(),
    opens_invariants none
    no_unwind
  {
    proof { use_type_invariant(&*self); }
    self.grant.split(n)
  }

  /// `None` if it has fewer than `n`.
  pub fn split(&mut self, n: usize) -> (r: Option<Self>)
  where
    S: Clone,
    ensures
      r matches Some(part) ==> part.n() == n && final(self).n() == old(self).n() - n,
      r is None ==> n > old(self).n() && final(self).n() == old(self).n(),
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

#[cfg(verus_keep_ghost)]
#[path = "served.rs"]
mod served;
#[cfg(verus_keep_ghost)]
use served::{moved, took, Move};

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
