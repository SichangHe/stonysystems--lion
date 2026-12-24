//! Who waits, for all of `sync`. `Queue`, for many waiters, is verified. `Single`, for one, is plain
//! Rust beside the verified `WaiterKernel`.

use crate::sync::waiter::kernel::{WaitAction, WaiterKernel};
use crate::sync::channel_kernel::ChannelKernel;
#[cfg(verus_keep_ghost)]
use crate::sync::channel_kernel::ch_wf;
use lion_executor::contain;
use std::collections::VecDeque;
use std::panic::{catch_unwind, resume_unwind, AssertUnwindSafe};
use std::task::Waker;
use vstd::prelude::*;

/// After 2^64 waits in one queue, which would take 580 years at one per ns.
pub(crate) const USED_UP: &str = "no more IDs for waiters";

verus! {

/// Where what waiters wait for comes from.
pub(crate) trait Gives<G>: Sized {
  /// Does not change.
  type Id;

  spec fn source(self) -> Self::Id;

  spec fn is_whole(self) -> bool;

  /// What it can give for `n` permits.
  spec fn gives(self) -> spec_fn(u64, G) -> bool;

  /// How many permits it has left, if it counts them.
  spec fn n_left(self) -> Option<int>;

  /// What `give` does to it: takes exactly `n` permits, or changes nothing if there are fewer.
  spec fn gave(self, after: Self, n: u64, is_given: bool) -> bool;

  /// `n` permits, or none if there are fewer.
  fn give(&mut self, n: u64) -> (r: Option<G>)
    requires old(self).is_whole(),
    ensures
      final(self).is_whole(),
      final(self).source() == old(self).source() && final(self).gives() == old(self).gives(),
      r matches Some(given) ==> old(self).gives()(n, given),
      final(self).n_left() == if r is Some { less(old(self).n_left(), n) } else { old(self).n_left() },
      old(self).gave(*final(self), n, r is Some),
      r is None ==> *final(self) == *old(self),
  ;
}

pub(crate) open spec fn less(n_left: Option<int>, n: u64) -> Option<int> {
  match n_left { Some(n_left) => Some(n_left - n), None => None }
}

/// For a queue without data.
pub(crate) const fn any_unit() -> (r: Ghost<spec_fn(u64, ()) -> bool>)
  ensures forall |n: u64, unit: ()| #[trigger] r@(n, unit),
{
  Ghost(|n: u64, unit: ()| true)
}

/// Reserves places in a channel.
impl Gives<()> for ChannelKernel {
  type Id = ();

  open spec fn source(self) {
    ()
  }

  open spec fn is_whole(self) -> bool {
    ch_wf(self)
  }

  open spec fn gives(self) -> spec_fn(u64, ()) -> bool {
    |n: u64, unit: ()| true
  }

  open spec fn n_left(self) -> Option<int> {
    Some(self.capacity - self.buffered - self.reserved)
  }

  open spec fn gave(self, after: Self, n: u64, is_given: bool) -> bool {
    &&& is_given == (self.buffered + self.reserved + n <= self.capacity)
    &&& after.reserved == self.reserved + if is_given { n as int } else { 0 }
    &&& after.buffered == self.buffered && after.capacity == self.capacity
  }

  #[inline(always)]
  fn give(&mut self, n: u64) -> Option<()> {
    if self.reserve(n) { Some(()) } else { None }
  }
}

pub(crate) enum Look<G> {
  /// `None` if it was sent away.
  Ready(Option<G>),
  Pending,
  /// It needs a clone of the waker, which must be made without the lock.
  NeedsWaker,
}

pub(crate) enum Turn<G> {
  Waits(Waker),
  /// With what it got, until it looks.
  Served(G),
}

pub(crate) struct Waiter<G> {
  pub(crate) id: u64,
  /// How many permits it waits for.
  pub(crate) n: u64,
  pub(crate) turn: Turn<G>,
}

/// `waiter` has the ID `id` and is at `i` in `line`.
pub(crate) open spec fn is_at<G>(line: Seq<Waiter<G>>, i: int, id: u64) -> bool {
  0 <= i < line.len() && line[i].id == id
}

pub(crate) open spec fn is_in<G>(line: Seq<Waiter<G>>, id: u64) -> bool {
  exists |i: int| #[trigger] is_at(line, i, id)
}

/// The one at `i` is the next to be served.
pub(crate) open spec fn is_first<G>(line: Seq<Waiter<G>>, i: int) -> bool {
  &&& 0 <= i < line.len() && line[i].turn is Waits
  &&& forall |j: int| 0 <= j < i ==> !(#[trigger] line[j].turn is Waits)
}

/// Nobody waits for what `source` has: either nobody waits, or it has too little for the `next`.
pub(crate) open spec fn none_missed<G, S: Gives<G>>(next: Option<u64>, source: S) -> bool {
  next matches Some(n) ==> source.gave(source, n, false)
}

/// Who got its turn between `before` and `after` has its waker in `wakers`, and nobody before it still waits. Nothing else changed.
pub(crate) open spec fn woken<G>(before: Seq<Waiter<G>>, after: Seq<Waiter<G>>, wakers: Seq<Waker>) -> bool {
  &&& after.len() == before.len()
  &&& forall |i: int, j: int| 0 <= i < j < before.len() && before[j].turn is Waits && (#[trigger] after[j]).turn is Served
        ==> (#[trigger] after[i]).turn is Served
  &&& forall |i: int| 0 <= i < before.len() ==> {
    let (old, new) = (before[i], #[trigger] after[i]);
    &&& new.id == old.id && new.n == old.n
    &&& new.turn == old.turn || new.turn is Served && old.turn is Waits && wakers.contains(old.turn->Waits_0)
  }
}

/// How many permits those have who were served, but did not look.
pub(crate) open spec fn n_unseen<G>(line: Seq<Waiter<G>>) -> int
  decreases line.len(),
{
  if line.len() == 0 { 0 } else { n_unseen(line.drop_last()) + n_unseen_of(line.last()) }
}

pub(crate) open spec fn n_unseen_of<G>(waiter: Waiter<G>) -> int {
  if waiter.turn is Served { waiter.n as int } else { 0 }
}

/// The permits that nobody has who looked: those left, and those of `n_unseen`.
pub(crate) open spec fn stock<G>(n_left: Option<int>, line: Seq<Waiter<G>>) -> Option<int> {
  match n_left { Some(n_left) => Some(n_left + n_unseen(line)), None => None }
}

pub(crate) proof fn lemma_unseen_update<G>(line: Seq<Waiter<G>>, i: int, waiter: Waiter<G>)
  requires 0 <= i < line.len(),
  ensures n_unseen(line.update(i, waiter)) == n_unseen(line) - n_unseen_of(line[i]) + n_unseen_of(waiter),
  decreases line.len(),
{
  let after = line.update(i, waiter);
  if i == line.len() - 1 {
    assert(after.drop_last() =~= line.drop_last());
  } else {
    lemma_unseen_update(line.drop_last(), i, waiter);
    assert(after.drop_last() =~= line.drop_last().update(i, waiter));
  }
}

pub(crate) proof fn lemma_unseen_remove<G>(line: Seq<Waiter<G>>, i: int)
  requires 0 <= i < line.len(),
  ensures n_unseen(line.remove(i)) == n_unseen(line) - n_unseen_of(line[i]) && n_unseen(line) >= n_unseen_of(line[i]) >= 0,
  decreases line.len(),
{
  lemma_unseen_positive(line.drop_last());
  if i == line.len() - 1 {
    assert(line.remove(i) =~= line.drop_last());
  } else {
    lemma_unseen_remove(line.drop_last(), i);
    assert(line.remove(i).drop_last() =~= line.drop_last().remove(i));
  }
}

pub(crate) proof fn lemma_unseen_positive<G>(line: Seq<Waiter<G>>)
  ensures n_unseen(line) >= 0,
  decreases line.len(),
{
  if line.len() > 0 { lemma_unseen_positive(line.drop_last()); }
}

pub(crate) proof fn lemma_unseen_push<G>(line: Seq<Waiter<G>>, waiter: Waiter<G>)
  ensures n_unseen(line.push(waiter)) == n_unseen(line) + n_unseen_of(waiter),
{
  assert(line.push(waiter).drop_last() =~= line);
}

proof fn lemma_woken<G>(before: Seq<Waiter<G>>, line: Seq<Waiter<G>>, wakers: Seq<Waker>, i: int, served: Waiter<G>)
  requires
    woken(before, line, wakers) && is_first(line, i),
    served.turn is Served && served.id == line[i].id && served.n == line[i].n,
  ensures woken(before, line.update(i, served), wakers.push(line[i].turn->Waits_0)),
{
  let wakers2 = wakers.push(line[i].turn->Waits_0);
  assert(wakers2[wakers.len() as int] == line[i].turn->Waits_0);
  assert forall |waker: Waker| wakers.contains(waker) implies wakers2.contains(waker) by {
    assert(wakers2[wakers.index_of(waker)] == waker);
  }
}

spec fn is_increasing<G>(line: Seq<Waiter<G>>) -> bool {
  forall |i: int, j: int| 0 <= i < j < line.len() ==> #[trigger] line[i].id < #[trigger] line[j].id
}

/// First come, first served. Proven: whoever waits is found by its ID; who is served is the first
/// that waits, gets what was given for its number of permits, and its waker is handed out.
#[verifier::reject_recursive_types(G)]
pub(crate) struct Queue<G> {
  /// By `id`. Also the ones that have not seen yet that they were served.
  waiters: VecDeque<Waiter<G>>,
  /// Where the first one is that waits, or the length if nobody does.
  first: usize,
  /// See `store_permit`.
  has_permit: bool,
  next_id: u64,
  gives: Ghost<spec_fn(u64, G) -> bool>,
}

/// Verus knows no code of `Waker`. Runs the user's code.
#[verifier::external_body]
#[inline(always)]
pub(crate) fn clone_waker(waker: &Waker) -> Waker {
  waker.clone()
}

/// Runs no code of the user.
#[verifier::external_body]
#[inline(always)]
fn will_wake(stored: &Waker, waker: &Waker) -> bool {
  stored.will_wake(waker)
}

fn position<G>(waiters: &VecDeque<Waiter<G>>, id: u64) -> (r: Option<usize>)
  requires is_increasing(waiters@),
  ensures
    r matches Some(position) ==> is_at(waiters@, position as int, id),
    r is None ==> !is_in(waiters@, id),
{
  let mut start = 0;
  let mut end = waiters.len();
  while start < end
    invariant
      start <= end <= waiters@.len() && is_increasing(waiters@),
      forall |i: int| 0 <= i < start ==> #[trigger] waiters@[i].id < id,
      forall |i: int| end <= i < waiters@.len() ==> #[trigger] waiters@[i].id > id,
    decreases end - start,
  {
    let middle = start + (end - start) / 2;
    let found = waiters[middle].id;
    if found == id {
      return Some(middle);
    }
    if found < id {
      start = middle + 1;
    } else {
      end = middle;
    }
  }
  None
}

impl<G> Queue<G> {
  pub(crate) closed spec fn wf(self) -> bool {
    &&& self.is_sound()
    &&& self.first < self.waiters@.len() ==> self.waiters@[self.first as int].turn is Waits
  }

  /// `wf`, but `first` may be one who was served.
  spec fn is_sound(self) -> bool {
    &&& is_increasing(self.waiters@)
    &&& forall |i: int| 0 <= i < self.waiters@.len() ==> (#[trigger] self.waiters@[i]).id < self.next_id
    &&& self.first <= self.waiters@.len()
    &&& forall |i: int| 0 <= i < self.first ==> #[trigger] self.waiters@[i].turn is Served
    &&& forall |i: int| 0 <= i < self.waiters@.len() ==>
          (#[trigger] self.waiters@[i].turn matches Turn::Served(given) ==> self.gives@(self.waiters@[i].n, given))
  }

  /// All that wait or did not look yet.
  pub(crate) closed spec fn line(self) -> Seq<Waiter<G>> {
    self.waiters@
  }

  pub(crate) closed spec fn gives(self) -> spec_fn(u64, G) -> bool {
    self.gives@
  }

  /// Whether `store_permit` left one.
  pub(crate) closed spec fn has_permit(self) -> bool {
    self.has_permit
  }

  /// How many permits the first one that waits asked for.
  pub(crate) closed spec fn next(self) -> Option<u64> {
    if self.first < self.waiters@.len() { Some(self.waiters@[self.first as int].n) } else { None }
  }

  /// How many there are from the first that waits.
  pub(crate) closed spec fn n_unserved(self) -> nat {
    (self.waiters@.len() - self.first) as nat
  }

  /// The ID that the next one in the line gets. Only `park` changes it, so no ID is given twice.
  pub(crate) closed spec fn next_id(self) -> u64 {
    self.next_id
  }

  /// Whether there are no more IDs.
  pub(crate) open spec fn is_used_up(self) -> bool {
    self.next_id() == u64::MAX
  }

  pub(crate) proof fn lemma_distinct(self)
    requires self.wf(),
    ensures forall |i: int, j: int| 0 <= i < j < self.line().len() ==> #[trigger] self.line()[i].id != #[trigger] self.line()[j].id,
  {
  }

  /// Who was served got what was given for its number.
  pub(crate) proof fn lemma_got(self, i: int)
    requires self.wf() && 0 <= i < self.line().len(),
    ensures self.line()[i].turn matches Turn::Served(given) ==> self.gives()(self.line()[i].n, given),
  {
  }

  /// `next` is about the first that waits.
  pub(crate) proof fn lemma_next(self)
    requires self.wf(),
    ensures
      self.next() matches Some(n) ==> exists |i: int| #[trigger] is_first(self.line(), i) && self.line()[i].n == n,
      self.next() is None ==> forall |i: int| 0 <= i < self.line().len() ==> !(#[trigger] self.line()[i].turn is Waits),
  {
    if self.first < self.waiters@.len() {
      assert(is_first(self.line(), self.first as int));
    }
  }

  pub(crate) const fn new(gives: Ghost<spec_fn(u64, G) -> bool>) -> (r: Self)
    ensures r.wf() && r.gives() == gives@ && !r.has_permit() && r.next() is None && r.line().len() == 0 && r.next_id() == 0,
  {
    Queue { waiters: VecDeque::new(), first: 0, has_permit: false, next_id: 0, gives }
  }

  #[inline]
  pub(crate) fn is_empty(&self) -> (r: bool)
    requires self.wf(),
    ensures
      r == (self.next() is None),
      r ==> forall |i: int| 0 <= i < self.line().len() ==> !(#[trigger] self.line()[i].turn is Waits),
  {
    self.first == self.waiters.len()
  }

  /// Gives the waiter's ID. If all are used up, gives `waker` back, to be dropped without the lock.
  pub(crate) fn park(&mut self, n: u64, waker: Waker) -> (r: Result<u64, Waker>)
    requires old(self).wf() && !old(self).has_permit(),
    ensures
      final(self).wf() && final(self).gives() == old(self).gives() && !final(self).has_permit(),
      r is Err <==> old(self).is_used_up(),
      r matches Err(back) ==> back == waker && *final(self) == *old(self),
      r matches Ok(id) ==> {
        &&& id == old(self).next_id() && final(self).next_id() == id + 1
        &&& !is_in(old(self).line(), id)
        &&& final(self).line() == old(self).line().push(Waiter { id, n, turn: Turn::Waits(waker) })
        &&& final(self).next() == if old(self).next() is Some { old(self).next() } else { Some(n) }
      },
  {
    let id = self.next_id;
    if id == u64::MAX {
      return Err(waker);
    }
    self.next_id = id + 1;
    self.waiters.push_back(Waiter { id, n, turn: Turn::Waits(waker) });
    Ok(id)
  }

  /// Once ready, the waiter is gone. `own` is a clone of `waker`, if there is one yet; what is in it
  /// after must be dropped without the lock.
  pub(crate) fn poll(&mut self, id: u64, waker: &Waker, own: &mut Option<Waker>) -> (r: Look<G>)
    requires old(self).wf(),
    ensures
      final(self).wf() && final(self).gives() == old(self).gives() && final(self).next_id() == old(self).next_id(),
      final(self).has_permit() == old(self).has_permit() && final(self).next() == old(self).next(),
      match r {
        Look::Ready(None) => !is_in(old(self).line(), id) && final(self).line() == old(self).line(),
        Look::Ready(Some(given)) => exists |i: int| {
          &&& #[trigger] is_at(old(self).line(), i, id) && old(self).line()[i].turn == Turn::Served(given)
          &&& old(self).gives()(old(self).line()[i].n, given)
          &&& final(self).line() == old(self).line().remove(i)
        },
        Look::Pending => exists |i: int| {
          let old_waiter = old(self).line()[i];
          &&& #[trigger] is_at(old(self).line(), i, id) && old_waiter.turn is Waits
          &&& final(self).line() == old(self).line() && *final(own) == *old(own)
            || *old(own) is Some && final(self).line() == old(self).line().update(i, Waiter {
              id, n: old_waiter.n, turn: Turn::Waits((*old(own)).unwrap()) })
              && *final(own) == Some(old_waiter.turn->Waits_0)
        },
        Look::NeedsWaker => final(self).line() == old(self).line()
          && exists |i: int| #[trigger] is_at(old(self).line(), i, id) && old(self).line()[i].turn is Waits,
      },
      (*old(own)) is Some ==> !(r is NeedsWaker),
      !(r is Pending) ==> *final(own) == *old(own),
  {
    let Some(position) = position(&self.waiters, id) else {
      return Look::Ready(None);
    };
    assert(is_at(old(self).line(), position as int, id));
    if let Turn::Waits(stored) = &mut self.waiters[position].turn {
      if !will_wake(stored, waker) {
        let Some(own) = own else {
          return Look::NeedsWaker;
        };
        std::mem::swap(stored, own);
      }
      return Look::Pending;
    }
    assert(self.waiters@ =~= old(self).waiters@);
    if position < self.first {
      self.first -= 1;
    }
    match self.waiters.remove(position) {
      Some(Waiter { turn: Turn::Served(given), .. }) => Look::Ready(Some(given)),
      _ => Look::Ready(None),
    }
  }

  /// For a waiter that no longer waits. Gives what it got but did not see, or its waker, to be
  /// dropped without the lock.
  pub(crate) fn leave(&mut self, id: u64) -> (r: (Option<G>, Option<Waker>))
    requires old(self).wf(),
    ensures
      final(self).wf() && final(self).gives() == old(self).gives() && final(self).next_id() == old(self).next_id(),
      final(self).has_permit() == old(self).has_permit(),
      is_in(old(self).line(), id) ==> exists |i: int| {
        &&& #[trigger] is_at(old(self).line(), i, id) && final(self).line() == old(self).line().remove(i)
        &&& match old(self).line()[i].turn {
          Turn::Waits(waker) => r == (None::<G>, Some(waker)),
          Turn::Served(given) => r == (Some(given), None::<Waker>) && old(self).gives()(old(self).line()[i].n, given),
        }
      },
      !is_in(old(self).line(), id) ==> r == (None::<G>, None::<Waker>) && final(self).line() == old(self).line(),
  {
    let Some(position) = position(&self.waiters, id) else {
      return (None, None);
    };
    assert(is_at(old(self).line(), position as int, id));
    if position < self.first {
      self.first -= 1;
    }
    let left = self.waiters.remove(position);
    self.skip_served();
    match left {
      Some(Waiter { turn: Turn::Served(given), .. }) => (Some(given), None),
      Some(Waiter { turn: Turn::Waits(waker), .. }) => (None, Some(waker)),
      None => (None, None),
    }
  }

  fn skip_served(&mut self)
    requires old(self).is_sound(),
    ensures
      final(self).wf(),
      *final(self) == (Queue { first: final(self).first, ..*old(self) }) && final(self).first >= old(self).first,
  {
    while self.first < self.waiters.len() && matches!(self.waiters[self.first].turn, Turn::Served(_))
      invariant self.is_sound() && *self == (Queue { first: self.first, ..*old(self) }) && self.first >= old(self).first,
      decreases self.waiters@.len() - self.first,
    {
      self.first += 1;
    }
  }

  /// The one at `position` gets `given`.
  fn served(&mut self, position: usize, given: G) -> (r: Option<Waker>)
    requires
      old(self).wf() && old(self).first <= position < old(self).waiters@.len(),
      old(self).waiters@[position as int].turn is Waits,
      old(self).gives@(old(self).waiters@[position as int].n, given),
    ensures
      final(self).wf() && final(self).gives == old(self).gives && final(self).has_permit == old(self).has_permit,
      final(self).next_id == old(self).next_id,
      r == Some(old(self).waiters@[position as int].turn->Waits_0),
      final(self).waiters@ == old(self).waiters@.update(position as int, Waiter {
        turn: Turn::Served(given), ..old(self).waiters@[position as int] }),
      final(self).first >= old(self).first && (position == old(self).first ==> final(self).first > position),
  {
    let mut turn = Turn::Served(given);
    std::mem::swap(&mut self.waiters[position].turn, &mut turn);
    self.skip_served();
    match turn {
      Turn::Waits(waker) => Some(waker),
      Turn::Served(_) => None,
    }
  }

  /// Serves the first one if `source` has what it waits for.
  pub(crate) fn serve<S: Gives<G>>(&mut self, source: &mut S) -> (r: Option<Waker>)
    requires old(self).wf() && old(source).is_whole() && old(source).gives() == old(self).gives(),
    ensures
      final(self).wf() && final(self).gives() == old(self).gives() && final(self).next_id() == old(self).next_id(),
      final(self).has_permit() == old(self).has_permit(),
      final(source).is_whole() && final(source).gives() == old(source).gives(),
      final(source).source() == old(source).source(),
      stock(final(source).n_left(), final(self).line()) == stock(old(source).n_left(), old(self).line()),
      r is None ==> *final(self) == *old(self) && none_missed(old(self).next(), *final(source)),
      r matches Some(waker) ==> {
        &&& final(self).n_unserved() < old(self).n_unserved()
        &&& exists |i: int, given: G| {
          let first = old(self).line()[i];
          &&& #[trigger] is_first(old(self).line(), i) && first.turn == Turn::<G>::Waits(waker)
          &&& old(self).next() == Some(first.n)
          &&& old(source).gave(*final(source), first.n, true) && #[trigger] old(self).gives()(old(self).line()[i].n, given)
          &&& final(self).line() == old(self).line().update(i, Waiter { turn: Turn::Served(given), ..first })
        }
      },
  {
    if self.is_empty() {
      return None;
    }
    assert(is_first(self.line(), self.first as int));
    let given = source.give(self.waiters[self.first].n)?;
    assert(old(self).gives()(old(self).line()[self.first as int].n, given));
    proof {
      let first = self.line()[self.first as int];
      lemma_unseen_update(self.line(), self.first as int, Waiter { turn: Turn::Served(given), ..first });
    }
    self.served(self.first, given)
  }

  /// Serves waiters until `source` has too little for one.
  #[inline(always)]
  pub(crate) fn serve_all<S: Gives<G>>(&mut self, source: &mut S) -> (r: Option<Wakers>)
    requires old(self).wf() && old(source).is_whole() && old(source).gives() == old(self).gives(),
    ensures
      final(self).wf() && final(self).gives() == old(self).gives() && final(self).next_id() == old(self).next_id(),
      final(self).has_permit() == old(self).has_permit(),
      final(source).is_whole() && final(source).gives() == old(source).gives(),
      final(source).source() == old(source).source(),
      none_missed(final(self).next(), *final(source)),
      stock(final(source).n_left(), final(self).line()) == stock(old(source).n_left(), old(self).line()),
      woken(old(self).line(), final(self).line(), if r is Some { r.unwrap().all() } else { Seq::empty() }),
  {
    if self.is_empty() { None } else { self.serve_waiting(source) }
  }

  #[cold]
  fn serve_waiting<S: Gives<G>>(&mut self, source: &mut S) -> (r: Option<Wakers>)
    requires old(self).wf() && old(source).is_whole() && old(source).gives() == old(self).gives(),
    ensures
      final(self).wf() && final(self).gives() == old(self).gives() && final(self).next_id() == old(self).next_id(),
      final(self).has_permit() == old(self).has_permit(),
      final(source).is_whole() && final(source).gives() == old(source).gives(),
      final(source).source() == old(source).source(),
      none_missed(final(self).next(), *final(source)),
      stock(final(source).n_left(), final(self).line()) == stock(old(source).n_left(), old(self).line()),
      woken(old(self).line(), final(self).line(), if r is Some { r.unwrap().all() } else { Seq::empty() }),
  {
    let first = self.serve(source)?;
    let mut rest = Vec::new();
    proof {
      let line = old(self).line();
      let i = choose |i: int| #[trigger] is_first(line, i) && line[i].turn == Turn::<G>::Waits(first)
        && self.line() == line.update(i, self.line()[i]) && self.line()[i].turn is Served
        && self.line()[i].id == line[i].id && self.line()[i].n == line[i].n;
      lemma_woken(line, line, Seq::empty(), i, self.line()[i]);
      assert(Seq::empty().push(first) =~= seq![first] + rest@);
    }
    loop
      invariant
        self.wf() && self.gives() == old(self).gives() && self.has_permit() == old(self).has_permit(),
        self.next_id() == old(self).next_id(),
        source.is_whole() && source.gives() == old(source).gives(),
        source.gives() == self.gives() && source.source() == old(source).source(),
        woken(old(self).line(), self.line(), seq![first] + rest@),
        stock(source.n_left(), self.line()) == stock(old(source).n_left(), old(self).line()),
      decreases self.n_unserved(),
    {
      let ghost (line, wakers) = (self.line(), seq![first] + rest@);
      let Some(waker) = self.serve(source) else {
        return Some(Wakers { first: Some(first), rest });
      };
      rest.push(waker);
      proof {
        let i = choose |i: int| #[trigger] is_first(line, i) && line[i].turn == Turn::<G>::Waits(waker)
          && self.line() == line.update(i, self.line()[i]) && self.line()[i].turn is Served
          && self.line()[i].id == line[i].id && self.line()[i].n == line[i].n;
        lemma_woken(old(self).line(), line, wakers, i, self.line()[i]);
        assert(wakers.push(waker) =~= seq![first] + rest@);
      }
    }
  }

  /// Serves the one that came last.
  pub(crate) fn serve_last(&mut self, given: G) -> (r: Option<Waker>)
    requires old(self).wf() && forall |n: u64| #[trigger] old(self).gives()(n, given),
    ensures
      final(self).wf() && final(self).gives() == old(self).gives() && final(self).next_id() == old(self).next_id(),
      final(self).has_permit() == old(self).has_permit(),
      r is None ==> final(self).line() == old(self).line() && old(self).next() is None,
      r matches Some(waker) ==> exists |i: int| {
        let last = old(self).line()[i];
        &&& 0 <= i < old(self).line().len() && #[trigger] old(self).line()[i].turn == Turn::<G>::Waits(waker)
        &&& forall |j: int| i < j < old(self).line().len() ==> !(#[trigger] old(self).line()[j].turn is Waits)
        &&& final(self).line() == old(self).line().update(i, Waiter { turn: Turn::Served(given), ..last })
      },
  {
    if self.is_empty() {
      return None;
    }
    let mut position = self.waiters.len() - 1;
    while matches!(self.waiters[position].turn, Turn::Served(_))
      invariant
        self.first <= position < self.waiters@.len() && self.waiters@[self.first as int].turn is Waits,
        forall |i: int| position < i < self.waiters@.len() ==> !(#[trigger] self.waiters@[i].turn is Waits),
      decreases position,
    {
      position -= 1;
    }
    assert(old(self).gives()(self.waiters@[position as int].n, given));
    assert(old(self).line()[position as int].turn is Waits);
    self.served(position, given)
  }

  /// All that wait now get nothing.
  pub(crate) fn send_away(&mut self) -> (r: Wakers)
    requires old(self).wf(),
    ensures
      final(self).wf() && final(self).gives() == old(self).gives() && final(self).next_id() == old(self).next_id(),
      final(self).has_permit() == old(self).has_permit(),
      final(self).next() is None,
      n_unseen(final(self).line()) == n_unseen(old(self).line()),
      forall |i: int| 0 <= i < final(self).line().len() ==>
        (#[trigger] final(self).line()[i]).turn is Served && old(self).line().contains(final(self).line()[i]),
      forall |i: int| 0 <= i < old(self).line().len() ==> match #[trigger] old(self).line()[i].turn {
        Turn::Waits(waker) => r.all().contains(waker),
        Turn::Served(_) => final(self).line().contains(old(self).line()[i]),
      },
  {
    let mut wakers = Wakers { first: None, rest: Vec::new() };
    while !self.is_empty()
      invariant
        wakers.first is None ==> wakers.rest@.len() == 0,
        n_unseen(self.line()) == n_unseen(old(self).line()),
        self.wf() && self.gives() == old(self).gives() && self.has_permit() == old(self).has_permit(),
        self.next_id() == old(self).next_id(),
        forall |i: int| 0 <= i < old(self).line().len() ==> self.line().contains(#[trigger] old(self).line()[i])
          || old(self).line()[i].turn is Waits && wakers.all().contains(old(self).line()[i].turn->Waits_0),
        forall |i: int| 0 <= i < self.line().len() ==> old(self).line().contains(#[trigger] self.line()[i]),
      decreases self.n_unserved(),
    {
      let ghost (line, first, before) = (self.waiters@, self.first as int, wakers.all());
      proof { lemma_unseen_remove(line, first); }
      if let Some(Waiter { turn: Turn::Waits(waker), .. }) = self.waiters.remove(self.first) {
        wakers.push(waker);
      }
      self.skip_served();
      proof {
        assert(wakers.all()[before.len() as int] == line[first].turn->Waits_0);
        assert forall |x: Waiter<G>| #[trigger] line.contains(x) && x != line[first] implies self.waiters@.contains(x) by {
          let i = line.index_of(x);
          assert(self.waiters@[if i > first { i - 1 } else { i }] == x);
        }
        assert forall |w: Waker| before.contains(w) implies wakers.all().contains(w) by {
          assert(wakers.all()[before.index_of(w)] == w);
        }
      }
    }
    wakers
  }

  /// For the next that comes, if nobody waits. At most one is kept.
  pub(crate) fn store_permit(&mut self)
    requires old(self).wf(),
    ensures
      final(self).wf() && final(self).gives() == old(self).gives() && final(self).line() == old(self).line(),
      final(self).next_id() == old(self).next_id(),
      final(self).has_permit() == (old(self).has_permit() || old(self).next() is None),
  {
    if self.is_empty() {
      self.has_permit = true;
    }
  }

  pub(crate) fn take_permit(&mut self) -> (r: bool)
    requires old(self).wf(),
    ensures
      final(self).wf() && final(self).gives() == old(self).gives() && final(self).line() == old(self).line(),
      final(self).next_id() == old(self).next_id(),
      r == old(self).has_permit() && !final(self).has_permit(),
  {
    let has_permit = self.has_permit;
    self.has_permit = false;
    has_permit
  }
}

/// To be woken after the lock is released, as a waker may run any code.
#[must_use]
pub(crate) struct Wakers {
  first: Option<Waker>,
  rest: Vec<Waker>,
}

impl Wakers {
  pub(crate) closed spec fn all(self) -> Seq<Waker> {
    (if self.first is Some { seq![self.first.unwrap()] } else { Seq::empty() }) + self.rest@
  }

  /// The first needs no memory of its own.
  fn push(&mut self, waker: Waker)
    requires old(self).first is None ==> old(self).rest@.len() == 0,
    ensures final(self).first is Some && final(self).all() == old(self).all().push(waker),
  {
    if self.first.is_none() {
      self.first = Some(waker);
    } else {
      self.rest.push(waker);
    }
    assert(self.all() =~= old(self).all().push(waker));
  }

  #[verifier::external_body]
  pub(crate) fn wake(self) -> (r: Tracked<Called>)
    ensures r@.wakers() == self.all(),
  {
    let mut wakers = WakeAll(self.first.into_iter().chain(self.rest));
    while let Some(waker) = wakers.0.next() {
      waker.wake();
    }
    Tracked::assume_new()
  }
}

/// Shows that these wakers were called. Only `Wakers::wake` makes one, and nothing outside this file can.
pub(crate) tracked struct Called {
  ghost wakers: Seq<Waker>,
}

impl Called {
  pub(crate) closed spec fn wakers(self) -> Seq<Waker> {
    self.wakers
  }
}

/// Those of `wakers`, if there are any.
pub(crate) open spec fn all_of(wakers: Option<Wakers>) -> Seq<Waker> {
  match wakers { Some(wakers) => wakers.all(), None => Seq::empty() }
}

pub(crate) open spec fn called_by(called: Option<Called>) -> Seq<Waker> {
  match called { Some(called) => called.wakers(), None => Seq::empty() }
}

}

/// If a waker panics, the others are woken before the panic goes on: they have left the queue, so nobody else would.
struct WakeAll<I: Iterator<Item = Waker>>(I);

impl<I: Iterator<Item = Waker>> Drop for WakeAll<I> {
  fn drop(&mut self) {
    for waker in &mut self.0 {
      contain(|| waker.wake());
    }
  }
}

/// Runs `then` also if `first` panics, before that panic goes on.
#[inline(always)]
pub(crate) fn both(first: impl FnOnce(), then: impl FnOnce()) {
  struct Then<F: FnOnce()>(Option<F>);

  impl<F: FnOnce()> Drop for Then<F> {
    #[inline(always)]
    fn drop(&mut self) {
      if let Some(then) = self.0.take() {
        contain(then);
      }
    }
  }

  let mut then = Then(Some(then));
  first();
  if let Some(then) = then.0.take() {
    then();
  }
}

/// One by one, as two panics at once would abort the process. The first goes on, unless there is one already.
pub(crate) fn drop_each<T>(values: impl IntoIterator<Item = T>) {
  let drop_one = |value| catch_unwind(AssertUnwindSafe(|| drop(value))).err();
  let mut panics = values.into_iter().filter_map(drop_one);
  let first = panics.next();
  // Dropping a panic could panic too.
  panics.for_each(std::mem::forget);
  if let Some(panic) = first {
    if std::thread::panicking() {
      std::mem::forget(panic);
    } else {
      resume_unwind(panic);
    }
  }
}

/// For the only receiver or sender of a channel.
pub(crate) struct Single {
  kernel: WaiterKernel,
  /// Set while it waits.
  waker: Option<Waker>,
}

impl Single {
  pub(crate) const fn new() -> Self {
    Single { kernel: WaiterKernel::new(), waker: None }
  }

  /// `own` as in `Queue::poll`. `false` if it needs one.
  #[inline]
  #[must_use]
  pub(crate) fn park(&mut self, waker: &Waker, own: &mut Option<Waker>) -> bool {
    if self.waker.as_ref().is_some_and(|stored| stored.will_wake(waker)) {
      return true;
    }
    if own.is_none() {
      return false;
    }
    if self.waker.is_none() {
      let action = self.kernel.wait_step(0);
      debug_assert!(matches!(action, WaitAction::Park(_)));
    }
    std::mem::swap(&mut self.waker, own);
    true
  }

  /// To be woken after the lock is released.
  #[inline]
  #[must_use]
  pub(crate) fn unpark(&mut self) -> Option<Waker> {
    let waker = self.waker.take()?;
    let _ = self.kernel.signal_step(0);
    Some(waker)
  }
}
