//! Who waits, for all of `sync`. The verified `WaiterKernel` decides whose turn it is; this
//! keeps the wakers.

use crate::sync::waiter::kernel::{SignalAction, WaitAction, WaiterKernel};
use crate::sync::channel_kernel::ChannelKernel;
#[cfg(verus_keep_ghost)]
use crate::sync::{channel_kernel::ch_wf, waiter::kernel::well_formed};
use std::collections::VecDeque;
use std::task::Waker;
use vstd::prelude::*;

verus! {

/// Where what waiters wait for comes from.
pub(crate) trait Gives<G>: Sized {
  /// Does not change.
  type Id;

  spec fn source(self) -> Self::Id;

  spec fn is_whole(self) -> bool;

  /// What it can give for `n` permits.
  spec fn gives(self) -> spec_fn(u64, G) -> bool;

  /// What `give` does to it: takes exactly `n` permits, or changes nothing if there are fewer.
  spec fn gave(self, after: Self, n: u64, is_given: bool) -> bool;

  /// `n` permits, or none if there are fewer.
  fn give(&mut self, n: u64) -> (r: Option<G>)
    requires old(self).is_whole(),
    ensures
      final(self).is_whole(),
      final(self).source() == old(self).source() && final(self).gives() == old(self).gives(),
      r matches Some(given) ==> old(self).gives()(n, given),
      old(self).gave(*final(self), n, r is Some),
  ;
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

enum Turn<G> {
  Waits(Waker),
  /// With what it got, until it looks.
  Served(G),
}

struct Waiter<G> {
  id: u64,
  /// How many permits it waits for.
  n: u64,
  turn: Turn<G>,
}

/// Not proven: for the number that the waiter with `given` asked for.
pub(crate) open spec fn gives_for_some<G>(gives: spec_fn(u64, G) -> bool, given: G) -> bool {
  exists |n: u64| #[trigger] gives(n, given)
}

/// First come, first served. Proven: a waiter gets only what was given to this queue, so that a
/// `Grant` stays with its semaphore; not proven: that it gets its own.
#[verifier::reject_recursive_types(G)]
pub(crate) struct Queue<G> {
  /// The waiters that have nothing yet.
  kernel: WaiterKernel,
  /// By `id`. Also the ones that have not seen yet that they were served.
  waiters: VecDeque<Waiter<G>>,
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

/// vstd has no spec for the search. That it finds the right one is not claimed.
#[verifier::external_body]
#[inline]
fn position<G>(waiters: &VecDeque<Waiter<G>>, id: u64) -> (r: Option<usize>)
  ensures r matches Some(position) ==> position < waiters@.len(),
{
  waiters.binary_search_by_key(&id, |waiter| waiter.id).ok()
}

impl<G> Queue<G> {
  pub(crate) closed spec fn wf(self) -> bool {
    &&& well_formed(self.kernel)
    &&& self.kernel.permit <= 1
    &&& forall |i: int| 0 <= i < self.waiters@.len() ==>
          (#[trigger] self.waiters@[i].turn matches Turn::Served(given) ==> gives_for_some(self.gives@, given))
  }

  pub(crate) closed spec fn gives(self) -> spec_fn(u64, G) -> bool {
    self.gives@
  }

  /// Whether `store_permit` left one.
  pub(crate) closed spec fn has_permit(self) -> bool {
    self.kernel.permit > 0
  }

  pub(crate) closed spec fn n_waiting(self) -> nat {
    self.kernel.queue@.len()
  }

  pub(crate) const fn new(gives: Ghost<spec_fn(u64, G) -> bool>) -> (r: Self)
    ensures r.wf() && r.gives() == gives@ && !r.has_permit() && r.n_waiting() == 0,
  {
    Queue { kernel: WaiterKernel::new(), waiters: VecDeque::new(), next_id: 0, gives }
  }

  #[inline]
  pub(crate) fn is_empty(&self) -> (r: bool)
    ensures r == (self.n_waiting() == 0),
  {
    self.kernel.queue.len() == 0
  }

  /// Gives the waiter's ID.
  pub(crate) fn park(&mut self, n: u64, waker: Waker) -> u64
    requires old(self).wf() && !old(self).has_permit(),
    ensures
      final(self).wf() && final(self).gives() == old(self).gives() && !final(self).has_permit(),
      final(self).n_waiting() == old(self).n_waiting() + 1,
  {
    let id = self.next_id;
    self.next_id = id.wrapping_add(1);
    let _ = self.kernel.wait_step(id);
    self.waiters.push_back(Waiter { id, n, turn: Turn::Waits(waker) });
    id
  }

  /// Once ready, the waiter is gone. `own` is a clone of `waker`, if there is one yet; what is in it
  /// after must be dropped without the lock.
  pub(crate) fn poll(&mut self, id: u64, waker: &Waker, own: &mut Option<Waker>) -> (r: Look<G>)
    requires old(self).wf(),
    ensures
      final(self).wf() && final(self).gives() == old(self).gives(),
      final(self).has_permit() == old(self).has_permit(),
      r matches Look::Ready(Some(given)) ==> gives_for_some(old(self).gives(), given),
      (*old(own)) is Some ==> !(r is NeedsWaker),
  {
    let Some(position) = position(&self.waiters, id) else {
      return Look::Ready(None);
    };
    if let Turn::Waits(stored) = &mut self.waiters[position].turn {
      if !will_wake(stored, waker) {
        let Some(own) = own else {
          return Look::NeedsWaker;
        };
        std::mem::swap(stored, own);
      }
      return Look::Pending;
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
      final(self).wf() && final(self).gives() == old(self).gives(),
      final(self).has_permit() == old(self).has_permit(),
      r.0 matches Some(given) ==> gives_for_some(old(self).gives(), given),
  {
    let Some(position) = position(&self.waiters, id) else {
      return (None, None);
    };
    match self.waiters.remove(position) {
      Some(Waiter { turn: Turn::Served(given), .. }) => (Some(given), None),
      Some(Waiter { turn: Turn::Waits(waker), .. }) => {
        self.kernel.remove_step(id);
        (None, Some(waker))
      }
      None => (None, None),
    }
  }

  fn served(&mut self, id: u64, given: G) -> Option<Waker>
    requires old(self).wf() && gives_for_some(old(self).gives(), given),
    ensures
      final(self).wf() && final(self).gives() == old(self).gives(),
      final(self).has_permit() == old(self).has_permit(),
      final(self).n_waiting() == old(self).n_waiting(),
  {
    let position = position(&self.waiters, id)?;
    let mut turn = Turn::Served(given);
    std::mem::swap(&mut self.waiters[position].turn, &mut turn);
    match turn {
      Turn::Waits(waker) => Some(waker),
      Turn::Served(_) => None,
    }
  }

  /// Serves the first one if `source` has what it waits for.
  pub(crate) fn serve<S: Gives<G>>(&mut self, source: &mut S) -> (r: Option<Waker>)
    requires old(self).wf() && old(source).is_whole() && old(source).gives() == old(self).gives(),
    ensures
      final(self).wf() && final(self).gives() == old(self).gives(),
      final(source).is_whole() && final(source).gives() == old(source).gives(),
      final(source).source() == old(source).source(),
      final(self).has_permit() == old(self).has_permit(),
      r is Some ==> final(self).n_waiting() < old(self).n_waiting(),
  {
    if self.is_empty() {
      return None;
    }
    let position = position(&self.waiters, self.kernel.queue[0])?;
    let given = source.give(self.waiters[position].n)?;
    match self.kernel.signal_step(0) {
      SignalAction::Woke(id) => self.served(id, given),
      SignalAction::Stored => None,
    }
  }

  /// Serves waiters until `source` has too little for one.
  #[inline(always)]
  pub(crate) fn serve_all<S: Gives<G>>(&mut self, source: &mut S) -> Option<Wakers>
    requires old(self).wf() && old(source).is_whole() && old(source).gives() == old(self).gives(),
    ensures
      final(self).wf() && final(self).gives() == old(self).gives(),
      final(source).is_whole() && final(source).gives() == old(source).gives(),
      final(source).source() == old(source).source(),
      final(self).has_permit() == old(self).has_permit(),
  {
    if self.is_empty() { None } else { self.serve_waiting(source) }
  }

  #[cold]
  fn serve_waiting<S: Gives<G>>(&mut self, source: &mut S) -> Option<Wakers>
    requires old(self).wf() && old(source).is_whole() && old(source).gives() == old(self).gives(),
    ensures
      final(self).wf() && final(self).gives() == old(self).gives(),
      final(source).is_whole() && final(source).gives() == old(source).gives(),
      final(source).source() == old(source).source(),
      final(self).has_permit() == old(self).has_permit(),
  {
    let first = self.serve(source)?;
    let mut rest = Vec::new();
    while let Some(waker) = self.serve(source)
      invariant
        self.wf() && self.gives() == old(self).gives() && self.has_permit() == old(self).has_permit(),
        source.is_whole() && source.gives() == old(source).gives(),
        source.gives() == self.gives() && source.source() == old(source).source(),
      decreases self.n_waiting(),
    {
      rest.push(waker);
    }
    Some(Wakers { first: Some(first), rest })
  }

  /// Serves the one that came last.
  pub(crate) fn serve_last(&mut self, given: G) -> Option<Waker>
    requires old(self).wf() && forall |n: u64| #[trigger] old(self).gives()(n, given),
    ensures
      final(self).wf() && final(self).gives() == old(self).gives(),
      final(self).has_permit() == old(self).has_permit(),
  {
    let n = self.kernel.queue.len();
    if n == 0 {
      return None;
    }
    let id = self.kernel.queue[n - 1];
    self.kernel.remove_step(id);
    assert(old(self).gives()(0, given));
    self.served(id, given)
  }

  /// All that wait now get nothing.
  pub(crate) fn send_away(&mut self) -> Wakers
    requires old(self).wf(),
    ensures
      final(self).wf() && final(self).gives() == old(self).gives(),
      final(self).has_permit() == old(self).has_permit() && final(self).n_waiting() == 0,
  {
    let mut rest = Vec::new();
    while !self.is_empty()
      invariant self.wf() && self.gives() == old(self).gives() && self.has_permit() == old(self).has_permit(),
      decreases self.n_waiting(),
    {
      if let SignalAction::Woke(id) = self.kernel.signal_step(0) {
        if let Some(position) = position(&self.waiters, id) {
          if let Some(Waiter { turn: Turn::Waits(waker), .. }) = self.waiters.remove(position) {
            rest.push(waker);
          }
        }
      }
    }
    Wakers { first: None, rest }
  }

  /// For the next that comes, if nobody waits. At most one is kept.
  pub(crate) fn store_permit(&mut self)
    requires old(self).wf(),
    ensures
      final(self).wf() && final(self).gives() == old(self).gives(),
      final(self).has_permit() == (old(self).has_permit() || old(self).n_waiting() == 0),
  {
    if self.is_empty() && self.kernel.permit == 0 {
      let _ = self.kernel.signal_step(0);
    }
  }

  pub(crate) fn take_permit(&mut self) -> (r: bool)
    requires old(self).wf(),
    ensures
      final(self).wf() && final(self).gives() == old(self).gives(),
      r == old(self).has_permit() && !final(self).has_permit(),
  {
    self.kernel.try_acquire_step()
  }
}

/// To be woken after the lock is released, as a waker may run any code.
#[must_use]
pub(crate) struct Wakers {
  first: Option<Waker>,
  rest: Vec<Waker>,
}

impl Wakers {
  #[verifier::external_body]
  pub(crate) fn wake(self) {
    self.first.into_iter().chain(self.rest).for_each(Waker::wake);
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
