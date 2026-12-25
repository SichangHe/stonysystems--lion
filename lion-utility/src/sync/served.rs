//! Whoever waits in line for a semaphore is handed its permits by a step under the lock some day, or leaves, or the semaphore is closed:
//! `everyone_is_served`. Only proofs. The way from that step to the caller is proven only in part, see `TCB_and_limitations.md`.
//!
//! A `Run` is an endless list of what the semaphore's lock holds, after each time that somebody had it.
//!
//! What a program must do for it:
//! 1. There are never 2^64 permits (`has_room`).
//! 2. From some time on, nobody calls `forget_permits` (`none_forgotten`).
//! 3. As long as one waits, some day a permit comes back or is added, or the first in line leaves (`users_make_room`). If the first asks for
//!    more permits than there will ever be, all behind it wait until it leaves.
//! 4. Once a waiter was served, it polls again some day, or is dropped (`served_task_polls`). This also needs that its waker reaches its task, and
//!    that the runtime runs the task.
//!
//! Argued, not proven:
//! - The lock lets in one at a time. So each finds what the last one left, and what the lock holds forms a run.
//! - No two waiters have the same ID. Proven is that no two steps under the lock give the same one (`ids_are_given_once`), but not that only one
//!   `Acquire` holds what a step gave.
//! - A dropped `Acquire` leaves the line: its `Drop` is plain Rust.
//!
//! `Lock::with` asks each caller to make one of the moves below (`State::may_become`). Verus checks all callers there are, which are in
//! `semaphore.rs` inside `verus!`. It would not check one in plain Rust.

use super::*;
use crate::sync::queue::{is_first, n_unseen_of};

verus! {

/// What one holder of the lock does.
pub(super) ghost enum Move {
  /// `try_acquire` got `n` permits.
  Take(int),
  /// A poll of `Acquire`: the ID it has, if it is in line, what it asks for, and what it hears.
  Poll(Option<u64>, u32, Step),
  /// `n` permits come: given back by a user, or new ones.
  Come(int, Seq<Waker>),
  /// The one with this ID is dropped.
  Leave(u64, Seq<Waker>),
  /// Up to so many free permits are forgotten.
  Forget,
  Close(Seq<Waker>),
  /// Only looks, or fails, or forgets permits that a user holds.
  Look,
}

pub(super) open spec fn moved(before: State, after: State, m: Move) -> bool {
  match m {
    Move::Take(n) => took(before, after, n),
    Move::Poll(waits, n, step) => polled(before, after, waits, n, step),
    Move::Come(n, wakers) => n >= 0 && served(before, after, n, wakers),
    Move::Leave(id, wakers) => left(before, after, id, wakers),
    Move::Forget => after.queue == before.queue && after.is_closed == before.is_closed && after.permits.free() <= before.permits.free(),
    Move::Close(wakers) => closed(before, after, wakers),
    Move::Look => after.queue == before.queue && after.is_closed == before.is_closed && after.permits.free() == before.permits.free(),
  }
}

/// `n` permits were taken, and not before one who waits, unless `n` is 0.
pub(super) open spec fn took(before: State, after: State, n: int) -> bool {
  &&& after.queue == before.queue && after.is_closed == before.is_closed
  &&& 0 <= n && after.permits.free() == before.permits.free() - n
  &&& n > 0 ==> before.queue.next() is None
}

pub(super) ghost struct Run {
  pub id: PermitsId,
  pub state: spec_fn(nat) -> State,
  pub step: spec_fn(nat) -> Move,
}

impl Run {
  pub(super) open spec fn valid(self) -> bool {
    &&& forall |i: nat| #[trigger] (self.state)(i).inv(self.id)
    &&& forall |i: nat| moved((self.state)(i), (self.state)(i + 1), #[trigger] (self.step)(i))
  }

  /// `id` is in line at the moment `i`, and was not served.
  pub(super) open spec fn waits(self, id: u64, i: nat) -> bool {
    waits((self.state)(i).queue.line(), id)
  }

  /// `id` was served and did not look yet.
  pub(super) open spec fn has_got(self, id: u64, i: nat) -> bool {
    has_got((self.state)(i).queue.line(), id)
  }

  /// Assumption: there are never 2^64 permits, see `stocked`.
  pub(super) open spec fn has_room(self) -> bool {
    forall |i: nat| #[trigger] self.room_at(i)
  }

  pub(super) open spec fn room_at(self, i: nat) -> bool {
    (self.state)(i).stock() + (if let Move::Come(n, _) = (self.step)(i) { n } else { 0 }) <= u64::MAX
  }

  /// Assumption: nobody forgets free permits from `i` on.
  pub(super) open spec fn none_forgotten(self, i: nat) -> bool {
    forall |k: nat| i <= k ==> !(#[trigger] (self.step)(k) is Forget)
  }

  /// Assumption about the users: as long as `id` waits, some day at least one permit comes, or the first in line leaves.
  pub(super) open spec fn users_make_room(self, id: u64, i: nat) -> bool {
    forall |k: nat| i <= k && self.waits(id, k) ==> #[trigger] self.helped_after(k)
  }

  pub(super) open spec fn helped_after(self, k: nat) -> bool {
    exists |t: nat| k <= t && #[trigger] self.helped_at(k, t)
  }

  /// At `t` a permit comes, also from one who was served but leaves before it looks, or the one leaves who was the first to wait at `k`.
  pub(super) open spec fn helped_at(self, k: nat, t: nat) -> bool {
    match (self.step)(t) {
      Move::Come(n, _) => n > 0,
      Move::Leave(id, _) => {
        first_is((self.state)(k), id) || has_unseen((self.state)(t), id)
      }
      _ => false,
    }
  }

  /// Assumption about the runtime, the wakers and the user's code: if `id` was served, it polls again some day, or leaves. The
  /// semaphore has called its waker, see `Called`.
  pub(super) open spec fn served_task_polls(self, id: u64) -> bool {
    forall |i: nat| self.has_got(id, i) ==> #[trigger] self.looks_after(id, i)
  }

  pub(super) open spec fn looks_after(self, id: u64, i: nat) -> bool {
    exists |t: nat| i <= t && #[trigger] self.looks_at(id, t)
  }

  pub(super) open spec fn looks_at(self, id: u64, t: nat) -> bool {
    match (self.step)(t) {
      Move::Poll(waits, _, _) => waits == Some(id),
      Move::Leave(left, _) => left == id,
      _ => false,
    }
  }

  /// At `t` somebody joins the line, and gets this ID.
  pub(super) open spec fn gives_id(self, id: u64, t: nat) -> bool {
    match (self.step)(t) {
      Move::Poll(waits, _, Step::Waits(new)) => waits is None && new == id,
      _ => false,
    }
  }

  /// At `t` the one with this ID gets its permits, or leaves, or is sent away as the semaphore is closed.
  pub(super) open spec fn settled(self, id: u64, t: nat) -> bool {
    match (self.step)(t) {
      Move::Poll(waits, _, step) => waits == Some(id) && step is Has,
      Move::Leave(left, _) => left == id,
      Move::Close(_) => self.waits(id, t),
      _ => false,
    }
  }
}

pub(super) open spec fn waits(line: Seq<Waiter<Grant>>, id: u64) -> bool {
  exists |p: int| #[trigger] is_at(line, p, id) && line[p].turn is Waits
}

pub(super) open spec fn has_got(line: Seq<Waiter<Grant>>, id: u64) -> bool {
  exists |p: int| #[trigger] is_at(line, p, id) && line[p].turn is Served
}

/// How many wait in `line`.
pub(super) open spec fn n_waiting(line: Seq<Waiter<Grant>>) -> nat
  decreases line.len(),
{
  if line.len() == 0 { 0 } else { n_waiting(line.drop_last()) + if line.last().turn is Waits { 1nat } else { 0 } }
}

/// How many wait before the one with this ID.
pub(super) open spec fn ahead(line: Seq<Waiter<Grant>>, id: u64) -> nat {
  n_waiting(line.take(choose |p: int| #[trigger] is_at(line, p, id)))
}

/// How many permits the first one still misses.
pub(super) open spec fn missing(s: State) -> int {
  match s.queue.next() { Some(n) => n - s.permits.free(), None => 0 }
}

proof fn lemma_waiting_remove(line: Seq<Waiter<Grant>>, i: int)
  requires 0 <= i < line.len(),
  ensures n_waiting(line.remove(i)) == n_waiting(line) - if line[i].turn is Waits { 1int } else { 0 },
  decreases line.len(),
{
  if i == line.len() - 1 {
    assert(line.remove(i) =~= line.drop_last());
  } else {
    lemma_waiting_remove(line.drop_last(), i);
    assert(line.remove(i).drop_last() =~= line.drop_last().remove(i));
  }
}

/// Being served does not make more wait. With `f` served, who waited, it is one less.
proof fn lemma_waiting_woken(before: Seq<Waiter<Grant>>, after: Seq<Waiter<Grant>>)
  requires
    before.len() == after.len(),
    forall |i: int| 0 <= i < before.len() ==> (#[trigger] after[i].turn is Waits ==> before[i].turn is Waits),
  ensures
    n_waiting(after) <= n_waiting(before),
    (exists |f: int| 0 <= f < before.len() && before[f].turn is Waits && !(#[trigger] after[f].turn is Waits)) ==> n_waiting(after) < n_waiting(before),
    (forall |i: int| 0 <= i < before.len() ==> (before[i].turn is Waits <==> #[trigger] after[i].turn is Waits)) ==> n_waiting(after) == n_waiting(before),
  decreases before.len(),
{
  if before.len() > 0 {
    let (b, a) = (before.drop_last(), after.drop_last());
    assert forall |i: int| 0 <= i < b.len() && #[trigger] a[i].turn is Waits implies b[i].turn is Waits by { assert(after[i] == a[i]); }
    lemma_waiting_woken(b, a);
    let n = before.len() - 1;
    if exists |f: int| 0 <= f < before.len() && before[f].turn is Waits && !(#[trigger] after[f].turn is Waits) {
      let f = choose |f: int| 0 <= f < before.len() && before[f].turn is Waits && !(#[trigger] after[f].turn is Waits);
      if f < n { assert(b[f].turn is Waits && !(a[f].turn is Waits)); } else { assert(!(after[n].turn is Waits)); }
    }
    assert(after[n].turn is Waits ==> before[n].turn is Waits);
    if forall |i: int| 0 <= i < before.len() ==> (before[i].turn is Waits <==> #[trigger] after[i].turn is Waits) {
      assert forall |i: int| 0 <= i < b.len() implies (b[i].turn is Waits <==> #[trigger] a[i].turn is Waits) by { assert(after[i] == a[i]); }
      assert(after[n].turn is Waits <==> before[n].turn is Waits);
    }
  }
}

/// IDs are distinct, so it does not matter how one is found.
proof fn lemma_place(s: State, id: PermitsId, p: int, w: u64)
  requires s.inv(id), is_at(s.queue.line(), p, w),
  ensures ahead(s.queue.line(), w) == n_waiting(s.queue.line().take(p)),
{
  s.queue.lemma_distinct();
  let q = choose |q: int| #[trigger] is_at(s.queue.line(), q, w);
  assert(is_at(s.queue.line(), q, w));
}

/// `z` is nearer to serving `w` than `s`, or as near: fewer wait ahead, or as many, behind the same first one, which misses no more.
pub(super) open spec fn is_as_near(s: State, z: State, w: u64) -> bool {
  let (a, b) = (ahead(s.queue.line(), w), ahead(z.queue.line(), w));
  b < a || b == a && missing(z) <= missing(s) && forall |f: u64| #[trigger] first_is(s, f) <==> first_is(z, f)
}

pub(super) open spec fn is_nearer(s: State, z: State, w: u64) -> bool {
  let (a, b) = (ahead(s.queue.line(), w), ahead(z.queue.line(), w));
  b < a || b == a && missing(z) < missing(s)
}

#[verifier::opaque]
spec fn distinct(line: Seq<Waiter<Grant>>) -> bool {
  forall |i: int, j: int| 0 <= i < j < line.len() ==> #[trigger] line[i].id != #[trigger] line[j].id
}

proof fn lemma_same(line: Seq<Waiter<Grant>>, i: int, j: int, id: u64)
  requires distinct(line) && is_at(line, i, id) && is_at(line, j, id),
  ensures i == j,
{
  reveal(distinct);
}

/// Where the one at `i` is after the one at `e` left.
spec fn moved_up(i: int, e: int) -> int {
  if e < i { i - 1 } else { i }
}

/// The one at `e` left: `p` waits behind one less if that one waited before it. The first at `f` stays so, unless it was `e`.
proof fn lemma_gone(line: Seq<Waiter<Grant>>, e: int, p: int, f: int, w: u64)
  requires
    0 <= e < line.len() && e != p && is_at(line, p, w) && line[p].turn is Waits,
    is_first(line, f) && f <= p,
  ensures
    ({
      let (mid, p2, f2) = (line.remove(e), moved_up(p, e), moved_up(f, e));
      &&& is_at(mid, p2, w) && mid[p2] == line[p]
      &&& n_waiting(mid.take(p2)) == n_waiting(line.take(p)) - if e < p && line[e].turn is Waits { 1int } else { 0 }
      &&& e != f ==> is_first(mid, f2) && mid[f2] == line[f] && f2 <= p2
    }),
{
  let (mid, p2, f2) = (line.remove(e), moved_up(p, e), moved_up(f, e));
  if e < p {
    lemma_waiting_remove(line.take(p), e);
    assert(mid.take(p2) =~= line.take(p).remove(e));
  } else {
    assert(mid.take(p2) =~= line.take(p));
  }
  if e != f {
    assert forall |j: int| 0 <= j < f2 implies !(#[trigger] mid[j].turn is Waits) by {
      assert(mid[j] == line[if j < e { j } else { j + 1 }]);
    }
  }
}

/// Where `w` waits, and where the first does.
proof fn lemma_spots(s: State, id: PermitsId, w: u64) -> (r: (int, int))
  requires s.inv(id) && waits(s.queue.line(), w),
  ensures
    ({
      let ((p, f), line) = (r, s.queue.line());
      &&& is_at(line, p, w) && line[p].turn is Waits
      &&& is_first(line, f) && f <= p
      &&& distinct(line)
      &&& ahead(line, w) == n_waiting(line.take(p))
      &&& missing(s) == line[f].n - s.permits.free() && missing(s) > 0
      &&& forall |q: int| #[trigger] is_first(line, q) ==> q == f
      &&& forall |x: u64| #[trigger] first_is(s, x) <==> x == line[f].id
    }),
{
  let line = s.queue.line();
  let p = choose |p: int| #[trigger] is_at(line, p, w) && line[p].turn is Waits;
  lemma_place(s, id, p, w);
  assert(distinct(line)) by { reveal(distinct); s.queue.lemma_distinct(); }
  s.queue.lemma_next();
  let f = choose |f: int| #[trigger] is_first(line, f);
  lemma_first(s, f);
  (p, f)
}

/// Each move brings `w` nearer, or leaves it as near.
proof fn lemma_move(r: Run, i: nat, w: u64)
  requires
    r.valid() && r.has_room() && !((r.step)(i) is Forget),
    r.waits(w, i) && r.waits(w, i + 1),
  ensures
    is_as_near((r.state)(i), (r.state)(i + 1), w) && missing((r.state)(i)) > 0,
    (r.step)(i) matches Move::Come(n, _) ==> n > 0 ==> is_nearer((r.state)(i), (r.state)(i + 1), w),
    (r.step)(i) matches Move::Leave(id, _) ==> first_is((r.state)(i), id) || has_unseen((r.state)(i), id) ==> is_nearer((r.state)(i), (r.state)(i + 1), w),
{
  let (s, z, id) = ((r.state)(i), (r.state)(i + 1), r.id);
  assert(s.inv(id) && z.inv(id) && moved(s, z, (r.step)(i)) && r.room_at(i));
  let (line, after) = (s.queue.line(), z.queue.line());
  let (p, f) = lemma_spots(s, id, w);
  let (q, g) = lemma_spots(z, id, w);
  match (r.step)(i) {
    Move::Come(n, wakers) => {
      lemma_served(line, after, wakers, p, q, f, w);
      if after[f].turn is Waits { assert(after =~= line); }
    }
    Move::Leave(gone, wakers) => lemma_move_leave(s, z, id, gone, wakers, w),
    Move::Poll(waits, n, step) => lemma_move_poll(s, z, id, waits, n, step, w),
    Move::Close(wakers) => { assert(after[q].turn is Served); }
    _ => {}
  }
}

proof fn lemma_move_leave(s: State, z: State, id: PermitsId, gone: u64, wakers: Seq<Waker>, w: u64)
  requires
    s.inv(id) && z.inv(id) && left(s, z, gone, wakers) && s.stock() <= u64::MAX,
    waits(s.queue.line(), w) && waits(z.queue.line(), w),
  ensures
    is_as_near(s, z, w),
    first_is(s, gone) || has_unseen(s, gone) ==> is_nearer(s, z, w),
{
  let (line, after) = (s.queue.line(), z.queue.line());
  let (p, f) = lemma_spots(s, id, w);
  let (q, g) = lemma_spots(z, id, w);
  if is_in(line, gone) {
    let e = choose |e: int| #[trigger] is_at(line, e, gone) && woken(line.remove(e), after, wakers);
    let (mid, p2, f2) = (line.remove(e), moved_up(p, e), moved_up(f, e));
    lemma_unseen_remove(line, e);
    if e == p {
      assert(is_in(after, w));
      lemma_left_is_gone(line, after, wakers, e, w);
    }
    lemma_gone(line, e, p, f, w);
    if has_unseen(s, gone) {
      let u = choose |u: int| #[trigger] is_at(line, u, gone) && n_unseen_of(line[u]) > 0;
      lemma_same(line, e, u, gone);
    }
    if e == f {
      lemma_ahead_woken(mid, after, wakers, p2, q, w);
    } else {
      if line[f].id == gone { lemma_same(line, e, f, gone); }
      lemma_served(mid, after, wakers, p2, q, f2, w);
      if after[f2].turn is Waits { assert(after =~= mid); }
    }
  } else {
    assert(!is_at(line, f, gone));
    lemma_served(line, after, wakers, p, q, f, w);
    if after[f].turn is Waits { assert(after =~= line); }
  }
}

proof fn lemma_left_is_gone(line: Seq<Waiter<Grant>>, after: Seq<Waiter<Grant>>, wakers: Seq<Waker>, e: int, w: u64)
  requires distinct(line) && is_at(line, e, w) && woken(line.remove(e), after, wakers),
  ensures !is_in(after, w),
{
  if is_in(after, w) {
    let q = choose |q: int| #[trigger] is_at(after, q, w);
    let mid = line.remove(e);
    assert(after[q].id == mid[q].id);
    let i = if q < e { q } else { q + 1 };
    assert(mid[q] == line[i]);
    lemma_same(line, i, e, w);
  }
}

proof fn lemma_move_poll(s: State, z: State, id: PermitsId, polls: Option<u64>, n: u32, step: Step, w: u64)
  requires
    s.inv(id) && z.inv(id) && polled(s, z, polls, n, step),
    waits(s.queue.line(), w) && waits(z.queue.line(), w),
  ensures is_as_near(s, z, w),
{
  let (line, after) = (s.queue.line(), z.queue.line());
  let (p, f) = lemma_spots(s, id, w);
  let (q, g) = lemma_spots(z, id, w);
  match (polls, step) {
    (Some(own), Step::Has(grant)) => {
      let e = choose |e: int| #[trigger] is_at(line, e, own) && line[e].turn == Turn::Served(grant) && after == line.remove(e);
      lemma_unseen_remove(line, e);
      s.queue.lemma_got(e);
      assert(e != p && e != f);
      let (p2, f2) = (moved_up(p, e), moved_up(f, e));
      lemma_gone(line, e, p, f, w);
      lemma_same(after, p2, q, w);
      assert(f2 == g);
    }
    (Some(own), Step::Waits(_)) => {
      if after != line {
        let e = choose |e: int| #[trigger] is_at(line, e, own) && line[e].turn is Waits
          && exists |waker: Waker| after == line.update(e, #[trigger] waiting(own, line[e].n, waker));
        let waker = choose |waker: Waker| after == line.update(e, #[trigger] waiting(own, line[e].n, waker));
        lemma_unseen_update(line, e, waiting(own, line[e].n, waker));
        assert(is_at(after, p, w));
        lemma_same(after, p, q, w);
        lemma_waiting_woken(line.take(p), after.take(p));
        assert(is_first(after, f));
        assert(f == g);
      }
    }
    (None, Step::Waits(id)) => {
      let waker = choose |waker: Waker| after == line.push(#[trigger] waiting(id, n as u64, waker));
      lemma_unseen_push(line, waiting(id, n as u64, waker));
      assert(is_at(after, p, w));
      lemma_same(after, p, q, w);
      assert(after.take(p) =~= line.take(p));
      assert(is_first(after, f));
      assert(f == g);
    }
    (None, Step::Has(_)) => {}
    _ => {}
  }
}

proof fn lemma_ids_grow(r: Run, i: nat, t: nat)
  requires r.valid() && i <= t,
  ensures (r.state)(i).queue.next_id() <= (r.state)(t).queue.next_id(),
  decreases t - i,
{
  if i < t {
    let k = (t - 1) as nat;
    lemma_ids_grow(r, i, k);
    assert(moved((r.state)(k), (r.state)(k + 1), (r.step)(k)));
  }
}

/// **No ID is given twice**, also not after the one that had it is gone.
pub(super) proof fn ids_are_given_once(r: Run, i: nat, t: nat, id: u64)
  requires r.valid() && r.gives_id(id, i) && r.gives_id(id, t),
  ensures i == t,
{
  assert(moved((r.state)(i), (r.state)(i + 1), (r.step)(i)));
  assert(moved((r.state)(t), (r.state)(t + 1), (r.step)(t)));
  if i < t { lemma_ids_grow(r, i + 1, t); }
  if t < i { lemma_ids_grow(r, t + 1, i); }
}

/// `f` is the first that waits.
pub(super) open spec fn first_is(s: State, f: u64) -> bool {
  exists |p: int| #[trigger] is_first(s.queue.line(), p) && s.queue.line()[p].id == f
}

/// `id` was served, but did not look yet at its permits, which are not 0.
pub(super) open spec fn has_unseen(s: State, id: u64) -> bool {
  exists |p: int| #[trigger] is_at(s.queue.line(), p, id) && n_unseen_of(s.queue.line()[p]) > 0
}

proof fn lemma_first(s: State, p: int)
  requires is_first(s.queue.line(), p),
  ensures
    forall |f: u64| #[trigger] first_is(s, f) <==> f == s.queue.line()[p].id,
    forall |q: int| #[trigger] is_first(s.queue.line(), q) ==> q == p,
{
  let line = s.queue.line();
  assert forall |q: int| #[trigger] is_first(line, q) implies q == p by {
    if q < p { assert(!(line[q].turn is Waits)); }
    if p < q { assert(!(line[p].turn is Waits)); }
  }
}

/// Some are served: whoever still waits has no more ahead.
proof fn lemma_ahead_woken(line: Seq<Waiter<Grant>>, after: Seq<Waiter<Grant>>, wakers: Seq<Waker>, p: int, q: int, w: u64)
  requires
    woken(line, after, wakers) && is_at(line, p, w) && is_at(after, q, w),
    distinct(after),
  ensures
    p == q,
    n_waiting(after.take(q)) <= n_waiting(line.take(p)),
{
  assert(after[p].id == line[p].id);
  lemma_same(after, p, q, w);
  let (b, a) = (line.take(p), after.take(p));
  assert forall |i: int| 0 <= i < b.len() && #[trigger] a[i].turn is Waits implies b[i].turn is Waits by {
    assert(a[i] == after[i] && b[i] == line[i]);
  }
  lemma_waiting_woken(b, a);
}

/// Some are served, the first one first. So either the first one is, and `w` has fewer ahead, or nobody is.
proof fn lemma_served(line: Seq<Waiter<Grant>>, after: Seq<Waiter<Grant>>, wakers: Seq<Waker>, p: int, q: int, f: int, w: u64)
  requires
    woken(line, after, wakers) && is_at(line, p, w) && is_at(after, q, w) && is_first(line, f),
    line[p].turn is Waits && after[q].turn is Waits && f <= p,
    distinct(after),
  ensures
    p == q,
    n_waiting(after.take(q)) <= n_waiting(line.take(p)),
    !(after[f].turn is Waits) ==> n_waiting(after.take(q)) < n_waiting(line.take(p)),
    after[f].turn is Waits ==> after =~= line && is_first(after, f),
{
  lemma_ahead_woken(line, after, wakers, p, q, w);
  if !(after[f].turn is Waits) {
    assert(f != p);
    let (b, a) = (line.take(p), after.take(p));
    assert forall |i: int| 0 <= i < b.len() && #[trigger] a[i].turn is Waits implies b[i].turn is Waits by {
      assert(a[i] == after[i] && b[i] == line[i]);
    }
    assert(b[f].turn is Waits && !(a[f].turn is Waits));
    lemma_waiting_woken(b, a);
  } else {
    assert forall |i: int| 0 <= i < line.len() implies #[trigger] after[i] == line[i] by {
      let (old, new) = (line[i], after[i]);
      if new.turn != old.turn {
        assert(old.turn is Waits && new.turn is Served);
        assert(f <= i);
        assert(f < i);
      }
    }
  }
}

/// From `i` to `t`, while `w` waits, it only gets nearer.
proof fn lemma_walk(r: Run, i: nat, t: nat, w: u64)
  requires
    r.valid() && r.has_room() && r.none_forgotten(i) && i <= t,
    forall |k: nat| i <= k <= t ==> #[trigger] r.waits(w, k),
  ensures is_as_near((r.state)(i), (r.state)(t), w),
  decreases t - i,
{
  if i < t {
    let k = (t - 1) as nat;
    lemma_walk(r, i, k, w);
    assert(r.waits(w, k) && r.waits(w, k + 1));
    assert(!((r.step)(k) is Forget));
    lemma_move(r, k, w);
    let (s, y, z) = ((r.state)(i), (r.state)(k), (r.state)(t));
    if ahead(z.queue.line(), w) == ahead(s.queue.line(), w) {
      assert forall |f: u64| #[trigger] first_is(s, f) <==> first_is(z, f) by { assert(first_is(s, f) <==> first_is(y, f)); }
    }
  }
}

/// **Nobody waits for ever.** Some day `w` is served, or it leaves, or the semaphore is closed.
proof fn lemma_waiting_ends(r: Run, i: nat, w: u64)
  requires
    r.valid() && r.has_room() && r.none_forgotten(i) && r.users_make_room(w, i),
    r.waits(w, i),
  ensures exists |t: nat| i <= t && !(#[trigger] r.waits(w, t)),
  decreases ahead((r.state)(i).queue.line(), w), missing((r.state)(i)),
{
  if forall |t: nat| i <= t ==> #[trigger] r.waits(w, t) {
    assert(r.helped_after(i));
    let t = choose |t: nat| i <= t && #[trigger] r.helped_at(i, t);
    lemma_walk(r, i, t, w);
    assert(r.waits(w, t) && r.waits(w, t + 1));
    assert(!((r.step)(t) is Forget));
    lemma_move(r, t, w);
    let (s, z) = ((r.state)(i), (r.state)(t));
    if let Move::Leave(id, _) = (r.step)(t) {
      assert(first_is(s, id) || has_unseen(z, id));
      if first_is(s, id) && ahead(z.queue.line(), w) == ahead(s.queue.line(), w) { assert(first_is(z, id)); }
    }
    let y = (r.state)(t + 1);
    assert(r.waits(w, t + 1 + 1) && !((r.step)(t + 1) is Forget));
    lemma_move(r, t + 1, w);
    lemma_waiting_ends(r, t + 1, w);
  }
}

/// How somebody stops waiting.
proof fn lemma_stops_waiting(r: Run, i: nat, w: u64)
  requires r.valid() && r.waits(w, i) && !r.waits(w, i + 1),
  ensures r.has_got(w, i + 1) || r.settled(w, i),
{
  let (s, z) = ((r.state)(i), (r.state)(i + 1));
  let m = (r.step)(i);
  assert(s.inv(r.id) && z.inv(r.id) && moved(s, z, m));
  let (line, after) = (s.queue.line(), z.queue.line());
  let p = choose |p: int| #[trigger] is_at(line, p, w) && line[p].turn is Waits;
  s.queue.lemma_distinct();
  match m {
    Move::Come(n, wakers) => { assert(after[p].id == w); assert(is_at(after, p, w)); }
    Move::Leave(id, wakers) => {
      if id != w {
        if is_in(line, id) {
          let e = choose |e: int| #[trigger] is_at(line, e, id) && woken(line.remove(e), after, wakers);
          let p2 = if e < p { p - 1 } else { p };
          assert(line.remove(e)[p2] == line[p]);
          assert(after[p2].id == w);
          assert(is_at(after, p2, w));
        } else {
          assert(after[p].id == w);
          assert(is_at(after, p, w));
        }
      }
    }
    Move::Poll(waits, n, step) => lemma_poll_keeps(line, after, s, z, waits, n, step, p, w),
    Move::Close(_) => {}
    _ => { assert(is_at(after, p, w)); }
  }
}

/// A poll of another one, or one that does not get anything, leaves `w` as it was.
proof fn lemma_poll_keeps(line: Seq<Waiter<Grant>>, after: Seq<Waiter<Grant>>, s: State, z: State, waits: Option<u64>, n: u32, step: Step, p: int, w: u64)
  requires
    line == s.queue.line() && after == z.queue.line() && polled(s, z, waits, n, step) && is_at(line, p, w),
    forall |i: int, j: int| 0 <= i < j < line.len() ==> #[trigger] line[i].id != #[trigger] line[j].id,
  ensures
    waits == Some(w) && step is Has
      || exists |q: int| #[trigger] is_at(after, q, w) && (after[q].turn is Waits <==> line[p].turn is Waits),
{
  match (waits, step) {
    (Some(id), Step::Has(grant)) => {
      let e = choose |e: int| #[trigger] is_at(line, e, id) && line[e].turn == Turn::Served(grant) && after == line.remove(e);
      if id != w {
        let p2 = if e < p { p - 1 } else { p };
        assert(after[p2] == line[p]);
        assert(is_at(after, p2, w));
      }
    }
    _ => { assert(is_at(after, p, w)); }
  }
}

/// Whoever was served keeps its permits until it looks or leaves.
proof fn lemma_keeps(r: Run, i: nat, t: nat, w: u64)
  requires
    r.valid() && r.has_got(w, i) && i <= t,
    forall |k: nat| i <= k < t ==> !(#[trigger] r.settled(w, k)),
  ensures r.has_got(w, t),
  decreases t - i,
{
  if i < t {
    let k = (t - 1) as nat;
    lemma_keeps(r, i, k, w);
    assert(!r.settled(w, k));
    let (s, z) = ((r.state)(k), (r.state)(k + 1));
    let m = (r.step)(k);
    assert(s.inv(r.id) && moved(s, z, m));
    let (line, after) = (s.queue.line(), z.queue.line());
    let p = choose |p: int| #[trigger] is_at(line, p, w) && line[p].turn is Served;
    s.queue.lemma_distinct();
    match m {
      Move::Come(n, wakers) => { assert(after[p].id == w); assert(is_at(after, p, w)); }
      Move::Leave(id, wakers) => {
        if is_in(line, id) {
          let e = choose |e: int| #[trigger] is_at(line, e, id) && woken(line.remove(e), after, wakers);
          let p2 = if e < p { p - 1 } else { p };
          assert(line.remove(e)[p2] == line[p]);
          assert(after[p2].id == w);
          assert(is_at(after, p2, w));
        } else {
          assert(after[p].id == w);
          assert(is_at(after, p, w));
        }
      }
      Move::Poll(waits, n, step) => lemma_poll_keeps(line, after, s, z, waits, n, step, p, w),
      Move::Close(wakers) => {
        assert(after.contains(line[p]));
        let q = choose |q: int| 0 <= q < after.len() && after[q] == line[p];
        assert(is_at(after, q, w));
      }
      _ => { assert(is_at(after, p, w)); }
    }
  }
}

/// **Everyone in line is served.** Some day a step under the lock hands `w` its permits, or `w` leaves, or the semaphore is closed.
pub(super) proof fn everyone_is_served(r: Run, i: nat, w: u64)
  requires
    r.valid() && r.has_room(),
    r.none_forgotten(i) && r.users_make_room(w, i),
    r.served_task_polls(w),
    r.waits(w, i),
  ensures exists |t: nat| i <= t && #[trigger] r.settled(w, t),
{
  lemma_waiting_ends(r, i, w);
  let t = choose |t: nat| i <= t && !(#[trigger] r.waits(w, t));
  let k = lemma_last_wait(r, i, t, w);
  lemma_stops_waiting(r, k, w);
  if !r.settled(w, k) {
    assert(r.looks_after(w, k + 1));
    let e = choose |e: nat| k + 1 <= e && #[trigger] r.looks_at(w, e);
    if forall |j: nat| k + 1 <= j < e ==> !(#[trigger] r.settled(w, j)) {
      lemma_keeps(r, k + 1, e, w);
      let (s, z) = ((r.state)(e), (r.state)(e + 1));
      assert(s.inv(r.id) && moved(s, z, (r.step)(e)));
      s.queue.lemma_distinct();
      let line = s.queue.line();
      let p = choose |p: int| #[trigger] is_at(line, p, w) && line[p].turn is Served;
      assert(is_in(line, w));
      assert(r.settled(w, e));
    }
  }
}

proof fn lemma_last_wait(r: Run, i: nat, t: nat, w: u64) -> (k: nat)
  requires i <= t && r.waits(w, i) && !r.waits(w, t),
  ensures i <= k && r.waits(w, k) && !r.waits(w, k + 1),
  decreases t - i,
{
  if !r.waits(w, i + 1) { i } else { lemma_last_wait(r, i + 1, t, w) }
}

}
