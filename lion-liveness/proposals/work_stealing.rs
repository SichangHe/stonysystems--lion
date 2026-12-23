//! Spec sketches for the liveness of a work-stealing Lion. Definitions only: nothing is proved,
//! and nothing here is connected to the runtime. Check: `verus --crate-type=lib work_stealing.rs`.
use vstd::prelude::*;

verus! {

pub type Tid = nat;
pub type Wid = nat;

/// Where a woken task waits.
pub enum Place {
  Local(Wid),
  Shared,
}

/// One log for the runtime. Each event is appended while the locks of the queues it changes
/// are held, so the order in the log is an order in which the queues really changed.
pub enum Event {
  /// A wake, a spawn or a yield puts `t` at the back.
  Push { to: Place, t: Tid },
  /// Worker `w` takes the first `n` tasks of `from`, starts the first one and puts the
  /// others, in order, into its own queue. `n == 1` from its own queue is a normal turn.
  Take { w: Wid, from: Place, n: nat },
  /// The poll that `w` started ended. Kept apart from `Take`: a steal may come between them.
  PollEnd { w: Wid, ready: bool },
  /// `w` looked at every queue, found nothing and sleeps from now on.
  FoundNothing { w: Wid },
  WakeUp { w: Wid },
}

pub type Log = Seq<Event>;

pub ghost struct Runtime {
  pub queues: Map<Place, Seq<Tid>>,
  pub polling: Map<Wid, Tid>,
  pub asleep: Set<Wid>,
}

pub open spec fn queue(r: Runtime, p: Place) -> Seq<Tid> {
  if r.queues.contains_key(p) { r.queues[p] } else { Seq::empty() }
}

pub open spec fn apply(r: Runtime, e: Event) -> Runtime {
  match e {
    Event::Push { to, t } => Runtime { queues: r.queues.insert(to, queue(r, to).push(t)), ..r },
    Event::Take { w, from, n } => {
      let q = queue(r, from);
      let left = r.queues.insert(from, q.skip(n as int));
      Runtime {
        queues: if from == Place::Local(w) {
          left
        } else {
          left.insert(Place::Local(w), queue(r, Place::Local(w)) + q.subrange(1, n as int))
        },
        polling: r.polling.insert(w, q[0]),
        ..r
      }
    },
    Event::PollEnd { w, .. } => Runtime { polling: r.polling.remove(w), ..r },
    Event::FoundNothing { w } => Runtime { asleep: r.asleep.insert(w), ..r },
    Event::WakeUp { w } => Runtime { asleep: r.asleep.remove(w), ..r },
  }
}

/// The runtime before event `i`.
pub open spec fn at(l: Log, i: int) -> Runtime
  decreases i,
{
  if i <= 0 {
    Runtime { queues: Map::empty(), polling: Map::empty(), asleep: Set::empty() }
  } else {
    apply(at(l, i - 1), l[i - 1])
  }
}

pub open spec fn waits_in(l: Log, i: int, t: Tid, p: Place) -> bool {
  queue(at(l, i), p).contains(t)
}

pub open spec fn waits(l: Log, i: int, t: Tid) -> bool {
  exists |p: Place| waits_in(l, i, t, p)
}

/// Event `k` starts a poll of `t`.
pub open spec fn starts(l: Log, k: int, t: Tid) -> bool {
  l[k] matches Event::Take { from, .. } && queue(at(l, k), from)[0] == t
}

// Proposal 1: count the tasks ahead.

/// The measure. Meaningful while `t` waits, which it does in one place only (one ticket).
pub open spec fn ahead(l: Log, i: int, t: Tid) -> nat {
  let p = choose |p: Place| waits_in(l, i, t, p);
  queue(at(l, i), p).index_of(t) as nat
}

/// What the scheduler must do. The implementation proves this for each event it appends.
pub open spec fn take_ok(l: Log, k: int) -> bool {
  l[k] matches Event::Take { w, from, n } ==> {
    &&& 1 <= n <= queue(at(l, k), from).len()
    &&& !at(l, k).polling.contains_key(w) && !at(l, k).asleep.contains(w)
    &&& from == Place::Local(w) ==> n == 1
    // More than one task, or another worker's task, only with an empty queue of its own.
    &&& n > 1 || (from is Local && from != Place::Local(w)) ==> queue(at(l, k), Place::Local(w)).len() == 0
  }
}

/// The polls that `w` started in `[i, j)`.
pub open spec fn n_polls(l: Log, w: Wid, i: int, j: int) -> nat
  decreases j - i,
{
  if i >= j {
    0
  } else {
    n_polls(l, w, i, j - 1) + if l[j - 1] matches Event::Take { w: w2, .. } && w2 == w { 1nat } else { 0 }
  }
}

pub open spec fn n_shared_looks(l: Log, w: Wid, i: int, j: int) -> nat
  decreases j - i,
{
  if i >= j {
    0
  } else {
    n_shared_looks(l, w, i, j - 1)
      + if l[j - 1] matches Event::Take { w: w2, from: Place::Shared, .. } && w2 == w { 1nat } else { 0 }
  }
}

/// While the shared queue has a task, `interval` polls of a worker include a take from it.
/// It may look sooner, e.g. after some time.
pub open spec fn looks_at_shared(l: Log, interval: nat) -> bool {
  forall |w: Wid, i: int, j: int| #![trigger n_polls(l, w, i, j)]
    0 <= i <= j <= l.len() && n_polls(l, w, i, j) >= interval
      && (forall |k: int| i <= k < j ==> queue(#[trigger] at(l, k), Place::Shared).len() > 0)
      ==> n_shared_looks(l, w, i, j) >= 1
}

/// Unlike a steal, a take from the shared queue by a worker with tasks of its own delays those.
/// So it never takes two shared tasks in a row then. How often it looks beyond that is free.
pub open spec fn takes_one_shared_at_a_time(l: Log) -> bool {
  forall |w: Wid, i: int, j: int| #![trigger n_shared_looks(l, w, i, j)]
    0 <= i <= j <= l.len() && n_polls(l, w, i, j) <= 2
      && (forall |k: int| i <= k < j ==> queue(#[trigger] at(l, k), Place::Local(w)).len() > 0)
      ==> n_shared_looks(l, w, i, j) <= 1
}

/// A worker finds nothing only if there is nothing for it to run.
pub open spec fn found_nothing_ok(l: Log, k: int) -> bool {
  l[k] matches Event::FoundNothing { w } ==> {
    &&& !at(l, k).polling.contains_key(w)
    &&& queue(at(l, k), Place::Local(w)).len() == 0
    &&& queue(at(l, k), Place::Shared).len() == 0
  }
}

/// Every task waits at most once in all queues, and not while it is polled: the ticket rule,
/// which the implementation already proves for one worker.
pub open spec fn one_place(r: Runtime) -> bool {
  &&& forall |p: Place| (#[trigger] queue(r, p)).no_duplicates()
  &&& forall |p: Place, q: Place, t: Tid|
        #[trigger] queue(r, p).contains(t) && #[trigger] queue(r, q).contains(t) ==> p == q
  &&& forall |p: Place, w: Wid| #![trigger queue(r, p), r.polling[w]]
        r.polling.contains_key(w) ==> !queue(r, p).contains(r.polling[w])
}

pub open spec fn scheduler_ok(l: Log, interval: nat) -> bool {
  &&& interval >= 2
  &&& forall |k: int| 0 <= k < l.len() ==> #[trigger] take_ok(l, k) && found_nothing_ok(l, k)
  &&& forall |k: int| 0 <= k <= l.len() ==> one_place(#[trigger] at(l, k))
  &&& looks_at_shared(l, interval)
  &&& takes_one_shared_at_a_time(l)
}

/// Lemma to prove, with no assumption about time: while `t` waits, no event puts a task ahead of it.
pub open spec fn ahead_never_grows(l: Log) -> bool {
  forall |i: int, t: Tid| 0 <= i < l.len() && #[trigger] waits(l, i, t) && waits(l, i + 1, t)
    ==> ahead(l, i + 1, t) <= ahead(l, i, t)
}

pub open spec fn moves(l: Log, k: int, w: Wid) -> bool {
  match l[k] {
    Event::Take { w: w2, .. } => w2 == w,
    Event::FoundNothing { w: w2 } => w2 == w,
    _ => false,
  }
}

/// In `[i, j)`, every one of the `n` workers begins a poll, finds nothing, or is asleep at some
/// moment, and at least one of them is not just asleep.
///
/// A sleeping worker does no harm to a task in a local queue, since that queue's worker is awake.
/// A task in the shared queue needs one worker awake: that is what the sleep protocol is for.
pub open spec fn all_moved(l: Log, n: nat, i: int, j: int) -> bool {
  &&& forall |w: Wid| #![trigger n_polls(l, w, i, j)] w < n ==> {
        ||| exists |k: int| i <= k < j && #[trigger] moves(l, k, w)
        ||| exists |k: int| i <= k < j && (#[trigger] at(l, k)).asleep.contains(w)
      }
  &&& exists |w: Wid, k: int| w < n && i <= k < j && #[trigger] moves(l, k, w)
}

/// `[i, j)` can be cut into `n_rounds` pieces as `all_moved` says. This is all the theorem needs
/// from the OS, the locks, polls that end, and the sleep protocol.
pub open spec fn has_rounds(l: Log, n: nat, i: int, j: int, n_rounds: nat) -> bool
  decreases n_rounds,
{
  if n_rounds == 0 {
    i <= j
  } else {
    exists |m: int| i <= m <= j && #[trigger] all_moved(l, n, i, m) && has_rounds(l, n, m, j, (n_rounds - 1) as nat)
  }
}

/// From the shared queue, `t` first has to be taken: at most `interval` rounds for each step
/// forward. In a local queue each step forward costs at most 2 rounds: a turn, and perhaps a
/// shared task first.
pub open spec fn rounds_needed(p: Place, n_ahead: nat, interval: nat) -> nat {
  match p {
    Place::Local(_) => 2 * (n_ahead + 1),
    Place::Shared => (interval + 2) * (n_ahead + 1),
  }
}

/// The theorem: within a number of rounds fixed when we start to watch, `t` is polled.
pub open spec fn woken_task_is_polled(l: Log, n: nat, interval: nat) -> bool {
  scheduler_ok(l, interval) ==> forall |i: int, j: int, t: Tid, p: Place|
    0 <= i <= j <= l.len() && #[trigger] waits_in(l, i, t, p)
      && #[trigger] has_rounds(l, n, i, j, rounds_needed(p, ahead(l, i, t), interval))
      ==> exists |k: int| i <= k < j && #[trigger] starts(l, k, t)
}

// Proposal 2: count the older tasks everywhere. `born[t]` is the index of the push of `t`.

pub open spec fn n_older(r: Runtime, places: Set<Place>, born: Map<Tid, int>, t: Tid) -> nat {
  places.fold(0nat, |n: nat, p: Place| n + queue(r, p).filter(|u: Tid| born[u] < born[t]).len())
}

/// What replaces the empty-queue rule of `take_ok`.
pub open spec fn oldest_first(r: Runtime, born: Map<Tid, int>) -> bool {
  forall |p: Place, a: int, b: int| #![trigger queue(r, p)[a], queue(r, p)[b]]
    0 <= a < b < queue(r, p).len() ==> born[queue(r, p)[a]] < born[queue(r, p)[b]]
}

// Proposal 3: one log per queue. A steal appends to both, with both locks held.

pub enum QueueEvent {
  Push { t: Tid },
  /// The first task leaves and is polled at once.
  Start,
  /// The first `n` tasks leave. They are entry `at` of the log of `to`.
  Left { n: nat, to: Place, at: nat },
  /// `ts` joined the back. They left by entry `at` of the log of `from`.
  Arrived { ts: Seq<Tid>, from: Place, at: nat },
}

pub open spec fn contents(l: Seq<QueueEvent>, i: int) -> Seq<Tid>
  decreases i,
{
  if i <= 0 {
    Seq::empty()
  } else {
    let q = contents(l, i - 1);
    match l[i - 1] {
      QueueEvent::Push { t } => q.push(t),
      QueueEvent::Start => q.skip(1),
      QueueEvent::Left { n, .. } => q.skip(n as int),
      QueueEvent::Arrived { ts, .. } => q + ts,
    }
  }
}

/// The two halves of each steal match: the first task runs at once, the others arrive in order.
pub open spec fn halves_match(logs: Map<Place, Seq<QueueEvent>>) -> bool {
  forall |p: Place, i: int| #![trigger logs[p][i]]
    logs.contains_key(p) && 0 <= i < logs[p].len() ==> match logs[p][i] {
      QueueEvent::Left { n, to, at } => {
        &&& logs.contains_key(to) && at < logs[to].len()
        &&& logs[to][at as int] matches QueueEvent::Arrived { ts, from, at: back }
              && from == p && back == i && ts == contents(logs[p], i).subrange(1, n as int)
      },
      QueueEvent::Arrived { from, at, .. } => {
        &&& logs.contains_key(from) && at < logs[from].len()
        &&& logs[from][at as int] matches QueueEvent::Left { to, at: back, .. } && to == p && back == i
      },
      _ => true,
    }
}

// Proposal 4: the ticket says how long its task may still wait. No log.

/// The proof-only part of a queue. `n_left` counts the tasks that ever left from the front.
pub ghost struct Promises {
  pub tasks: Seq<Tid>,
  pub n_left: nat,
  /// On the ticket of each task, set at the push: it leaves before `n_left` exceeds this.
  pub due: Map<Tid, nat>,
}

pub open spec fn kept(q: Promises) -> bool {
  forall |i: int| 0 <= i < q.tasks.len() ==> {
    &&& q.due.contains_key(#[trigger] q.tasks[i])
    &&& q.n_left + i <= q.due[q.tasks[i]]
  }
}

/// How many more turns a task may wait. A steal must lower it, a push of others must not raise it.
pub open spec fn turns_left(q: Promises, t: Tid) -> int {
  q.due[t] - q.n_left
}

} // verus!
