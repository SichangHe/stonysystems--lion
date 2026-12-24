//! What the proofs know about the queue of one executor: its log, which every thread writes, and
//! what waits in it.
//!
//! - `Waking` goes into the log in the atomic step that wins a wake. That needs no lock.
//! - `Joined` goes there while the thread holds the lock, together with the entry in the queue. So
//!   the order in the log is the order in the queue.
//! - A win gives out a token, and joining as a woken task uses one up. So each such `Joined` has
//!   a `Waking` of its own before it, and the tokens that are out are the tasks on their way.
//! - The executor copies what is new into its own log each time it looks, and it looks each time it
//!   has the lock.

use lion_executor_spec::events::{How, Joined, QueueEvent};
use verus_state_machines_macros::tokenized_state_machine;
use vstd::invariant::{AtomicInvariant, InvariantPredicate};
use vstd::prelude::*;
use vstd::tokens::{InstanceId, KeyValueToken, ValueToken};
use super::task_state::Shared;
use super::TID;

verus! {

/// A task that waits in the queue.
pub ghost struct Entry {
  pub addr: nat,
  pub id: TID,
  /// It is new, and does not become live before it leaves the queue.
  pub spawned: bool,
}

impl Entry {
  /// It is of another task, by address or, for new tasks, by ID.
  pub open spec fn differs(self, other: Self) -> bool {
    self.addr != other.addr && (self.spawned && other.spawned ==> self.id != other.id)
  }

  /// How the logs name it.
  pub open spec fn joined(self) -> Joined {
    Joined { id: self.id, how: if self.spawned { How::Spawned } else { How::Woken } }
  }
}

pub open spec fn joined_of(entries: Seq<Entry>) -> Seq<Joined> {
  entries.map_values(|e: Entry| e.joined())
}

/// id is a new task there.
pub open spec fn spawned_in(entries: Seq<Entry>, id: TID) -> bool {
  exists |i: int| 0 <= i < entries.len() && (#[trigger] entries[i]).spawned && entries[i].id == id
}

/// What joined, oldest first.
pub open spec fn joined_in(events: Seq<QueueEvent>) -> Seq<Joined>
  decreases events.len(),
{
  if events.len() == 0 {
    Seq::empty()
  } else {
    let rest = joined_in(events.drop_last());
    if let QueueEvent::Joined(j) = events.last() { rest.push(j) } else { rest }
  }
}

/// The queue's log, and what waited there, as the executor last saw them. It took out some since,
/// always the first.
pub ghost struct Seen {
  pub log: Seq<QueueEvent>,
  pub queue: Seq<Entry>,
  /// The executor went away.
  pub over: bool,
}

impl Seen {
  pub open spec fn empty() -> Seen {
    Seen { log: Seq::empty(), queue: Seq::empty(), over: false }
  }

  /// What came into the log after `old`.
  pub open spec fn news(self, old: Seen) -> Seq<QueueEvent> {
    self.log.skip(old.log.len() as int)
  }

  /// What came into the queue after `old`.
  pub open spec fn fresh(self, old: Seen) -> Seq<Entry> {
    self.queue.skip(old.queue.len() as int)
  }

  /// Tasks only joined since `old`, and the log says which.
  pub open spec fn extends(self, old: Seen) -> bool {
    &&& self.log == old.log + self.news(old)
    &&& self.over == old.over
    &&& self.queue == old.queue + self.fresh(old)
    &&& joined_in(self.news(old)) == joined_of(self.fresh(old))
    &&& forall |i: int| 0 <= i < self.news(old).len() ==> !(#[trigger] self.news(old)[i] is FoundEmpty)
  }
}

/// How far the executor is with a sleep in its park.
pub ghost enum SleepStage {
  /// It does not sleep, and it has looked at the queue since its last sleep.
  Awake,
  /// It said that it will sleep, so whoever has work for it now ends the sleep. What it has found
  /// since then: nothing in the queue, and no wake of `block_on`'s own future.
  AboutToSleep { queue_empty: bool, block_on_quiet: bool },
  /// In the reactor, or back from there without a look at the queue. `may_wait`: it may wait there
  /// until something happens, once.
  Asleep { may_wait: bool },
}

impl SleepStage {
  /// It may wait if it falls asleep now.
  pub open spec fn found_nothing(self) -> bool {
    self matches SleepStage::AboutToSleep { queue_empty, block_on_quiet } && queue_empty && block_on_quiet
  }
}

pub ghost struct Sleep {
  pub stage: SleepStage,
  /// How many sleeps are over: the executor has looked at the queue after each.
  pub n_over: nat,
}

tokenized_state_machine! {
QueueSm {
  fields {
    /// In `QueueLog`.
    #[sharding(variable)] pub log: Seq<QueueEvent>,
    /// What waits, oldest first. Under the lock.
    #[sharding(variable)] pub queue: Seq<Entry>,
    /// How many of these the executor has seen. Under the lock.
    #[sharding(variable)] pub n_seen: nat,
    /// The executor has this. Only with it may a task be taken out.
    #[sharding(variable)] pub seen: Seen,
    /// The wakes that are won, by their place in the log, while the task has not joined yet.
    /// Whoever won one has its token.
    #[sharding(map)] pub on_the_way: Map<nat, TID>,
    /// At this place in the log, this task joined.
    #[sharding(persistent_map)] pub joined: Map<nat, Joined>,
    /// What the log was at some times before.
    #[sharding(persistent_set)] pub logged: Set<Seq<QueueEvent>>,
    /// Not empty once the executor went away. Only `take_all` gives out its token.
    #[sharding(persistent_set)] pub closed: Set<()>,
    /// Held by the executor. It must go through all the stages for each sleep. It may wait only if it
    /// found nothing to do after it said that it will sleep.
    #[sharding(variable)] pub sleep: Sleep,
  }

  #[invariant]
  pub fn seen_is_a_part(&self) -> bool {
    &&& self.seen.log.is_prefix_of(self.log)
    &&& self.n_seen == self.seen.queue.len() <= self.queue.len()
    &&& self.seen.queue == self.queue.take(self.n_seen as int)
    &&& joined_in(self.log.skip(self.seen.log.len() as int)) == joined_of(self.queue.skip(self.n_seen as int))
    &&& forall |i: int| 0 <= i < self.log.len() ==> !(#[trigger] self.log[i] is FoundEmpty)
  }

  /// Whoever shows `closed` shows that the executor's own state says so.
  #[invariant]
  pub fn closed_means_over(&self) -> bool {
    self.closed.contains(()) ==> self.seen.over
  }

  #[invariant]
  pub fn tokens_are_logged(&self) -> bool {
    &&& forall |i: nat| #[trigger] self.on_the_way.dom().contains(i) ==>
          i < self.log.len() && self.log[i as int] == QueueEvent::Waking(self.on_the_way[i])
    &&& forall |i: nat| #[trigger] self.joined.dom().contains(i) ==>
          i < self.log.len() && self.log[i as int] == QueueEvent::Joined(self.joined[i])
  }

  #[invariant]
  pub fn log_only_grows(&self) -> bool {
    forall |l: Seq<QueueEvent>| #[trigger] self.logged.contains(l) ==> l.is_prefix_of(self.log)
  }

  init! {
    initialize() {
      init log = Seq::empty();
      init queue = Seq::empty();
      init n_seen = 0;
      init seen = Seen::empty();
      init on_the_way = Map::empty();
      init joined = Map::empty();
      init logged = Set::empty();
      init closed = Set::empty();
      init sleep = Sleep { stage: SleepStage::Awake, n_over: 0 };
    }
  }

  transition! {
    wake(tid: TID) {
      update log = pre.log.push(QueueEvent::Waking(tid));
      add on_the_way += [pre.log.len() => tid];
    }
  }

  transition! {
    join_new(e: Entry) {
      require(e.spawned);
      update log = pre.log.push(QueueEvent::Joined(e.joined()));
      update queue = pre.queue.push(e);
      add joined (union)= [pre.log.len() => e.joined()];
    }
  }

  transition! {
    join_woken(e: Entry, i: nat) {
      require(!e.spawned);
      remove on_the_way -= [i => e.id];
      update log = pre.log.push(QueueEvent::Joined(e.joined()));
      update queue = pre.queue.push(e);
      add joined (union)= [pre.log.len() => e.joined()];
    }
  }

  /// Keeps what the log is now, to compare it with later ones.
  transition! {
    note_log() {
      add logged (union)= set { pre.log };
    }
  }

  transition! {
    look() {
      update seen = Seen { log: pre.log, queue: pre.queue, over: pre.seen.over };
      update n_seen = pre.queue.len();
    }
  }

  /// `WakeCtx::will_sleep`.
  transition! {
    say_asleep() {
      require(pre.sleep.stage is Awake);
      update sleep = Sleep {
        stage: SleepStage::AboutToSleep { queue_empty: false, block_on_quiet: false }, ..pre.sleep
      };
    }
  }

  transition! {
    look_before_sleep() {
      require let SleepStage::AboutToSleep { queue_empty: _, block_on_quiet } = pre.sleep.stage;
      update sleep = Sleep {
        stage: SleepStage::AboutToSleep { queue_empty: pre.queue.len() == 0, block_on_quiet }, ..pre.sleep
      };
    }
  }

  /// `WakeCtx::block_on_woken_before_sleep`.
  transition! {
    look_at_block_on(woken: bool) {
      require let SleepStage::AboutToSleep { queue_empty, block_on_quiet: _ } = pre.sleep.stage;
      update sleep = Sleep {
        stage: SleepStage::AboutToSleep { queue_empty, block_on_quiet: !woken }, ..pre.sleep
      };
    }
  }

  transition! {
    fall_asleep(wait: bool) {
      require(pre.sleep.stage is AboutToSleep);
      require(wait ==> pre.sleep.stage.found_nothing());
      update sleep = Sleep { stage: SleepStage::Asleep { may_wait: wait }, ..pre.sleep };
    }
  }

  /// `Executor::park_raw` is over.
  transition! {
    back_from_reactor() {
      require(pre.sleep.stage is Asleep);
      update sleep = Sleep { stage: SleepStage::Asleep { may_wait: false }, ..pre.sleep };
    }
  }

  /// The only way to end a sleep. The executor sees all that is in the queue then.
  transition! {
    look_after_sleep() {
      require(pre.sleep.stage is Asleep);
      update sleep = Sleep { stage: SleepStage::Awake, n_over: pre.sleep.n_over + 1 };
      update seen = Seen { log: pre.log, queue: pre.queue, over: pre.seen.over };
      update n_seen = pre.queue.len();
    }
  }

  transition! {
    take_first() {
      require(pre.n_seen > 0);
      update queue = pre.queue.drop_first();
      update seen = Seen { log: pre.seen.log, queue: pre.seen.queue.drop_first(), over: pre.seen.over };
      update n_seen = (pre.n_seen - 1) as nat;
    }
  }

  /// For an executor that goes away. Needs `seen`, which only the executor has.
  transition! {
    take_all() {
      add closed (union)= set { () };
      update queue = Seq::empty();
      update seen = Seen { log: pre.log, queue: Seq::empty(), over: true };
      update n_seen = 0;
    }
  }

  property! {
    seen_agrees() {
      assert(pre.n_seen == pre.seen.queue.len() <= pre.queue.len());
      assert(pre.seen.queue == pre.queue.take(pre.n_seen as int));
    }
  }

  property! {
    grew_since(l: Seq<QueueEvent>) {
      have logged >= set { l };
      assert(l.is_prefix_of(pre.log));
    }
  }

  property! {
    count_is_bounded() {
      assert(pre.n_seen <= pre.queue.len());
    }
  }

  property! {
    now_extends_seen() {
      assert((Seen { log: pre.log, queue: pre.queue, over: pre.seen.over }).extends(pre.seen)) by {
        let now = Seen { log: pre.log, queue: pre.queue, over: pre.seen.over };
        assert(now.log =~= pre.seen.log + now.news(pre.seen));
        assert(now.queue =~= pre.seen.queue + now.fresh(pre.seen));
      };
    }
  }

  #[inductive(initialize)] fn initialize_inductive(post: Self) {
    assert(post.log.skip(0) =~= Seq::empty());
    assert(joined_of(post.queue.skip(0)) =~= Seq::empty());
    assert(post.queue.take(0) =~= Seq::empty());
  }
  #[inductive(wake)] fn wake_inductive(pre: Self, post: Self, tid: TID) {
    let n = pre.seen.log.len() as int;
    assert(post.log.skip(n).drop_last() =~= pre.log.skip(n));
  }
  #[inductive(join_new)] fn join_new_inductive(pre: Self, post: Self, e: Entry) { Self::joined_one(pre, post, e); }
  #[inductive(join_woken)] fn join_woken_inductive(pre: Self, post: Self, e: Entry, i: nat) { Self::joined_one(pre, post, e); }
  #[inductive(note_log)] fn note_log_inductive(pre: Self, post: Self) { }
  #[inductive(look)] fn look_inductive(pre: Self, post: Self) { Self::all_seen(post); }
  #[inductive(say_asleep)] fn say_asleep_inductive(pre: Self, post: Self) { }
  #[inductive(look_before_sleep)] fn look_before_sleep_inductive(pre: Self, post: Self) { }
  #[inductive(look_at_block_on)] fn look_at_block_on_inductive(pre: Self, post: Self, woken: bool) { }
  #[inductive(fall_asleep)] fn fall_asleep_inductive(pre: Self, post: Self, wait: bool) { }
  #[inductive(back_from_reactor)] fn back_from_reactor_inductive(pre: Self, post: Self) { }
  #[inductive(look_after_sleep)] fn look_after_sleep_inductive(pre: Self, post: Self) { Self::all_seen(post); }
  #[inductive(take_first)] fn take_first_inductive(pre: Self, post: Self) {
    assert(post.seen.queue =~= post.queue.take(post.n_seen as int));
    assert(post.queue.skip(post.n_seen as int) =~= pre.queue.skip(pre.n_seen as int));
  }
  #[inductive(take_all)] fn take_all_inductive(pre: Self, post: Self) { Self::all_seen(post); }

  proof fn all_seen(post: Self)
    requires post.seen == (Seen { log: post.log, queue: post.queue, over: post.seen.over }),
    ensures
      post.seen.queue == post.queue.take(post.queue.len() as int),
      joined_in(post.log.skip(post.log.len() as int)) == joined_of(post.queue.skip(post.queue.len() as int)),
  {
    assert(post.queue.take(post.queue.len() as int) =~= post.queue);
    assert(post.log.skip(post.log.len() as int) =~= Seq::empty());
    assert(joined_of(post.queue.skip(post.queue.len() as int)) =~= Seq::empty());
  }

  proof fn joined_one(pre: Self, post: Self, e: Entry)
    requires
      pre.seen_is_a_part(),
      post.seen == pre.seen && post.n_seen == pre.n_seen,
      post.log == pre.log.push(QueueEvent::Joined(e.joined())),
      post.queue == pre.queue.push(e),
    ensures
      post.seen.queue == post.queue.take(post.n_seen as int),
      joined_in(post.log.skip(post.seen.log.len() as int)) == joined_of(post.queue.skip(post.n_seen as int)),
  {
    let n = pre.seen.log.len() as int;
    assert(post.log.skip(n).drop_last() =~= pre.log.skip(n));
    assert(post.queue.take(post.n_seen as int) =~= pre.queue.take(pre.n_seen as int));
    assert(joined_of(post.queue.skip(post.n_seen as int)) =~= joined_of(pre.queue.skip(pre.n_seen as int)).push(e.joined()));
  }
}
}

/// The executor's `QueueSm::sleep`, with what is needed to use it.
pub tracked struct SleepToken {
  tracked sm: QueueSm::Instance,
  tracked state: QueueSm::sleep,
}

impl View for SleepToken {
  type V = Sleep;

  closed spec fn view(&self) -> Sleep {
    self.state.value()
  }
}

impl SleepToken {
  #[verifier::type_invariant]
  spec fn wf(self) -> bool {
    self.state.instance_id() == self.sm.id()
  }

  pub closed spec fn id(self) -> InstanceId {
    self.sm.id()
  }

  pub(super) proof fn new(tracked sm: QueueSm::Instance, tracked state: QueueSm::sleep) -> (tracked r: Self)
    requires state.instance_id() == sm.id(),
    ensures r.id() == sm.id() && r@ == state.value(),
  {
    SleepToken { sm, state }
  }

  /// See `Locked::len_before_sleep`. `say_asleep`, `look_at_block_on` and `back_from_reactor` have no
  /// method here: trusted functions claim that they change the token so.
  pub(super) proof fn look(tracked &mut self, tracked queue: &QueueSm::queue)
    requires
      queue.instance_id() == old(self).id(),
      old(self)@.stage is AboutToSleep,
    ensures
      final(self).id() == old(self).id(),
      final(self)@ == (Sleep {
        stage: SleepStage::AboutToSleep {
          queue_empty: queue.value().len() == 0, block_on_quiet: old(self)@.stage->block_on_quiet,
        },
        ..old(self)@
      }),
  {
    use_type_invariant(&*self);
    self.sm.look_before_sleep(queue, &mut self.state);
  }

  pub proof fn fall_asleep(tracked &mut self, wait: bool)
    requires
      old(self)@.stage is AboutToSleep,
      wait ==> old(self)@.stage.found_nothing(),
    ensures
      final(self).id() == old(self).id(),
      final(self)@ == (Sleep { stage: SleepStage::Asleep { may_wait: wait }, ..old(self)@ }),
  {
    use_type_invariant(&*self);
    self.sm.fall_asleep(wait, &mut self.state);
  }

  /// See `Locked::look_after_sleep`.
  pub(super) proof fn wake_up(
    tracked &mut self,
    tracked log: &QueueSm::log,
    tracked queue: &QueueSm::queue,
    tracked n_seen: &mut QueueSm::n_seen,
    tracked seen: &mut QueueSm::seen,
  )
    requires
      log.instance_id() == old(self).id() && queue.instance_id() == old(self).id(),
      old(n_seen).instance_id() == old(self).id() && old(seen).instance_id() == old(self).id(),
      old(self)@.stage is Asleep,
    ensures
      final(self).id() == old(self).id(),
      final(self)@ == (Sleep { stage: SleepStage::Awake, n_over: old(self)@.n_over + 1 }),
      final(n_seen).instance_id() == old(n_seen).instance_id() && final(n_seen).value() == queue.value().len(),
      final(seen).instance_id() == old(seen).instance_id(),
      final(seen).value() == (Seen { log: log.value(), queue: queue.value(), over: old(seen).value().over }),
  {
    use_type_invariant(&*self);
    self.sm.look_after_sleep(log, queue, n_seen, seen, &mut self.state);
  }
}

pub struct QueueLogInv;

impl InvariantPredicate<InstanceId, QueueSm::log> for QueueLogInv {
  open spec fn inv(k: InstanceId, v: QueueSm::log) -> bool {
    v.instance_id() == k
  }
}

/// The queue's log, for every thread.
pub tracked struct QueueLog {
  tracked sm: QueueSm::Instance,
  tracked log: Shared<AtomicInvariant<InstanceId, QueueSm::log, QueueLogInv>>,
}

impl QueueLog {
  #[verifier::type_invariant]
  spec fn wf(self) -> bool {
    self.log@.constant() == self.sm.id() && self.log@.namespace() == 5
  }

  pub closed spec fn id(self) -> InstanceId {
    self.sm.id()
  }

  pub(super) proof fn new(tracked sm: QueueSm::Instance, tracked log: QueueSm::log) -> (tracked r: Self)
    requires log.instance_id() == sm.id(),
    ensures r.id() == sm.id(),
  {
    let ghost id = sm.id();
    QueueLog { sm, log: Shared::new(AtomicInvariant::new(id, log, 5)) }
  }

  pub(super) proof fn dup(tracked &self) -> (tracked r: Self)
    ensures r.id() == self.id(),
  {
    use_type_invariant(self);
    QueueLog { sm: self.sm.clone(), log: self.log.clone() }
  }

  /// To open in the step that wins a wake.
  pub(super) proof fn inv(tracked &self) -> (tracked r: &AtomicInvariant<InstanceId, QueueSm::log, QueueLogInv>)
    ensures r.constant() == self.id() && r.namespace() == 5,
  {
    use_type_invariant(self);
    self.log.borrow()
  }

  pub(super) proof fn note(tracked &self, tracked log: &QueueSm::log) -> (tracked r: QueueSm::logged)
    requires log.instance_id() == self.id(),
    ensures r.instance_id() == self.id() && r.element() == log.value(),
  {
    use_type_invariant(self);
    self.sm.note_log(log)
  }

  pub(super) proof fn wake(tracked &self, tid: TID, tracked log: &mut QueueSm::log) -> (tracked r: QueueSm::on_the_way)
    requires
      old(log).instance_id() == self.id(),
    ensures
      final(log).instance_id() == self.id(),
      final(log).value() == old(log).value().push(QueueEvent::Waking(tid)),
      r.instance_id() == self.id() && r.value() == tid,
  {
    use_type_invariant(self);
    self.sm.wake(tid, log)
  }
}

}
