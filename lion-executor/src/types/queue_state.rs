//! What the proofs know about the queue of one executor: its log, which every thread writes, and
//! what waits in it.
//!
//! - `Joined` goes into the log while the thread holds the lock, together with the entry in the queue. So the order in the
//!   log is the order in the queue.
//! - The executor copies what is new into its own log each time it looks, and it looks each time it
//!   has the lock.
//! - Another worker may take the first tasks at any time: `steal`. It puts them into its own queue with `put_stolen`.

use lion_executor_spec::events::{How, Joined, QueueEvent};
#[cfg(verus_keep_ghost)]
use lion_executor_spec::fifo_queue::queue_after;
use verus_state_machines_macros::tokenized_state_machine;
use vstd::invariant::AtomicInvariant;
use vstd::prelude::*;
use vstd::tokens::{InstanceId, KeyValueToken, ValueToken};
use super::task_state::{HeaderPerm, Shared};
use super::receipts::{LogHeld, LogKey, QueueLogInv};
use super::{TID, WorkerId};

verus! {

/// How the logs name the task.
pub open spec fn id_of(h: HeaderPerm) -> TID {
  h.value().id@
}

/// The event names the task as new.
pub open spec fn spawns(e: QueueEvent, id: TID) -> bool {
  e == QueueEvent::Joined(Joined { id, how: How::Spawned })
}

/// Some of these events names the task as new.
pub open spec fn spawned_in(news: Seq<QueueEvent>, id: TID) -> bool {
  exists |i: int| 0 <= i < news.len() && spawns(#[trigger] news[i], id)
}

/// What the events do to the queue.
pub open spec fn queue_after_news(queue: Seq<TID>, news: Seq<QueueEvent>) -> Seq<TID>
  decreases news.len(),
{
  if news.len() == 0 { queue } else { queue_after(queue_after_news(queue, news.drop_last()), news.last()) }
}

/// What the event does to the worker's live tasks.
pub open spec fn live_after(live: Set<TID>, e: QueueEvent) -> Set<TID> {
  match e {
    QueueEvent::Joined(Joined { id, how: How::Spawned }) => live.insert(id),
    QueueEvent::StolenBy { ids, .. } => live.filter(|id: TID| !ids.contains(id)),
    QueueEvent::StolenFrom { first, rest, .. } => live.union(rest.to_set()).insert(first),
    _ => live,
  }
}

pub open spec fn live_after_news(live: Set<TID>, news: Seq<QueueEvent>) -> Set<TID>
  decreases news.len(),
{
  if news.len() == 0 { live } else { live_after(live_after_news(live, news.drop_last()), news.last()) }
}

/// Other threads may do this to a queue: let a task join, or steal the first ones, at least one.
pub open spec fn is_from_others(queue: Seq<TID>, e: QueueEvent) -> bool {
  match e {
    QueueEvent::Joined(_) => true,
    QueueEvent::StolenBy { ids, .. } => 1 <= ids.len() <= queue.len() && ids == queue.subrange(0, ids.len() as int),
    _ => false,
  }
}

/// The same for some events, one after the other.
pub open spec fn news_ok(queue: Seq<TID>, news: Seq<QueueEvent>) -> bool
  decreases news.len(),
{
  news.len() > 0 ==> {
    let rest = news.drop_last();
    news_ok(queue, rest) && is_from_others(queue_after_news(queue, rest), news.last())
  }
}

/// It makes no difference whether a task ends before others change the queue, or after that.
pub proof fn lemma_live_without(live: Set<TID>, queue: Seq<TID>, news: Seq<QueueEvent>, id: TID)
  requires !spawned_in(news, id) && news_ok(queue, news),
  ensures live_after_news(live.remove(id), news) == live_after_news(live, news).remove(id),
  decreases news.len(),
{
  if news.len() > 0 {
    spawned_one_more(news, news.last(), id);
    lemma_live_without(live, queue, news.drop_last(), id);
  }
  assert(live_after_news(live.remove(id), news) =~= live_after_news(live, news).remove(id));
}

pub proof fn lemma_spawned_in_both(a: Seq<QueueEvent>, b: Seq<QueueEvent>, id: TID)
  ensures spawned_in(a + b, id) <==> spawned_in(a, id) || spawned_in(b, id),
{
  let ab = a + b;
  if spawned_in(a, id) {
    let i = choose |i: int| 0 <= i < a.len() && spawns(#[trigger] a[i], id);
    assert(ab[i] == a[i]);
  }
  if spawned_in(b, id) {
    let i = choose |i: int| 0 <= i < b.len() && spawns(#[trigger] b[i], id);
    assert(ab[a.len() + i] == b[i]);
  }
  if spawned_in(ab, id) {
    let i = choose |i: int| 0 <= i < ab.len() && spawns(#[trigger] ab[i], id);
    if i < a.len() { assert(a[i] == ab[i]); } else { assert(b[i - a.len()] == ab[i]); }
  }
}

pub proof fn spawned_one_more(news: Seq<QueueEvent>, e: QueueEvent, id: TID)
  ensures
    spawned_in(news.push(e), id) <==> spawned_in(news, id) || spawns(e, id),
    news.len() > 0 && news.last() == e ==> (spawned_in(news, id) <==> spawned_in(news.drop_last(), id) || spawns(e, id)),
{
  let all = news.push(e);
  if spawned_in(news, id) {
    let i = choose |i: int| 0 <= i < news.len() && spawns(#[trigger] news[i], id);
    assert(all[i] == news[i]);
    if i < news.len() - 1 { assert(news.drop_last()[i] == news[i]); }
  }
  if spawns(e, id) { assert(all[news.len() as int] == e); }
  if news.len() > 0 && spawned_in(news.drop_last(), id) {
    let i = choose |i: int| 0 <= i < news.len() - 1 && spawns(#[trigger] news.drop_last()[i], id);
    assert(news[i] == news.drop_last()[i]);
  }
  if spawned_in(all, id) {
    let i = choose |i: int| 0 <= i < all.len() && spawns(#[trigger] all[i], id);
    if i < news.len() { assert(news[i] == all[i]); }
  }
}

/// The queue and its log, as the executor last saw them, but without what it took out itself since.
pub ghost struct Seen {
  pub log: Seq<QueueEvent>,
  /// What waited, first to last.
  pub queue: Seq<TID>,
  /// All unfinished tasks of the worker.
  pub live: Set<TID>,
  /// The task that the executor took out for a poll which it has not ended yet.
  pub polling: Option<HeaderPerm>,
  /// The executor found the queue empty since it last stole, so it may steal.
  pub found_empty: bool,
}

impl Seen {
  pub open spec fn empty() -> Seen {
    Seen { log: Seq::empty(), queue: Seq::empty(), live: Set::empty(), polling: None, found_empty: false }
  }

  /// What came into the log after `old`.
  pub open spec fn news(self, old: Seen) -> Seq<QueueEvent> {
    self.log.skip(old.log.len() as int)
  }

  /// The log says all that others did since `old`.
  pub open spec fn extends(self, old: Seen) -> bool {
    let news = self.news(old);
    &&& self.log == old.log + news
    &&& self.polling == old.polling && self.found_empty == old.found_empty
    &&& self.queue == queue_after_news(old.queue, news)
    &&& self.live == live_after_news(old.live, news)
    &&& news_ok(old.queue, news)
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
    /// What waits, first to last. Under the lock, as the next three.
    #[sharding(variable)] pub queue: Seq<TID>,
    /// The worker's unfinished tasks.
    #[sharding(variable)] pub live: Set<TID>,
    /// What the executor has not seen yet of the log.
    #[sharding(variable)] pub news: Seq<QueueEvent>,
    /// `seen.polling`.
    #[sharding(variable)] pub polling: Option<HeaderPerm>,
    /// The executor has this. Only with it may a task be taken out.
    #[sharding(variable)] pub seen: Seen,
    /// At this place in the log, this task joined.
    #[sharding(persistent_map)] pub joined: Map<nat, Joined>,
    /// What the log was at some times before.
    #[sharding(persistent_set)] pub logged: Set<Seq<QueueEvent>>,
    /// At this place in the log, this thief stole these tasks. In a `Receipt`.
    #[sharding(map)] pub given: Map<nat, (Seq<TID>, WorkerId)>,
    /// Held by the executor. It must go through all the stages for each sleep. It may wait only if it
    /// found nothing to do after it said that it will sleep.
    #[sharding(variable)] pub sleep: Sleep,
  }

  #[invariant]
  pub fn news_since_seen(&self) -> bool {
    &&& self.log == self.seen.log + self.news
    &&& self.queue == queue_after_news(self.seen.queue, self.news)
    &&& self.live == live_after_news(self.seen.live, self.news)
    &&& news_ok(self.seen.queue, self.news)
  }

  #[invariant]
  pub fn polling_agrees(&self) -> bool {
    &&& self.polling == self.seen.polling
    // The executor took it out after a look.
    &&& self.polling matches Some(h) ==> !spawned_in(self.news, id_of(h))
  }

  #[invariant]
  pub fn tokens_are_logged(&self) -> bool {
    forall |i: nat| #[trigger] self.joined.dom().contains(i) ==>
      i < self.log.len() && self.log[i as int] == QueueEvent::Joined(self.joined[i])
  }

  #[invariant]
  pub fn given_are_logged(&self) -> bool {
    forall |i: nat| #[trigger] self.given.dom().contains(i) ==> i < self.log.len()
      && self.log[i as int] == (QueueEvent::StolenBy { ids: self.given[i].0, thief: self.given[i].1 })
  }

  #[invariant]
  pub fn log_only_grows(&self) -> bool {
    forall |l: Seq<QueueEvent>| #[trigger] self.logged.contains(l) ==> l.is_prefix_of(self.log)
  }

  init! {
    initialize() {
      init log = Seq::empty();
      init queue = Seq::empty();
      init live = Set::empty();
      init news = Seq::empty();
      init polling = None;
      init seen = Seen::empty();
      init joined = Map::empty();
      init logged = Set::empty();
      init given = Map::empty();
      init sleep = Sleep { stage: SleepStage::Awake, n_over: 0 };
    }
  }

  transition! {
    join(j: Joined) {
      require(pre.polling matches Some(h) ==> j.id != id_of(h));
      let e = QueueEvent::Joined(j);
      update log = pre.log.push(e);
      update queue = pre.queue.push(j.id);
      update live = live_after(pre.live, e);
      update news = pre.news.push(e);
      add joined (union)= [pre.log.len() => j];
    }
  }

  /// Another worker takes the first n tasks. The executor sees that when it next looks.
  transition! {
    steal(n: nat, thief: WorkerId) {
      require(1 <= n <= pre.queue.len());
      let e = QueueEvent::StolenBy { ids: pre.queue.subrange(0, n as int), thief };
      update log = pre.log.push(e);
      update queue = queue_after(pre.queue, e);
      update live = live_after(pre.live, e);
      update news = pre.news.push(e);
      add given += [pre.log.len() => (pre.queue.subrange(0, n as int), thief)];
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
      update seen = Seen { log: pre.log, queue: pre.queue, live: pre.live, ..pre.seen };
      update news = Seq::empty();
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
      update seen = Seen { log: pre.log, queue: pre.queue, live: pre.live, ..pre.seen };
      update news = Seq::empty();
    }
  }

  /// The executor looks for the next task, and nothing is there.
  transition! {
    find_empty() {
      require(pre.news.len() == 0 && pre.queue.len() == 0);
      update seen = Seen { found_empty: true, ..pre.seen };
    }
  }

  /// The executor stole these tasks from another worker. The first goes straight to its poll, the others before all that
  /// waits. For the other side see `steal`. A `Receipt` ties both together.
  transition! {
    put_stolen(h: HeaderPerm, rest: Seq<TID>, victim: WorkerId) {
      require(pre.news.len() == 0 && pre.polling is None && pre.seen.found_empty);
      let e = QueueEvent::StolenFrom { first: id_of(h), rest, victim };
      update log = pre.log.push(e);
      update queue = rest + pre.queue;
      update live = live_after(pre.live, e);
      update polling = Some(h);
      update seen = Seen {
        log: pre.seen.log.push(e), queue: rest + pre.queue, live: live_after(pre.live, e), polling: Some(h), found_empty: false,
      };
    }
  }

  transition! {
    take_first(h: HeaderPerm) {
      require(pre.news.len() == 0 && pre.polling is None);
      require(pre.queue.len() > 0 && pre.queue[0] == id_of(h));
      update polling = Some(h);
      update queue = pre.queue.drop_first();
      update seen = Seen { queue: pre.queue.drop_first(), polling: Some(h), ..pre.seen };
    }
  }

  transition! {
    end_poll() {
      update polling = None;
      update seen = Seen { polling: None, ..pre.seen };
    }
  }

  /// The poll was the task's last.
  transition! {
    finish() {
      require let Some(h) = pre.polling;
      update polling = None;
      update live = pre.live.remove(id_of(h));
      update seen = Seen { polling: None, live: pre.seen.live.remove(id_of(h)), ..pre.seen };
    }
  }

  /// For an executor that goes away.
  transition! {
    take_all() {
      require(pre.polling is None);
      update queue = Seq::empty();
      update live = Set::empty();
      update seen = Seen { log: pre.log, queue: Seq::empty(), live: Set::empty(), ..pre.seen };
      update news = Seq::empty();
    }
  }

  /// Right after a look.
  property! {
    all_is_seen() {
      require(pre.news.len() == 0);
      assert(pre.seen.queue == pre.queue && pre.seen.live == pre.live);
    }
  }

  property! {
    polling_is_seen() {
      assert(pre.polling == pre.seen.polling);
    }
  }

  property! {
    grew_since(l: Seq<QueueEvent>) {
      have logged >= set { l };
      assert(l.is_prefix_of(pre.log));
    }
  }

  property! {
    given_is_logged(i: nat, what: (Seq<TID>, WorkerId)) {
      have given >= [i => what];
      assert(i < pre.log.len() && pre.log[i as int] == (QueueEvent::StolenBy { ids: what.0, thief: what.1 }));
    }
  }

  property! {
    now_extends_seen() {
      assert({
        let now = Seen { log: pre.log, queue: pre.queue, live: pre.live, ..pre.seen };
        now.extends(pre.seen) && now.news(pre.seen) == pre.news
      }) by {
        let now = Seen { log: pre.log, queue: pre.queue, live: pre.live, ..pre.seen };
        assert(now.news(pre.seen) =~= pre.news);
      };
    }
  }

  #[inductive(initialize)] fn initialize_inductive(post: Self) { }
  #[inductive(join)] fn join_inductive(pre: Self, post: Self, j: Joined) {
    assert(post.news.drop_last() =~= pre.news);
    assert(post.log =~= post.seen.log + post.news);
    if let Some(h) = pre.polling { spawned_one_more(pre.news, QueueEvent::Joined(j), id_of(h)); }
  }
  #[inductive(steal)] fn steal_inductive(pre: Self, post: Self, n: nat, thief: WorkerId) {
    assert(post.news.drop_last() =~= pre.news);
    assert(post.log =~= post.seen.log + post.news);
    let e = post.news.last();
    assert(post.news =~= pre.news.push(e) && e is StolenBy);
    if let Some(h) = pre.polling { spawned_one_more(pre.news, e, id_of(h)); }
  }
  #[inductive(note_log)] fn note_log_inductive(pre: Self, post: Self) { }
  #[inductive(look)] fn look_inductive(pre: Self, post: Self) { assert(post.log =~= post.seen.log + post.news); }
  #[inductive(say_asleep)] fn say_asleep_inductive(pre: Self, post: Self) { }
  #[inductive(look_before_sleep)] fn look_before_sleep_inductive(pre: Self, post: Self) { }
  #[inductive(look_at_block_on)] fn look_at_block_on_inductive(pre: Self, post: Self, woken: bool) { }
  #[inductive(fall_asleep)] fn fall_asleep_inductive(pre: Self, post: Self, wait: bool) { }
  #[inductive(back_from_reactor)] fn back_from_reactor_inductive(pre: Self, post: Self) { }
  #[inductive(look_after_sleep)] fn look_after_sleep_inductive(pre: Self, post: Self) { assert(post.log =~= post.seen.log + post.news); }
  #[inductive(find_empty)] fn find_empty_inductive(pre: Self, post: Self) { }
  #[inductive(put_stolen)] fn put_stolen_inductive(pre: Self, post: Self, h: HeaderPerm, rest: Seq<TID>, victim: WorkerId) {
    assert(post.log =~= post.seen.log + post.news);
    assert forall |l: Seq<QueueEvent>| #[trigger] post.logged.contains(l) implies l.is_prefix_of(post.log) by { assert(pre.logged.contains(l)); }
  }
  #[inductive(take_first)] fn take_first_inductive(pre: Self, post: Self, h: HeaderPerm) { }
  #[inductive(finish)] fn finish_inductive(pre: Self, post: Self) {
    lemma_live_without(pre.seen.live, pre.seen.queue, pre.news, id_of(pre.polling->0));
  }
  #[inductive(end_poll)] fn end_poll_inductive(pre: Self, post: Self) { }
  #[inductive(take_all)] fn take_all_inductive(pre: Self, post: Self) { assert(post.log =~= post.seen.log + post.news); }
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
    tracked live: &QueueSm::live,
    tracked news: &mut QueueSm::news,
    tracked seen: &mut QueueSm::seen,
  )
    requires
      log.instance_id() == old(self).id() && queue.instance_id() == old(self).id(),
      live.instance_id() == old(self).id(),
      old(news).instance_id() == old(self).id() && old(seen).instance_id() == old(self).id(),
      old(self)@.stage is Asleep,
    ensures
      final(self).id() == old(self).id(),
      final(self)@ == (Sleep { stage: SleepStage::Awake, n_over: old(self)@.n_over + 1 }),
      final(news).instance_id() == old(news).instance_id() && final(news).value().len() == 0,
      final(seen).instance_id() == old(seen).instance_id(),
      final(seen).value() == (Seen { log: log.value(), queue: queue.value(), live: live.value(), ..old(seen).value() }),
  {
    use_type_invariant(&*self);
    self.sm.look_after_sleep(log, queue, live, news, seen, &mut self.state);
  }
}

/// The queue's log, for every thread.
pub tracked struct QueueLog {
  tracked sm: QueueSm::Instance,
  tracked log: Shared<AtomicInvariant<LogKey, LogHeld, QueueLogInv>>,
}

impl QueueLog {
  #[verifier::type_invariant]
  spec fn wf(self) -> bool {
    self.log@.constant().sm == self.sm.id() && self.log@.namespace() == 5
  }

  pub closed spec fn id(self) -> InstanceId {
    self.sm.id()
  }

  pub closed spec fn key(self) -> LogKey {
    self.log@.constant()
  }

  pub(super) proof fn new(tracked sm: QueueSm::Instance, tracked log: QueueSm::log, k: LogKey) -> (tracked r: Self)
    requires log.instance_id() == sm.id() && k.sm == sm.id() && log.value().len() == 0,
    ensures r.id() == sm.id() && r.key() == k,
  {
    let tracked held = LogHeld { log, receipts: Map::tracked_empty() };
    QueueLog { sm, log: Shared::new(AtomicInvariant::new(k, held, 5)) }
  }

  /// To open in the step in which a task joins.
  pub(super) proof fn inv(tracked &self) -> (tracked r: &AtomicInvariant<LogKey, LogHeld, QueueLogInv>)
    ensures r.constant() == self.key() && self.key().sm == self.id() && r.namespace() == 5,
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
}

}
