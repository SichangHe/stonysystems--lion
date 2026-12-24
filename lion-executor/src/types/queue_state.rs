//! What the proofs know about the queue of one executor: its log, which every thread writes, and
//! what waits in it.
//!
//! - `Joined` goes into the log while the thread holds the lock, together with the entry in the queue. So the order in the
//!   log is the order in the queue.
//! - The executor copies what is new into its own log each time it looks, and it looks each time it
//!   has the lock.

#[cfg(verus_keep_ghost)]
use lion_executor_spec::events::is_steal;
use lion_executor_spec::events::{How, Joined, QueueEvent};
#[cfg(verus_keep_ghost)]
use lion_executor_spec::fifo_queue::queue_after;
use verus_state_machines_macros::tokenized_state_machine;
use vstd::invariant::{AtomicInvariant, InvariantPredicate};
use vstd::prelude::*;
use vstd::tokens::{InstanceId, KeyValueToken, ValueToken};
use super::task_state::{HeaderPerm, Shared};
use super::TID;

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
  if let QueueEvent::Joined(Joined { id, how: How::Spawned }) = e { live.insert(id) } else { live }
}

pub open spec fn live_after_news(live: Set<TID>, news: Seq<QueueEvent>) -> Set<TID>
  decreases news.len(),
{
  if news.len() == 0 { live } else { live_after(live_after_news(live, news.drop_last()), news.last()) }
}

/// Other threads may do this to a queue. Nobody steals yet.
pub open spec fn is_from_others(e: QueueEvent) -> bool {
  !(e is FoundEmpty) && !is_steal(e)
}

pub open spec fn all_from_others(news: Seq<QueueEvent>) -> bool {
  forall |i: int| 0 <= i < news.len() ==> is_from_others(#[trigger] news[i])
}

/// The live tasks are the old ones and the new.
pub proof fn lemma_live_after_news(live: Set<TID>, news: Seq<QueueEvent>)
  ensures
    forall |id: TID| #[trigger] live_after_news(live, news).contains(id) <==> live.contains(id) || spawned_in(news, id),
  decreases news.len(),
{
  if news.len() > 0 {
    let (rest, e) = (news.drop_last(), news.last());
    lemma_live_after_news(live, rest);
    assert forall |id: TID| #[trigger] live_after_news(live, news).contains(id) <==> live.contains(id) || spawned_in(news, id) by {
      spawned_one_more(news, e, id);
      assert(live_after_news(live, rest).contains(id) <==> live.contains(id) || spawned_in(rest, id));
    }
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

/// The queue and its log, as the executor last saw them. It took out some tasks since, always the first.
pub ghost struct Seen {
  pub log: Seq<QueueEvent>,
  /// What waited, first to last.
  pub queue: Seq<TID>,
  /// All unfinished tasks of the worker.
  pub live: Set<TID>,
  /// The task that the executor took out for a poll which it has not ended yet.
  pub polling: Option<HeaderPerm>,
}

impl Seen {
  pub open spec fn empty() -> Seen {
    Seen { log: Seq::empty(), queue: Seq::empty(), live: Set::empty(), polling: None }
  }

  /// What came into the log after `old`.
  pub open spec fn news(self, old: Seen) -> Seq<QueueEvent> {
    self.log.skip(old.log.len() as int)
  }

  /// The log says all that others did since `old`.
  pub open spec fn extends(self, old: Seen) -> bool {
    let news = self.news(old);
    &&& self.log == old.log + news
    &&& self.polling == old.polling
    &&& self.queue == queue_after_news(old.queue, news)
    &&& self.live == live_after_news(old.live, news)
    &&& all_from_others(news)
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
    /// Held by the executor. It must go through all the stages for each sleep. It may wait only if it
    /// found nothing to do after it said that it will sleep.
    #[sharding(variable)] pub sleep: Sleep,
  }

  #[invariant]
  pub fn news_since_seen(&self) -> bool {
    &&& self.log == self.seen.log + self.news
    &&& self.queue == queue_after_news(self.seen.queue, self.news)
    &&& self.live == live_after_news(self.seen.live, self.news)
    &&& all_from_others(self.news)
  }

  #[invariant]
  pub fn polling_agrees(&self) -> bool {
    &&& self.polling == self.seen.polling
    // The executor took it out after a look.
    &&& self.polling matches Some(h) ==> self.live.contains(id_of(h)) && !spawned_in(self.news, id_of(h))
  }

  #[invariant]
  pub fn tokens_are_logged(&self) -> bool {
    forall |i: nat| #[trigger] self.joined.dom().contains(i) ==>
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
      init live = Set::empty();
      init news = Seq::empty();
      init polling = None;
      init seen = Seen::empty();
      init joined = Map::empty();
      init logged = Set::empty();
      init sleep = Sleep { stage: SleepStage::Awake, n_over: 0 };
    }
  }

  transition! {
    join(j: Joined) {
      require(j.how is Spawned ==> !pre.live.contains(j.id));
      let e = QueueEvent::Joined(j);
      update log = pre.log.push(e);
      update queue = pre.queue.push(j.id);
      update live = live_after(pre.live, e);
      update news = pre.news.push(e);
      add joined (union)= [pre.log.len() => j];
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

  transition! {
    take_first(h: HeaderPerm) {
      require(pre.news.len() == 0 && pre.polling is None);
      require(pre.queue.len() > 0 && pre.queue[0] == id_of(h) && pre.live.contains(id_of(h)));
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
  #[inductive(note_log)] fn note_log_inductive(pre: Self, post: Self) { }
  #[inductive(look)] fn look_inductive(pre: Self, post: Self) { assert(post.log =~= post.seen.log + post.news); }
  #[inductive(say_asleep)] fn say_asleep_inductive(pre: Self, post: Self) { }
  #[inductive(look_before_sleep)] fn look_before_sleep_inductive(pre: Self, post: Self) { }
  #[inductive(look_at_block_on)] fn look_at_block_on_inductive(pre: Self, post: Self, woken: bool) { }
  #[inductive(fall_asleep)] fn fall_asleep_inductive(pre: Self, post: Self, wait: bool) { }
  #[inductive(back_from_reactor)] fn back_from_reactor_inductive(pre: Self, post: Self) { }
  #[inductive(look_after_sleep)] fn look_after_sleep_inductive(pre: Self, post: Self) { assert(post.log =~= post.seen.log + post.news); }
  #[inductive(take_first)] fn take_first_inductive(pre: Self, post: Self, h: HeaderPerm) { }
  #[inductive(finish)] fn finish_inductive(pre: Self, post: Self) {
    lemma_live_after_news(pre.seen.live, pre.news);
    lemma_live_after_news(post.seen.live, pre.news);
    assert(post.live =~= live_after_news(post.seen.live, post.news));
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

  /// To open in the step in which a task joins.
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
}

}
