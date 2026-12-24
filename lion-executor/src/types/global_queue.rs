//! The global queue, through which other threads hand tasks to the worker: a channel with a
//! ghost log of what joined it and what was taken (`lion_executor_spec::global_log`).
//!
//! The channel is trusted: `WakeCtx::send` and `GlobalReceiver::take` say what they write into the log.
//! It is `std::sync::mpsc`. An entry joins when its sender moves the tail of the channel's list,
//! a single atomic step. The receiver finds nothing only if the head has caught up with the
//! tail, and otherwise waits for the entry at the head to be written.
//!
//! The spawning thread also gives each task its ghost ID, see `IdSm`.

use lion_executor_spec::events::{How, Joined};
#[cfg(verus_keep_ghost)]
use lion_executor_spec::global_log::*;
#[cfg(not(verus_keep_ghost))]
use lion_executor_spec::global_log::{GlobalEvent, GlobalLog};
use lion_executor_spec::types::TID;
use verus_state_machines_macros::tokenized_state_machine;
use vstd::invariant::{AtomicInvariant, InvariantPredicate};
use vstd::open_atomic_invariant;
use vstd::multiset::Multiset;
use vstd::prelude::*;
use vstd::tokens::{ElementToken, InstanceId, ValueToken};
use super::task::{NewTask, Turn};
use super::task_state::Place;
use super::task_state::Shared;
use super::waker::CtxIds;

verus! {

/// What goes into the global queue.
pub enum Arrival {
  New(NewTask),
  /// From the thread that won the wake.
  Woken(Turn),
  /// From the worker: the task goes on later.
  Yielded(Turn),
}

impl Arrival {
  pub open spec fn entry(self) -> Joined {
    match self {
      Arrival::New(new) => Joined { id: new.id(), how: How::Spawned },
      Arrival::Woken(turn) => Joined { id: turn.id(), how: How::Woken },
      Arrival::Yielded(turn) => Joined { id: turn.id(), how: How::Yielded },
    }
  }

  /// A wake or a yield brings the task's ticket.
  pub open spec fn ok(self) -> bool {
    match self {
      Arrival::New(_) => true,
      Arrival::Woken(turn) => turn.holder() == Some(Place::Sent),
      Arrival::Yielded(turn) => turn.holder() == Some(Place::Yielded),
    }
  }

  pub open spec fn ctx_ids(self) -> CtxIds {
    match self {
      Arrival::New(new) => new.ctx_ids(),
      Arrival::Woken(turn) => turn.ctx_ids(),
      Arrival::Yielded(turn) => turn.ctx_ids(),
    }
  }
}

pub open spec fn entry_of(arrival: Option<Arrival>) -> Option<Joined> {
  match arrival {
    Some(arrival) => Some(arrival.entry()),
    None => None,
  }
}

/// Other threads did all this.
pub open spec fn by_others(g: GlobalLog) -> bool {
  forall |i: int| 0 <= i < g.len() ==> (#[trigger] g[i]) is Joined || g[i] is Waking
}

/// `after` is `before`, then what other threads did meanwhile, then one look that found `found`.
pub open spec fn looked(before: GlobalLog, after: GlobalLog, found: Option<Joined>) -> bool {
  exists |others: GlobalLog| {
    let mid = before + others;
    let queue = global_queue(mid);
    #[trigger] by_others(others) && match found {
      Some(entry) => queue.len() > 0 && queue[0] == entry && after == mid.push(GlobalEvent::Taken(entry)),
      None => queue.len() == 0 && after == mid.push(GlobalEvent::FoundEmpty),
    }
  }
}

/// `after` is `before`, then what other threads did meanwhile, then `entry`, which the worker
/// itself sent.
pub open spec fn sent_own(before: GlobalLog, after: GlobalLog, entry: Joined) -> bool {
  exists |others: GlobalLog| #[trigger] by_others(others)
    && after == (before + others).push(GlobalEvent::Joined(entry))
}

tokenized_state_machine! {
GlobalSm {
  fields {
    /// The whole log, in `WakeLog`. What joins and what is taken is written by trusted code only.
    #[sharding(variable)] pub log: GlobalLog,
    /// The log up to what the worker did last. The worker has this one.
    #[sharding(variable)] pub seen: GlobalLog,
    /// What the senders know: at this index of the log, this entry joined.
    #[sharding(persistent_map)] pub sent: Map<nat, Joined>,
    /// What those who won a wake know.
    #[sharding(persistent_map)] pub waking: Map<nat, TID>,
  }

  #[invariant]
  pub fn sent_is_logged(&self) -> bool {
    forall |i: nat| #[trigger] self.sent.dom().contains(i) ==>
      i < self.log.len() && self.log[i as int] == GlobalEvent::Joined(self.sent[i])
  }

  #[invariant]
  pub fn waking_is_logged(&self) -> bool {
    forall |i: nat| #[trigger] self.waking.dom().contains(i) ==>
      i < self.log.len() && self.log[i as int] == GlobalEvent::Waking(self.waking[i])
  }

  #[invariant]
  pub fn seen_is_logged(&self) -> bool {
    self.seen.is_prefix_of(self.log)
  }

  #[invariant]
  pub fn only_others_since(&self) -> bool {
    forall |i: int| self.seen.len() <= i < self.log.len() ==>
      (#[trigger] self.log[i]) is Joined || self.log[i] is Waking
  }

  init! {
    initialize() {
      init log = Seq::empty();
      init seen = Seq::empty();
      init sent = Map::empty();
      init waking = Map::empty();
    }
  }

  transition! {
    wake(tid: TID) {
      update log = pre.log.push(GlobalEvent::Waking(tid));
      add waking (union)= [pre.log.len() => tid];
    }
  }

  transition! {
    send(entry: Joined) {
      update log = pre.log.push(GlobalEvent::Joined(entry));
      add sent (union)= [pre.log.len() => entry];
    }
  }

  transition! {
    take(entry: Joined) {
      require(global_queue(pre.log).len() > 0 && global_queue(pre.log)[0] == entry);
      update log = pre.log.push(GlobalEvent::Taken(entry));
      update seen = pre.log.push(GlobalEvent::Taken(entry));
    }
  }

  transition! {
    find_empty() {
      require(global_queue(pre.log).len() == 0);
      update log = pre.log.push(GlobalEvent::FoundEmpty);
      update seen = pre.log.push(GlobalEvent::FoundEmpty);
    }
  }

  /// The worker knows its own entry, and what happened before.
  transition! {
    see_own(i: nat, entry: Joined) {
      have sent >= [i => entry];
      require(pre.seen.len() <= i);
      birds_eye let log = pre.log;
      assert(i < log.len() && log[i as int] == GlobalEvent::Joined(entry));
      assert(pre.seen.is_prefix_of(log));
      assert(forall |j: int| pre.seen.len() <= j < log.len() ==>
        (#[trigger] log[j]) is Joined || log[j] is Waking);
      update seen = log.take(i as int + 1);
    }
  }

  #[inductive(initialize)] fn initialize_inductive(post: Self) { }
  #[inductive(see_own)] fn see_own_inductive(pre: Self, post: Self, i: nat, entry: Joined) { }
  #[inductive(wake)] fn wake_inductive(pre: Self, post: Self, tid: TID) { }
  #[inductive(send)] fn send_inductive(pre: Self, post: Self, entry: Joined) { }
  #[inductive(take)] fn take_inductive(pre: Self, post: Self, entry: Joined) { }
  #[inductive(find_empty)] fn find_empty_inductive(pre: Self, post: Self) { }
}
}

/// The global queue's log as the worker knows it.
pub tracked struct GlobalView {
  tracked sm: GlobalSm::Instance,
  tracked seen: GlobalSm::seen,
}

impl View for GlobalView {
  type V = GlobalLog;

  closed spec fn view(&self) -> GlobalLog {
    self.seen.value()
  }
}

impl GlobalView {
  #[verifier::type_invariant]
  spec fn wf(self) -> bool {
    self.seen.instance_id() == self.sm.id()
  }

  pub closed spec fn id(self) -> InstanceId {
    self.sm.id()
  }

  /// Of the global queue that `WakeCtx::from_parts` makes.
  pub proof fn new() -> (tracked r: (Self, WakeLog))
    ensures r.0@ == GlobalLog::empty() && r.1.id() == r.0.id(),
  {
    let tracked (Tracked(sm), Tracked(log), Tracked(seen), _, _) = GlobalSm::Instance::initialize();
    let ghost id = sm.id();
    let tracked sm2 = sm.clone();
    (GlobalView { sm, seen }, WakeLog { sm: sm2, log: Shared::new(AtomicInvariant::new(id, log, 5)) })
  }

  /// `sent` is of an entry that the worker sent after all that it had seen.
  pub proof fn see_own(tracked &mut self, tracked sent: GlobalSm::sent)
    requires
      sent.instance_id() == old(self).id(),
      sent.key() >= old(self)@.len(),
    ensures
      final(self).id() == old(self).id(),
      sent_own(old(self)@, final(self)@, sent.value()),
  {
    use_type_invariant(&*self);
    let before = self.seen.value();
    self.sm.see_own(sent.key(), sent.value(), &mut self.seen, &sent);
    let after = self.seen.value();
    let others = after.subrange(before.len() as int, after.len() - 1);
    assert(by_others(others));
    assert(after =~= (before + others).push(GlobalEvent::Joined(sent.value())));
  }
}

pub struct GlobalLogInv;

impl InvariantPredicate<InstanceId, GlobalSm::log> for GlobalLogInv {
  open spec fn inv(k: InstanceId, v: GlobalSm::log) -> bool {
    v.instance_id() == k
  }
}

/// The log of the global queue, for every thread: whoever wins a wake writes `Waking` there. The
/// trusted functions of the channel write the other events.
pub tracked struct WakeLog {
  tracked sm: GlobalSm::Instance,
  tracked log: Shared<AtomicInvariant<InstanceId, GlobalSm::log, GlobalLogInv>>,
}

impl WakeLog {
  #[verifier::type_invariant]
  spec fn wf(self) -> bool {
    self.log@.constant() == self.sm.id() && self.log@.namespace() == 5
  }

  pub closed spec fn id(self) -> InstanceId {
    self.sm.id()
  }

  /// To open in the step that wins a wake.
  pub(super) proof fn inv(tracked &self) -> (tracked r: &AtomicInvariant<InstanceId, GlobalSm::log, GlobalLogInv>)
    ensures r.constant() == self.id() && r.namespace() == 5,
  {
    use_type_invariant(self);
    self.log.borrow()
  }

  pub(super) proof fn wake(tracked &self, tid: TID, tracked log: &mut GlobalSm::log) -> (tracked r: GlobalSm::waking)
    requires
      old(log).instance_id() == self.id(),
    ensures
      final(log).instance_id() == self.id(),
      final(log).value() == old(log).value().push(GlobalEvent::Waking(tid)),
      r.instance_id() == self.id() && r.value() == tid,
  {
    use_type_invariant(self);
    self.sm.wake(tid, log)
  }
}

tokenized_state_machine! {
IdSm {
  fields {
    #[sharding(variable)] pub next: TID,
    /// The IDs of new tasks whose spawn no executor log names yet.
    #[sharding(set)] pub fresh: Set<TID>,
    /// The IDs that the executor's log names as spawned, but whose tasks still wait in the local
    /// queue for their first poll.
    #[sharding(set)] pub waiting: Set<TID>,
    /// The IDs that the executor's log names as spawned.
    #[sharding(variable)] pub logged: Set<TID>,
    /// The IDs of `LiveTasks`.
    #[sharding(variable)] pub live: Set<TID>,
    /// The tasks that yielded and are in the global queue, as `LiveTasks` knows it.
    #[sharding(variable)] pub yielded: Multiset<TID>,
    /// The task's own proof of that.
    #[sharding(multiset)] pub yield_slots: Multiset<TID>,
  }

  #[invariant]
  pub fn ids_are_unique(&self) -> bool {
    &&& self.fresh.disjoint(self.logged)
    &&& self.live.subset_of(self.logged)
    &&& self.waiting.subset_of(self.logged)
    &&& self.waiting.disjoint(self.live)
    &&& forall |id: TID| #[trigger] self.fresh.contains(id) || #[trigger] self.logged.contains(id) ==> id < self.next
  }

  #[invariant]
  pub fn slots_agree(&self) -> bool {
    self.yielded == self.yield_slots
  }

  init! {
    initialize() {
      init next = 0;
      init yielded = Multiset::empty();
      init yield_slots = Multiset::empty();
      init waiting = Set::empty();
      init fresh = Set::empty();
      init logged = Set::empty();
      init live = Set::empty();
    }
  }

  transition! {
    spawn() {
      update next = pre.next + 1;
      add fresh += set {pre.next};
    }
  }

  transition! {
    log_spawn(id: TID) {
      remove fresh -= set {id};
      update logged = pre.logged.insert(id);
      add waiting += set {id};
    }
  }

  transition! {
    accept(id: TID) {
      remove waiting -= set {id};
      update live = pre.live.insert(id);
    }
  }

  transition! {
    begin_yield(id: TID) {
      update yielded = pre.yielded.insert(id);
      add yield_slots += {id};
    }
  }

  transition! {
    end_yield(id: TID) {
      remove yield_slots -= {id};
      assert(pre.yielded.count(id) > 0);
      update yielded = pre.yielded.remove(id);
    }
  }

  transition! {
    finish(id: TID) {
      require(pre.live.contains(id));
      update live = pre.live.remove(id);
    }
  }

  property! {
    waiting_is_logged(id: TID) {
      have waiting >= set {id};
      assert(pre.logged.contains(id));
    }
  }

  property! {
    waiting_is_not_live(id: TID) {
      have waiting >= set {id};
      assert(!pre.live.contains(id));
    }
  }

  property! {
    fresh_is_not_waiting(id: TID, other: TID) {
      have fresh >= set {id};
      have waiting >= set {other};
      assert(id != other);
    }
  }

  property! {
    fresh_is_not_logged(id: TID) {
      have fresh >= set {id};
      assert(!pre.logged.contains(id));
    }
  }

  #[inductive(initialize)] fn initialize_inductive(post: Self) { }
  #[inductive(spawn)] fn spawn_inductive(pre: Self, post: Self) { }
  #[inductive(log_spawn)] fn log_spawn_inductive(pre: Self, post: Self, id: TID) { }
  #[inductive(accept)] fn accept_inductive(pre: Self, post: Self, id: TID) { }
  #[inductive(begin_yield)] fn begin_yield_inductive(pre: Self, post: Self, id: TID) {
    assert(post.yielded =~= post.yield_slots);
  }
  #[inductive(end_yield)] fn end_yield_inductive(pre: Self, post: Self, id: TID) {
    assert(pre.yield_slots.count(id) > 0);
    assert(post.yielded =~= post.yield_slots);
  }
  #[inductive(finish)] fn finish_inductive(pre: Self, post: Self, id: TID) { }
}
}

pub struct NextIdInv;

impl InvariantPredicate<InstanceId, IdSm::next> for NextIdInv {
  open spec fn inv(k: InstanceId, v: IdSm::next) -> bool {
    v.instance_id() == k
  }
}

/// Lets any thread give a new task its ID. All ghost: there is no counter at run time.
pub tracked struct IdSource {
  tracked sm: IdSm::Instance,
  tracked next: Shared<AtomicInvariant<InstanceId, IdSm::next, NextIdInv>>,
}

impl IdSource {
  #[verifier::type_invariant]
  spec fn wf(self) -> bool {
    self.next@.constant() == self.sm.id() && self.next@.namespace() == 3
  }

  pub closed spec fn id(self) -> InstanceId {
    self.sm.id()
  }

  pub proof fn new() -> (tracked r: (Self, IdLog, LiveIds))
    ensures
      r.1.id() == r.0.id() && r.1@ == Set::<TID>::empty(),
      r.2.yielded() == Multiset::<TID>::empty(),
      r.2.wf() && r.2.id() == r.0.id() && r.2@ == Set::<TID>::empty(),
  {
    let tracked (Tracked(sm), Tracked(next), _, _, Tracked(logged), Tracked(live), Tracked(yielded), _) =
      IdSm::Instance::initialize();
    let ghost id = sm.id();
    let tracked (sm2, sm3) = (sm.clone(), sm.clone());
    (
      IdSource { sm, next: Shared::new(AtomicInvariant::new(id, next, 3)) },
      IdLog { sm: sm2, logged },
      LiveIds { sm: sm3, live, yielded },
    )
  }

  pub proof fn dup(tracked &self) -> (tracked r: Self)
    ensures r.id() == self.id(),
  {
    use_type_invariant(self);
    IdSource { sm: self.sm.clone(), next: self.next.clone() }
  }

  pub proof fn lemma_fresh_is_not_waiting(tracked &self, tracked fresh: &IdSm::fresh, tracked waiting: &IdSm::waiting)
    requires
      fresh.instance_id() == self.id(),
      waiting.instance_id() == self.id(),
    ensures
      fresh.element() != waiting.element(),
  {
    use_type_invariant(self);
    self.sm.fresh_is_not_waiting(fresh.element(), waiting.element(), fresh, waiting);
  }

  /// An ID that no other task has or gets.
  pub fn fresh(Tracked(source): Tracked<&IdSource>) -> (r: (Ghost<TID>, Tracked<IdSm::fresh>))
    ensures
      r.1@.instance_id() == source.id(),
      r.1@.element() == r.0@,
  {
    proof { use_type_invariant(source); }
    let ghost mut id = 0;
    let tracked mut fresh = None;
    open_atomic_invariant!(source.next.borrow() => next => {
      proof {
        id = next.value();
        fresh = Some(source.sm.spawn(&mut next));
      }
    });
    (Ghost(id), Tracked(fresh.tracked_unwrap()))
  }
}

/// The IDs that the executor's log names as spawned. The executor has this.
pub tracked struct IdLog {
  tracked sm: IdSm::Instance,
  tracked logged: IdSm::logged,
}

impl View for IdLog {
  type V = Set<TID>;

  closed spec fn view(&self) -> Set<TID> {
    self.logged.value()
  }
}

impl IdLog {
  #[verifier::type_invariant]
  spec fn wf(self) -> bool {
    self.logged.instance_id() == self.sm.id()
  }

  pub closed spec fn id(self) -> InstanceId {
    self.sm.id()
  }

  /// The log is about to name `fresh` as spawned.
  pub proof fn log_spawn(tracked &mut self, tracked fresh: IdSm::fresh) -> (tracked r: IdSm::waiting)
    requires
      fresh.instance_id() == old(self).id(),
    ensures
      final(self).id() == old(self).id(),
      !old(self)@.contains(fresh.element()),
      final(self)@ == old(self)@.insert(fresh.element()),
      r.instance_id() == old(self).id(),
      r.element() == fresh.element(),
  {
    use_type_invariant(&*self);
    self.sm.fresh_is_not_logged(fresh.element(), &fresh, &self.logged);
    self.sm.log_spawn(fresh.element(), fresh, &mut self.logged)
  }

  pub proof fn lemma_waiting(tracked &self, tracked waiting: &IdSm::waiting)
    requires waiting.instance_id() == self.id(),
    ensures self@.contains(waiting.element()),
  {
    use_type_invariant(self);
    self.sm.waiting_is_logged(waiting.element(), waiting, &self.logged);
  }

}

/// The IDs of `LiveTasks`, which has this, and which of them yielded.
pub tracked struct LiveIds {
  tracked sm: IdSm::Instance,
  tracked live: IdSm::live,
  tracked yielded: IdSm::yielded,
}

impl View for LiveIds {
  type V = Set<TID>;

  closed spec fn view(&self) -> Set<TID> {
    self.live.value()
  }
}

impl LiveIds {
  pub closed spec fn wf(self) -> bool {
    &&& self.live.instance_id() == self.sm.id() && self.yielded.instance_id() == self.sm.id()
  }

  pub closed spec fn id(self) -> InstanceId {
    self.sm.id()
  }

  /// The tasks that yielded and are in the global queue.
  pub closed spec fn yielded(self) -> Multiset<TID> {
    self.yielded.value()
  }

  pub proof fn begin_yield(tracked &mut self, id: TID) -> (tracked r: IdSm::yield_slots)
    requires
      old(self).wf(),
    ensures
      final(self).wf(),
      final(self).id() == old(self).id() && final(self)@ == old(self)@,
      final(self).yielded() == old(self).yielded().insert(id),
      r.instance_id() == old(self).id() && r.element() == id,
  {
    self.sm.begin_yield(id, &mut self.yielded)
  }

  pub proof fn end_yield(tracked &mut self, tracked slot: IdSm::yield_slots)
    requires
      old(self).wf(),
      slot.instance_id() == old(self).id(),
    ensures
      final(self).wf(),
      final(self).id() == old(self).id() && final(self)@ == old(self)@,
      old(self).yielded().count(slot.element()) > 0,
      final(self).yielded() == old(self).yielded().remove(slot.element()),
  {
    self.sm.end_yield(slot.element(), &mut self.yielded, slot);
  }

  pub proof fn accept(tracked &mut self, tracked waiting: IdSm::waiting)
    requires
      old(self).wf(),
      waiting.instance_id() == old(self).id(),
    ensures
      final(self).wf(),
      final(self).yielded() == old(self).yielded(),
      final(self).id() == old(self).id(),
      !old(self)@.contains(waiting.element()),
      final(self)@ == old(self)@.insert(waiting.element()),
  {
    self.lemma_waiting(&waiting);
    self.sm.accept(waiting.element(), waiting, &mut self.live);
  }

  pub proof fn lemma_waiting(tracked &self, tracked waiting: &IdSm::waiting)
    requires self.wf() && waiting.instance_id() == self.id(),
    ensures !self@.contains(waiting.element()),
  {
    self.sm.waiting_is_not_live(waiting.element(), waiting, &self.live);
  }

  pub proof fn finish(tracked &mut self, id: TID)
    requires
      old(self).wf(),
      old(self)@.contains(id),
    ensures
      final(self).wf(),
      final(self).yielded() == old(self).yielded(),
      final(self).id() == old(self).id(),
      final(self)@ == old(self)@.remove(id),
  {
    self.sm.finish(id, &mut self.live);
  }
}

}
