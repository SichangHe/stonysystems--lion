//! The ghost IDs by which the logs name tasks. The spawning thread gives each task one.

use lion_executor_spec::types::TID;
use verus_state_machines_macros::tokenized_state_machine;
use vstd::invariant::{AtomicInvariant, InvariantPredicate};
use vstd::open_atomic_invariant;
use vstd::prelude::*;
use vstd::tokens::{ElementToken, InstanceId, ValueToken};
use super::task_state::Shared;

verus! {

tokenized_state_machine! {
IdSm {
  fields {
    #[sharding(variable)] pub next: TID,
    /// The IDs of new tasks whose spawn no executor log names yet.
    #[sharding(set)] pub fresh: Set<TID>,
    /// The IDs that the executor's log names as spawned, but whose tasks still wait in the
    /// queue for their first poll.
    #[sharding(set)] pub waiting: Set<TID>,
    /// The IDs that the executor's log names as spawned.
    #[sharding(variable)] pub logged: Set<TID>,
    /// The IDs of `LiveTasks`.
    #[sharding(variable)] pub live: Set<TID>,
  }

  #[invariant]
  pub fn ids_are_unique(&self) -> bool {
    &&& self.fresh.disjoint(self.logged)
    &&& self.live.subset_of(self.logged)
    &&& self.waiting.subset_of(self.logged)
    &&& self.waiting.disjoint(self.live)
    &&& forall |id: TID| #[trigger] self.fresh.contains(id) || #[trigger] self.logged.contains(id) ==> id < self.next
  }

  init! {
    initialize() {
      init next = 0;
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
      r.2.wf() && r.2.id() == r.0.id() && r.2@ == Set::<TID>::empty(),
  {
    let tracked (Tracked(sm), Tracked(next), _, _, Tracked(logged), Tracked(live)) =
      IdSm::Instance::initialize();
    let ghost id = sm.id();
    let tracked (sm2, sm3) = (sm.clone(), sm.clone());
    (
      IdSource { sm, next: Shared::new(AtomicInvariant::new(id, next, 3)) },
      IdLog { sm: sm2, logged },
      LiveIds { sm: sm3, live },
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

/// The IDs of `LiveTasks`, which has this.
pub tracked struct LiveIds {
  tracked sm: IdSm::Instance,
  tracked live: IdSm::live,
}

impl View for LiveIds {
  type V = Set<TID>;

  closed spec fn view(&self) -> Set<TID> {
    self.live.value()
  }
}

impl LiveIds {
  pub closed spec fn wf(self) -> bool {
    self.live.instance_id() == self.sm.id()
  }

  pub closed spec fn id(self) -> InstanceId {
    self.sm.id()
  }

  pub proof fn accept(tracked &mut self, tracked waiting: IdSm::waiting)
    requires
      old(self).wf(),
      waiting.instance_id() == old(self).id(),
    ensures
      final(self).wf(),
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
      final(self).id() == old(self).id(),
      final(self)@ == old(self)@.remove(id),
  {
    self.sm.finish(id, &mut self.live);
  }
}

}
