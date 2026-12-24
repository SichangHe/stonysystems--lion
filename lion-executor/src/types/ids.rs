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
    /// The IDs that the executor's log names as spawned, but not as finished. Each such task in the live task
    /// list has the token of its ID.
    #[sharding(set)] pub live: Set<TID>,
    /// What `live` is, for the executor.
    #[sharding(variable)] pub known: Set<TID>,
    /// The IDs that the executor's log names as spawned.
    #[sharding(variable)] pub logged: Set<TID>,
  }

  #[invariant]
  pub fn ids_are_unique(&self) -> bool {
    &&& self.fresh.disjoint(self.logged)
    &&& self.live.subset_of(self.logged)
    &&& self.live == self.known
    &&& forall |id: TID| #[trigger] self.fresh.contains(id) || #[trigger] self.logged.contains(id) ==> id < self.next
  }

  init! {
    initialize() {
      init next = 0;
      init fresh = Set::empty();
      init live = Set::empty();
      init known = Set::empty();
      init logged = Set::empty();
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
      add live += set {id};
      update known = pre.known.insert(id);
    }
  }

  transition! {
    finish(id: TID) {
      remove live -= set {id};
      update known = pre.known.remove(id);
    }
  }

  property! {
    live_is_known(id: TID) {
      have live >= set {id};
      assert(pre.known.contains(id));
    }
  }

  property! {
    fresh_is_not_live(id: TID, other: TID) {
      have fresh >= set {id};
      have live >= set {other};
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

  pub proof fn new() -> (tracked r: (Self, IdLog))
    ensures
      r.1.id() == r.0.id(),
      r.1@ == Set::<TID>::empty() && r.1.live() == Set::<TID>::empty(),
  {
    let tracked (Tracked(sm), Tracked(next), _, _, Tracked(known), Tracked(logged)) =
      IdSm::Instance::initialize();
    let ghost id = sm.id();
    let tracked sm2 = sm.clone();
    (IdSource { sm, next: Shared::new(AtomicInvariant::new(id, next, 3)) }, IdLog { sm: sm2, logged, known })
  }

  pub proof fn lemma_fresh_is_not_live(tracked &self, tracked fresh: &IdSm::fresh, tracked live: &IdSm::live)
    requires
      fresh.instance_id() == self.id(),
      live.instance_id() == self.id(),
    ensures
      fresh.element() != live.element(),
  {
    use_type_invariant(self);
    self.sm.fresh_is_not_live(fresh.element(), live.element(), fresh, live);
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

/// The IDs that the executor's log names as spawned, and those of them that it does not name as finished. The
/// executor has this.
pub tracked struct IdLog {
  tracked sm: IdSm::Instance,
  tracked logged: IdSm::logged,
  tracked known: IdSm::known,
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
    self.logged.instance_id() == self.sm.id() && self.known.instance_id() == self.sm.id()
  }

  pub closed spec fn id(self) -> InstanceId {
    self.sm.id()
  }

  /// The tasks that are not finished.
  pub closed spec fn live(self) -> Set<TID> {
    self.known.value()
  }

  /// The log is about to name `fresh` as spawned.
  pub proof fn log_spawn(tracked &mut self, tracked fresh: IdSm::fresh) -> (tracked r: IdSm::live)
    requires
      fresh.instance_id() == old(self).id(),
    ensures
      final(self).id() == old(self).id(),
      !old(self)@.contains(fresh.element()),
      final(self)@ == old(self)@.insert(fresh.element()),
      final(self).live() == old(self).live().insert(fresh.element()),
      r.instance_id() == old(self).id(),
      r.element() == fresh.element(),
  {
    use_type_invariant(&*self);
    self.sm.fresh_is_not_logged(fresh.element(), &fresh, &self.logged);
    self.sm.log_spawn(fresh.element(), fresh, &mut self.known, &mut self.logged)
  }

  pub proof fn lemma_live(tracked &self, tracked live: &IdSm::live)
    requires live.instance_id() == self.id(),
    ensures self.live().contains(live.element()),
  {
    use_type_invariant(self);
    self.sm.live_is_known(live.element(), live, &self.known);
  }

  /// The log is about to name the task as finished.
  pub proof fn finish(tracked &mut self, tracked live: IdSm::live)
    requires
      live.instance_id() == old(self).id(),
    ensures
      final(self).id() == old(self).id(),
      final(self)@ == old(self)@,
      old(self).live().contains(live.element()),
      final(self).live() == old(self).live().remove(live.element()),
  {
    self.lemma_live(&live);
    use_type_invariant(&*self);
    self.sm.finish(live.element(), live, &mut self.known);
  }
}

}
