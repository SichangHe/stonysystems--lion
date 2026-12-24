//! The ghost IDs by which the logs name tasks. The spawning thread gives each task one. All workers of a runtime are to share
//! the source, so that an ID alone names a task.

use lion_executor_spec::types::TID;
use verus_state_machines_macros::tokenized_state_machine;
use vstd::invariant::{AtomicInvariant, InvariantPredicate};
use vstd::open_atomic_invariant;
use vstd::prelude::*;
use vstd::tokens::{ElementToken, InstanceId, SetToken, ValueToken};
use super::task_state::Shared;

verus! {

tokenized_state_machine! {
IdSm {
  fields {
    #[sharding(variable)] pub next: TID,
    /// Goes with the task. Whoever has it knows that no other task has this ID.
    #[sharding(set)] pub owned: Set<TID>,
    /// The right to name the task as spawned to a log. Stays with the queue in which the task was spawned.
    #[sharding(set)] pub fresh: Set<TID>,
    /// Some executor's log names the task as spawned.
    #[sharding(persistent_set)] pub logged: Set<TID>,
  }

  #[invariant]
  pub fn ids_are_unique(&self) -> bool {
    &&& forall |id: TID| #[trigger] self.owned.contains(id) ==> id < self.next
    &&& forall |id: TID| #[trigger] self.fresh.contains(id) ==> id < self.next && !self.logged.contains(id)
    &&& forall |id: TID| #[trigger] self.logged.contains(id) ==> id < self.next
  }

  init! {
    initialize() {
      init next = 0;
      init owned = Set::empty();
      init fresh = Set::empty();
      init logged = Set::empty();
    }
  }

  transition! {
    spawn() {
      update next = pre.next + 1;
      add owned += set {pre.next};
      add fresh += set {pre.next};
    }
  }

  transition! {
    log_spawns(ids: Set<TID>) {
      remove fresh -= (ids);
      add logged (union)= (ids);
    }
  }

  property! {
    fresh_is_not_logged(id: TID) {
      have fresh >= set {id};
      have logged >= set {id};
      assert(false);
    }
  }

  #[inductive(initialize)] fn initialize_inductive(post: Self) { }
  #[inductive(spawn)] fn spawn_inductive(pre: Self, post: Self) { }
  #[inductive(log_spawns)] fn log_spawns_inductive(pre: Self, post: Self, ids: Set<TID>) { }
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

  pub proof fn new() -> (tracked r: Self)
  {
    let tracked (Tracked(sm), Tracked(next), _, _, _) = IdSm::Instance::initialize();
    let ghost id = sm.id();
    IdSource { sm, next: Shared::new(AtomicInvariant::new(id, next, 3)) }
  }

  /// For an executor whose log names no task yet.
  pub proof fn new_log(tracked &self) -> (tracked r: IdLog)
    ensures r.id() == self.id() && r@ == Set::<TID>::empty(),
  {
    let tracked r = IdLog { sm: self.sm.clone(), logged: Map::tracked_empty() };
    assert(r@ =~= Set::<TID>::empty());
    r
  }

  /// An ID that no other task has or gets.
  pub fn fresh(Tracked(source): Tracked<&IdSource>) -> (r: (Ghost<TID>, Tracked<IdSm::owned>, Tracked<IdSm::fresh>))
    ensures
      r.1@.instance_id() == source.id() && r.2@.instance_id() == source.id(),
      r.1@.element() == r.0@ && r.2@.element() == r.0@,
  {
    proof { use_type_invariant(source); }
    let ghost mut id = 0;
    let tracked mut tokens = None;
    open_atomic_invariant!(source.next.borrow() => next => {
      proof {
        id = next.value();
        tokens = Some(source.sm.spawn(&mut next));
      }
    });
    let tracked (Tracked(owned), Tracked(fresh)) = tokens.tracked_unwrap();
    (Ghost(id), Tracked(owned), Tracked(fresh))
  }
}

/// The IDs that the executor's log names as spawned. The executor has this.
pub tracked struct IdLog {
  tracked sm: IdSm::Instance,
  tracked logged: Map<TID, IdSm::logged>,
}

impl View for IdLog {
  type V = Set<TID>;

  closed spec fn view(&self) -> Set<TID> {
    self.logged.dom()
  }
}

impl IdLog {
  #[verifier::type_invariant]
  spec fn wf(self) -> bool {
    forall |id: TID| #[trigger] self.logged.contains_key(id) ==>
      self.logged[id].instance_id() == self.sm.id() && self.logged[id].element() == id
  }

  pub closed spec fn id(self) -> InstanceId {
    self.sm.id()
  }

  /// The log is about to name all of `fresh` as spawned. No log did so before.
  pub proof fn log_spawns(tracked &mut self, tracked fresh: SetToken<TID, IdSm::fresh>)
    requires
      fresh.instance_id() == old(self).id(),
    ensures
      final(self).id() == old(self).id(),
      final(self)@ == old(self)@.union(fresh.set()),
      forall |id: TID| #[trigger] fresh.set().contains(id) ==> !old(self)@.contains(id),
  {
    use_type_invariant(&*self);
    let ids = fresh.set();
    let tracked fresh = fresh.into_map();
    if exists |id: TID| #[trigger] ids.contains(id) && self@.contains(id) {
      let id = choose |id: TID| #[trigger] ids.contains(id) && self@.contains(id);
      self.sm.fresh_is_not_logged(id, fresh.tracked_borrow(id), self.logged.tracked_borrow(id));
    }
    let tracked fresh = SetToken::from_map(self.sm.id(), fresh);
    let tracked logged = self.sm.log_spawns(ids, fresh);
    self.logged.tracked_union_prefer_right(logged.into_map());
    assert(self@ =~= old(self)@.union(ids));
  }
}

}
