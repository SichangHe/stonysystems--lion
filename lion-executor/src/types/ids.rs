//! The ghost IDs by which the logs name tasks. The spawning thread gives each task one. All workers of a runtime share
//! the source, so that an ID alone names a task.

use lion_executor_spec::types::TID;
use verus_state_machines_macros::tokenized_state_machine;
use vstd::invariant::{AtomicInvariant, InvariantPredicate};
use vstd::open_atomic_invariant;
use vstd::prelude::*;
use vstd::tokens::{ElementToken, InstanceId, SetToken, ValueToken};
use super::table::RuntimeIds;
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
    /// Some executor's log names the task as finished.
    #[sharding(persistent_set)] pub done: Set<TID>,
    /// Once. Whoever has it may say which runtime this source is for.
    #[sharding(option)] pub unnamed: Option<()>,
    /// That runtime. So two tables with this source are the same.
    #[sharding(persistent_option)] pub runtime: Option<RuntimeIds>,
  }

  #[invariant]
  pub fn ids_are_unique(&self) -> bool {
    &&& forall |id: TID| #[trigger] self.owned.contains(id) ==> id < self.next && !self.done.contains(id)
    &&& forall |id: TID| #[trigger] self.fresh.contains(id) ==> id < self.next && !self.logged.contains(id)
    &&& forall |id: TID| #[trigger] self.logged.contains(id) ==> id < self.next
    &&& forall |id: TID| #[trigger] self.done.contains(id) ==> id < self.next
  }

  #[invariant]
  pub fn named_once(&self) -> bool {
    self.unnamed is Some ==> self.runtime is None
  }

  init! {
    initialize() {
      init next = 0;
      init owned = Set::empty();
      init fresh = Set::empty();
      init logged = Set::empty();
      init done = Set::empty();
      init unnamed = Some(());
      init runtime = None;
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

  /// The last poll of the task is over, and its executor's log says so.
  transition! {
    finish(id: TID) {
      remove owned -= set {id};
      add done (union)= set {id};
    }
  }

  transition! {
    name_runtime(r: RuntimeIds) {
      remove unnamed -= Some(());
      add runtime (union)= Some(r);
    }
  }

  property! {
    one_runtime(a: RuntimeIds, b: RuntimeIds) {
      have runtime >= Some(a);
      have runtime >= Some(b);
      assert(a == b);
    }
  }

  property! {
    owned_is_not_done(id: TID) {
      have owned >= set {id};
      have done >= set {id};
      assert(false);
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
  #[inductive(name_runtime)] fn name_runtime_inductive(pre: Self, post: Self, r: RuntimeIds) { }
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

  pub proof fn new() -> (tracked r: (Self, IdSm::unnamed))
    ensures r.1.instance_id() == r.0.id(),
  {
    let tracked (Tracked(sm), Tracked(next), _, _, _, _, Tracked(unnamed), _) = IdSm::Instance::initialize();
    let ghost id = sm.id();
    (IdSource { sm, next: Shared::new(AtomicInvariant::new(id, next, 3)) }, unnamed.tracked_unwrap())
  }

  /// All workers of this runtime take their IDs here.
  pub proof fn name_runtime(tracked &self, tracked unnamed: IdSm::unnamed, ids: RuntimeIds) -> (tracked r: RuntimeName)
    requires unnamed.instance_id() == self.id(),
    ensures r.id() == self.id() && r@ == ids,
  {
    let tracked name = self.sm.name_runtime(ids, unnamed);
    RuntimeName { sm: self.sm.clone(), name }
  }

  pub proof fn dup(tracked &self) -> (tracked r: Self)
    ensures r.id() == self.id(),
  {
    use_type_invariant(self);
    IdSource { sm: self.sm.clone(), next: self.next.clone() }
  }

  /// For an executor whose log names no task yet.
  pub proof fn new_log(tracked &self) -> (tracked r: IdLog)
    ensures r.id() == self.id() && r@ == Set::<TID>::empty() && r.finished() == Set::<TID>::empty(),
  {
    let tracked r = IdLog { sm: self.sm.clone(), logged: Map::tracked_empty(), done: Map::tracked_empty() };
    assert(r@ =~= Set::<TID>::empty() && r.finished() =~= Set::<TID>::empty());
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

/// Which runtime takes its IDs from a source.
pub tracked struct RuntimeName {
  tracked sm: IdSm::Instance,
  tracked name: IdSm::runtime,
}

impl View for RuntimeName {
  type V = RuntimeIds;

  closed spec fn view(&self) -> RuntimeIds {
    self.name.value()
  }
}

impl RuntimeName {
  #[verifier::type_invariant]
  spec fn wf(self) -> bool {
    self.name.instance_id() == self.sm.id()
  }

  pub closed spec fn id(self) -> InstanceId {
    self.sm.id()
  }

  pub proof fn dup(tracked &self) -> (tracked r: Self)
    ensures r.id() == self.id() && r@ == self@,
  {
    use_type_invariant(self);
    RuntimeName { sm: self.sm.clone(), name: self.name.clone() }
  }

  pub proof fn same(tracked &self, tracked other: &Self)
    requires self.id() == other.id(),
    ensures self@ == other@,
  {
    use_type_invariant(self);
    use_type_invariant(other);
    self.sm.one_runtime(self.name.value(), other.name.value(), &self.name, &other.name);
  }
}

/// The IDs that the executor's log names as spawned, and those that it names as finished. The executor has this.
pub tracked struct IdLog {
  tracked sm: IdSm::Instance,
  tracked logged: Map<TID, IdSm::logged>,
  tracked done: Map<TID, IdSm::done>,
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
    &&& forall |id: TID| #[trigger] self.logged.contains_key(id) ==>
          self.logged[id].instance_id() == self.sm.id() && self.logged[id].element() == id
    &&& forall |id: TID| #[trigger] self.done.contains_key(id) ==>
          self.done[id].instance_id() == self.sm.id() && self.done[id].element() == id
  }

  pub closed spec fn id(self) -> InstanceId {
    self.sm.id()
  }

  pub closed spec fn finished(self) -> Set<TID> {
    self.done.dom()
  }

  /// The log is about to name the task as finished.
  pub proof fn finish(tracked &mut self, tracked owned: IdSm::owned)
    requires
      owned.instance_id() == old(self).id(),
    ensures
      final(self).id() == old(self).id(),
      final(self)@ == old(self)@,
      final(self).finished() == old(self).finished().insert(owned.element()),
  {
    use_type_invariant(&*self);
    let id = owned.element();
    let tracked done = self.sm.finish(id, owned);
    self.done.tracked_insert(id, done);
    assert(self.finished() =~= old(self).finished().insert(id));
  }

  /// The task has not finished, on whatever worker.
  pub proof fn lemma_owned(tracked &self, tracked owned: &IdSm::owned)
    requires owned.instance_id() == self.id(),
    ensures !self.finished().contains(owned.element()),
  {
    use_type_invariant(self);
    let id = owned.element();
    if self.done.contains_key(id) { self.sm.owned_is_not_done(id, owned, self.done.tracked_borrow(id)); }
  }

  /// The log is about to name all of `fresh` as spawned. No log did so before.
  pub proof fn log_spawns(tracked &mut self, tracked fresh: SetToken<TID, IdSm::fresh>)
    requires
      fresh.instance_id() == old(self).id(),
    ensures
      final(self).id() == old(self).id(),
      final(self)@ == old(self)@.union(fresh.set()),
      final(self).finished() == old(self).finished(),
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
