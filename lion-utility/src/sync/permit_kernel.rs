#[cfg(verus_keep_ghost)]
use verus_state_machines_macros::tokenized_state_machine;
use vstd::prelude::*;
use vstd::tokens::InstanceId;
#[cfg(verus_keep_ghost)]
use vstd::tokens::{CountToken, ValueToken};

/// Plain builds need only the names of the ghost types, and the macro's `count` tokens do not
/// compile there.
#[cfg(not(verus_keep_ghost))]
#[allow(non_snake_case, non_camel_case_types)]
pub mod PermitSm {
  pub struct Instance;
  pub struct free;
  pub struct total;
  pub struct held;
}

verus! {

// The permits of a semaphore. None is lost or made up: those free and those held are together
// as many as were ever put in and not forgotten.
#[cfg(verus_keep_ghost)]
tokenized_state_machine! {
PermitSm {
  fields {
    /// If given, there are never more permits.
    #[sharding(constant)] pub limit: Option<nat>,
    #[sharding(variable)] pub free: nat,
    #[sharding(variable)] pub total: nat,
    #[sharding(count)] pub held: nat,
  }

  #[invariant]
  pub fn counts(&self) -> bool {
    &&& self.free + self.held == self.total
    &&& self.limit matches Some(most) ==> self.total <= most
  }

  init!{
    initialize(limit: Option<nat>, n: nat) {
      require(limit matches Some(most) ==> n <= most);
      init limit = limit;
      init free = n;
      init total = n;
      init held = 0;
    }
  }

  transition!{
    take(n: nat) {
      require(n <= pre.free);
      update free = (pre.free - n) as nat;
      add held += (n);
    }
  }

  transition!{
    give_back(n: nat) {
      remove held -= (n);
      update free = pre.free + n;
    }
  }

  transition!{
    add(n: nat) {
      require(pre.limit is None);
      update free = pre.free + n;
      update total = pre.total + n;
    }
  }

  transition!{
    forget_held(n: nat) {
      remove held -= (n);
      assert(n <= pre.total);
      update total = (pre.total - n) as nat;
    }
  }

  transition!{
    forget_free(n: nat) {
      require(n <= pre.free);
      assert(n <= pre.total);
      update free = (pre.free - n) as nat;
      update total = (pre.total - n) as nat;
    }
  }

  property!{
    held_is_within_limit(n: nat) {
      have held >= (n);
      assert(pre.limit matches Some(most) ==> n <= most);
    }
  }

  #[inductive(initialize)]
  fn initialize_keeps(post: Self, limit: Option<nat>, n: nat) { }

  #[inductive(take)]
  fn take_keeps(pre: Self, post: Self, n: nat) { }

  #[inductive(give_back)]
  fn give_back_keeps(pre: Self, post: Self, n: nat) { }

  #[inductive(add)]
  fn add_keeps(pre: Self, post: Self, n: nat) { }

  #[inductive(forget_held)]
  fn forget_held_keeps(pre: Self, post: Self, n: nat) { }

  #[inductive(forget_free)]
  fn forget_free_keeps(pre: Self, post: Self, n: nat) { }
}
}

/// Which semaphore, and how many permits it can have.
pub ghost struct PermitsId {
  pub sm: InstanceId,
  pub limit: Option<nat>,
}

/// `n` permits taken from a kernel. Cannot be copied, so none is used or given back twice.
pub struct Grant {
  n: u32,
  sm: Tracked<PermitSm::Instance>,
  held: Tracked<PermitSm::held>,
}

impl Grant {
  /// Not `==`: Verus wants it to hold also between the steps of a change.
  #[verifier::type_invariant]
  spec fn wf(self) -> bool {
    self.held@.instance_id() == self.sm@.id() && self.held@.count() >= self.n
  }

  pub closed spec fn id(self) -> PermitsId {
    PermitsId { sm: self.sm@.id(), limit: self.sm@.limit() }
  }

  pub closed spec fn spec_n(&self) -> u32 {
    self.n
  }

  #[inline(always)]
  #[verifier::when_used_as_spec(spec_n)]
  pub fn n(&self) -> (r: u32)
    ensures r == self.n(),
    opens_invariants none
    no_unwind
  {
    self.n
  }

  /// Takes `n` of the permits out, or none if there are fewer.
  #[inline]
  pub fn split(&mut self, n: u32) -> (r: Option<Grant>)
    ensures
      final(self).id() == old(self).id(),
      r is Some <==> n <= old(self).n(),
      r matches Some(part) ==> part.id() == old(self).id() && part.n() == n && final(self).n() == old(self).n() - n,
      r is None ==> *final(self) == *old(self),
    opens_invariants none
    no_unwind
  {
    proof { use_type_invariant(&*self); }
    if n > self.n {
      return None;
    }
    self.n = self.n - n;
    let tracked part = self.held.borrow_mut().split(n as nat);
    Some(Grant { n, sm: Tracked(self.sm.borrow().clone()), held: Tracked(part) })
  }

  /// Leaves none.
  #[inline]
  pub fn take_all(&mut self) -> (r: Grant)
    ensures
      final(self).id() == old(self).id() && final(self).n() == 0,
      r.id() == old(self).id() && r.n() == old(self).n(),
    opens_invariants none
    no_unwind
  {
    proof { use_type_invariant(&*self); }
    let n = self.n;
    self.n = 0;
    let tracked all = self.held.borrow_mut().split(n as nat);
    Grant { n, sm: Tracked(self.sm.borrow().clone()), held: Tracked(all) }
  }

  /// Gives `other` back if they were too many together.
  pub fn merge(&mut self, other: Grant) -> (r: Result<(), Grant>)
    requires old(self).id() == other.id(),
    ensures
      final(self).id() == old(self).id(),
      r is Ok ==> final(self).n() == old(self).n() + other.n(),
      r matches Err(back) ==> back == other && *final(self) == *old(self),
    opens_invariants none
    no_unwind
  {
    proof { use_type_invariant(&*self); use_type_invariant(&other); }
    if other.n > u32::MAX - self.n {
      return Err(other);
    }
    let Grant { n, held: Tracked(held), sm: _ } = other;
    proof { self.held.borrow_mut().join(held); }
    self.n = self.n + n;
    Ok(())
  }

  /// Mutual exclusion: where there is only one permit, nobody else has one.
  pub proof fn lemma_only_one(tracked self, tracked other: Grant)
    requires
      self.id() == other.id(),
      self.id().limit == Some(1nat),
    ensures self.n() == 0 || other.n() == 0,
  {
    use_type_invariant(&self);
    use_type_invariant(&other);
    let tracked Grant { held: Tracked(mut held), sm: Tracked(sm), .. } = self;
    let tracked Grant { held: Tracked(theirs), .. } = other;
    held.join(theirs);
    sm.held_is_within_limit(held.count(), &held);
  }
}

/// Counts the free permits.
pub struct PermitKernel {
  free: u64,
  sm: Tracked<PermitSm::Instance>,
  sm_free: Tracked<PermitSm::free>,
  sm_total: Tracked<PermitSm::total>,
}

impl PermitKernel {
  pub closed spec fn wf(self) -> bool {
    &&& self.sm_free@.instance_id() == self.sm@.id() && self.sm_free@.value() == self.free
    &&& self.sm_total@.instance_id() == self.sm@.id()
  }

  pub closed spec fn id(self) -> PermitsId {
    PermitsId { sm: self.sm@.id(), limit: self.sm@.limit() }
  }

  pub closed spec fn spec_free(&self) -> u64 {
    self.free
  }

  /// Free and held ones together.
  pub closed spec fn total(self) -> nat {
    self.sm_total@.value()
  }

  pub const fn new(n: u64, Ghost(limit): Ghost<Option<nat>>) -> (r: Self)
    requires limit matches Some(limit) ==> n <= limit,
    ensures
      r.wf(),
      r.id().limit == limit,
      r.free() == n && r.total() == n,
  {
    let tracked (Tracked(sm), Tracked(free), Tracked(total), Tracked(_held)) =
      PermitSm::Instance::initialize(limit, n as nat);
    PermitKernel { free: n, sm: Tracked(sm), sm_free: Tracked(free), sm_total: Tracked(total) }
  }

  #[verifier::when_used_as_spec(spec_free)]
  pub fn free(&self) -> (r: u64)
    ensures r == self.free(),
  {
    self.free
  }

  /// All `n`, or none.
  #[inline]
  pub fn take(&mut self, n: u32) -> (r: Option<Grant>)
    requires old(self).wf(),
    ensures
      final(self).wf(),
      final(self).id() == old(self).id() && final(self).total() == old(self).total(),
      r is Some <==> n <= old(self).free(),
      r matches Some(grant) ==> {
        &&& grant.id() == old(self).id() && grant.n() == n
        &&& final(self).free() == old(self).free() - n
      },
      r is None ==> *final(self) == *old(self),
    opens_invariants none
    no_unwind
  {
    if n as u64 > self.free {
      return None;
    }
    self.free = self.free - n as u64;
    let tracked held = self.sm.borrow().take(n as nat, self.sm_free.borrow_mut());
    Some(Grant { n, sm: Tracked(self.sm.borrow().clone()), held: Tracked(held) })
  }

  /// If the count were full, the rest would be forgotten.
  #[inline]
  pub fn give_back(&mut self, grant: Grant)
    requires old(self).wf() && grant.id() == old(self).id(),
    ensures
      final(self).wf(),
      final(self).id() == old(self).id(),
      old(self).free() + grant.n() <= u64::MAX ==> {
        &&& final(self).free() == old(self).free() + grant.n()
        &&& final(self).total() == old(self).total()
      },
    opens_invariants none
    no_unwind
  {
    proof { use_type_invariant(&grant); }
    let ghost old_free = self.free;
    let Grant { n, held: Tracked(mut held), sm: _ } = grant;
    self.free = if n as u64 > u64::MAX - self.free { u64::MAX } else { self.free + n as u64 };
    proof {
      let n_back = (self.free - old_free) as nat;
      let tracked mut held = held.split(n as nat);
      let tracked back = held.split(n_back);
      self.sm.borrow().give_back(n_back, self.sm_free.borrow_mut(), back);
      if n_back < n {
        self.sm.borrow().forget_held((n - n_back) as nat, self.sm_total.borrow_mut(), held);
      }
    }
  }

  pub fn add(&mut self, n: u64)
    requires
      old(self).wf(),
      old(self).id().limit is None,
      old(self).free() + n <= u64::MAX,
    ensures
      final(self).wf(),
      final(self).id() == old(self).id(),
      final(self).free() == old(self).free() + n,
      final(self).total() == old(self).total() + n,
    opens_invariants none
    no_unwind
  {
    self.free = self.free + n;
    proof { self.sm.borrow().add(n as nat, self.sm_free.borrow_mut(), self.sm_total.borrow_mut()); }
  }

  /// There are fewer from now on.
  pub fn forget_held(&mut self, grant: Grant)
    requires old(self).wf() && grant.id() == old(self).id(),
    ensures
      final(self).wf(),
      final(self).id() == old(self).id(),
      final(self).free() == old(self).free(),
      final(self).total() == old(self).total() - grant.n(),
    opens_invariants none
    no_unwind
  {
    proof {
      use_type_invariant(&grant);
      let tracked Grant { n, held: Tracked(mut held), sm: _ } = grant;
      let tracked held = held.split(n as nat);
      self.sm.borrow().forget_held(n as nat, self.sm_total.borrow_mut(), held);
    }
  }

  /// Up to `n` of the free ones. Says how many.
  pub fn forget_free(&mut self, n: u64) -> (n_forgotten: u64)
    requires old(self).wf(),
    ensures
      final(self).wf(),
      final(self).id() == old(self).id(),
      n_forgotten == if n <= old(self).free() { n } else { old(self).free() },
      final(self).free() == old(self).free() - n_forgotten,
      final(self).total() == old(self).total() - n_forgotten,
    opens_invariants none
    no_unwind
  {
    let n = if n <= self.free { n } else { self.free };
    self.free = self.free - n;
    proof { self.sm.borrow().forget_free(n as nat, self.sm_free.borrow_mut(), self.sm_total.borrow_mut()); }
    n
  }
}

}
