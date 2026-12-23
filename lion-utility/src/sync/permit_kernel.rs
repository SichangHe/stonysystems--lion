use vstd::prelude::*;

verus! {

// The permits of a semaphore. None is lost or made up: those free and those held are together
// as many as were ever put in and not forgotten. So a semaphore of one permit, as a mutex has,
// is never held twice.
pub struct PermitKernel {
  pub free: u64,
  pub held: Ghost<nat>,
  pub total: Ghost<nat>,
}

pub open spec fn p_wf(k: PermitKernel) -> bool {
  &&& k.free as nat + k.held@ == k.total@
  &&& k.total@ <= u64::MAX
}

impl PermitKernel {
  pub const fn new(n: u64) -> (k: PermitKernel)
    ensures
      p_wf(k),
      k.free == n,
      k.held@ == 0,
  {
    PermitKernel { free: n, held: Ghost(0), total: Ghost(n as nat) }
  }

  // All n, or none.
  pub fn take(&mut self, n: u64) -> (ok: bool)
    requires
      p_wf(*old(self)),
    ensures
      p_wf(*final(self)),
      ok == (n <= old(self).free),
      final(self).total@ == old(self).total@,
      ok ==> final(self).held@ == old(self).held@ + n,
      !ok ==> *final(self) == *old(self),
  {
    if n <= self.free {
      self.free = self.free - n;
      self.held = Ghost(self.held@ + n as nat);
      true
    } else {
      false
    }
  }

  pub fn give_back(&mut self, n: u64)
    requires
      p_wf(*old(self)),
      n <= old(self).held@,
    ensures
      p_wf(*final(self)),
      final(self).total@ == old(self).total@,
      final(self).free == old(self).free + n,
  {
    self.free = self.free + n;
    self.held = Ghost((self.held@ - n) as nat);
  }

  pub fn add(&mut self, n: u64)
    requires
      p_wf(*old(self)),
      old(self).total@ + n <= u64::MAX,
    ensures
      p_wf(*final(self)),
      final(self).held@ == old(self).held@,
      final(self).free == old(self).free + n,
  {
    self.free = self.free + n;
    self.total = Ghost(self.total@ + n as nat);
  }

  // The holder keeps them for good.
  pub fn forget_held(&mut self, n: u64)
    requires
      p_wf(*old(self)),
      n <= old(self).held@,
    ensures
      p_wf(*final(self)),
      final(self).free == old(self).free,
      final(self).total@ == old(self).total@ - n,
  {
    self.held = Ghost((self.held@ - n) as nat);
    self.total = Ghost((self.total@ - n) as nat);
  }

  // Up to n of the free ones. Says how many.
  pub fn forget_free(&mut self, n: u64) -> (n_forgotten: u64)
    requires
      p_wf(*old(self)),
    ensures
      p_wf(*final(self)),
      n_forgotten == if n <= old(self).free { n } else { old(self).free },
      final(self).free == old(self).free - n_forgotten,
      final(self).held@ == old(self).held@,
  {
    let n = if n <= self.free { n } else { self.free };
    self.free = self.free - n;
    self.total = Ghost((self.total@ - n) as nat);
    n
  }
}

// Documentation theorem: with one permit, at most one is held.
pub proof fn lemma_mutual_exclusion(k: PermitKernel)
  requires p_wf(k), k.total@ == 1,
  ensures k.held@ <= 1, k.free > 0 ==> k.held@ == 0,
{
}

}
