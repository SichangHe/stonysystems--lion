//! The only ways in which the word of a socket's readiness may change.

use super::*;
use vstd::resource::ghost_var::{GhostVar, GhostVarAuth};

verus! {

/// Follows the word. The invariant of the atomic holds the one with a given ID, so each change of the
/// atomic must be one of the steps below. A module of its own, so that no other step can be made up.
pub tracked struct Word {
  auth: GhostVarAuth<u32>,
  var: GhostVar<u32>,
}

impl Word {
  pub closed spec fn wf(self) -> bool {
    self.auth.id() == self.var.id() && self.auth@ == self.var@
  }

  pub closed spec fn id(self) -> Loc {
    self.auth.id()
  }

  pub closed spec fn value(self) -> u32 {
    self.auth@
  }

  pub proof fn new(value: u32) -> (tracked r: Self)
    ensures
      r.wf(),
      r.value() == value,
  {
    let tracked (auth, var) = GhostVarAuth::new(value);
    Word { auth, var }
  }

  /// An event comes.
  pub proof fn count(tracked &mut self, new: u32)
    requires
      old(self).wf(),
      new as int == (old(self).value() + ONE_EVENT) % 0x1_0000_0000,
    ensures
      final(self).wf(),
      final(self).id() == old(self).id(),
      final(self).value() == new,
  {
    self.auth.update(&mut self.var, new);
  }

  /// More bits, but no other count.
  pub proof fn set(tracked &mut self, bits: u32)
    requires
      old(self).wf(),
      bits < ONE_EVENT,
    ensures
      final(self).wf(),
      final(self).id() == old(self).id(),
      final(self).value() == old(self).value() | bits,
  {
    self.auth.update(&mut self.var, self.auth@ | bits);
  }

  /// Takes one bit away. The OS had no more when it was asked after the word was `seen`, and no event was counted since.
  pub proof fn clear(tracked &mut self, of: AtomicCellId, seen: u32, bit: u32)
    requires
      old(self).wf(),
      bit == READABLE || bit == WRITABLE,
      os_has_no_more(of, seen, bit),
      old(self).value() / ONE_EVENT == seen / ONE_EVENT,
    ensures
      final(self).wf(),
      final(self).id() == old(self).id(),
      final(self).value() == old(self).value() & !bit,
  {
    self.auth.update(&mut self.var, self.auth@ & !bit);
  }
}

}
