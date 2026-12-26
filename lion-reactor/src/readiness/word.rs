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

/// Shows that an event was counted.
pub tracked struct Counted {
  ghost of: Loc,
}

impl Counted {
  pub closed spec fn of(self) -> Loc {
    self.of
  }
}

/// Shows that these bits, and no others with them, were set after an event was counted. Any thread
/// may have cleared them since.
pub tracked struct BitsSet {
  ghost of: Loc,
  ghost bits: u32,
}

impl BitsSet {
  pub closed spec fn of(self) -> Loc {
    self.of
  }

  pub closed spec fn bits(self) -> u32 {
    self.bits
  }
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
  pub proof fn count(tracked &mut self, new: u32) -> (tracked counted: Counted)
    requires
      old(self).wf(),
      new as int == (old(self).value() + ONE_EVENT) % 0x1_0000_0000,
    ensures
      final(self).wf(),
      final(self).id() == old(self).id(),
      final(self).value() == new,
      counted.of() == old(self).id(),
  {
    self.auth.update(&mut self.var, new);
    Counted { of: self.id() }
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

  /// The bits of an event that was counted before. Uses the count up, so that it serves no other event.
  pub proof fn set_of_event(tracked &mut self, bits: u32, tracked counted: Counted) -> (tracked set: BitsSet)
    requires
      old(self).wf(),
      bits < ONE_EVENT,
      counted.of() == old(self).id(),
    ensures
      final(self).wf(),
      final(self).id() == old(self).id(),
      final(self).value() == old(self).value() | bits,
      set.of() == old(self).id(),
      set.bits() == bits,
  {
    self.set(bits);
    BitsSet { of: self.id(), bits }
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
