//! What is known of a socket's readiness: a few bits that any thread may change at any time.
//!
//! A module of its own, so that nothing else can touch the atomic: a `park` can set bits, but not
//! clear any, as `clear` requires what verified code cannot show.

use vstd::atomic::{AtomicCellId, PAtomicU8, PermissionU8};
use vstd::invariant::{AtomicInvariant, InvariantPredicate};
use vstd::open_atomic_invariant;
use vstd::prelude::*;

verus! {

pub const READABLE: u8 = 1;
pub const WRITABLE: u8 = 2;
/// The other side sends no more, or takes no more. Then no event comes again, so these stay.
pub const READ_CLOSED: u8 = 4;
pub const WRITE_CLOSED: u8 = 8;

/// The OS was asked and had no more for this bit. Only the plain Rust that asks the OS knows it.
pub uninterp spec fn os_has_no_more(bits: AtomicCellId, bit: u8) -> bool;

struct SomeBits;

impl InvariantPredicate<AtomicCellId, PermissionU8> for SomeBits {
  closed spec fn inv(id: AtomicCellId, held: PermissionU8) -> bool {
    held@.patomic == id
  }
}

pub struct Readiness {
  bits: PAtomicU8,
  held: Tracked<AtomicInvariant<AtomicCellId, PermissionU8, SomeBits>>,
}

/// Shows that these bits, and no others with them, were set at some moment. Any thread may have
/// cleared them since.
pub tracked struct BitsSet {
  ghost of: AtomicCellId,
  ghost bits: u8,
}

impl BitsSet {
  pub closed spec fn of(self) -> AtomicCellId {
    self.of
  }

  pub closed spec fn bits(self) -> u8 {
    self.bits
  }
}

impl Readiness {
  #[verifier::type_invariant]
  spec fn wf(self) -> bool {
    self.held@.constant() == self.bits.id()
  }

  pub closed spec fn id(&self) -> AtomicCellId {
    self.bits.id()
  }

  pub fn new(bits: u8) -> Self {
    let (bits, Tracked(held)) = PAtomicU8::new(bits);
    let held = Tracked(AtomicInvariant::new(bits.id(), held, 0));
    Readiness { bits, held }
  }

  #[inline]
  pub fn load(&self) -> u8 {
    proof { use_type_invariant(self); }
    let bits;
    open_atomic_invariant!(self.held.borrow() => held => { bits = self.bits.load(Tracked(&held)); });
    bits
  }

  pub fn set(&self, bits: u8) -> (set: Tracked<BitsSet>)
    ensures
      set@.of() == self.id(),
      set@.bits() == bits,
  {
    proof { use_type_invariant(self); }
    open_atomic_invariant!(self.held.borrow() => held => {
      let before = self.bits.fetch_or(Tracked(&mut held), bits);
      assert(held@.value == before | bits);
    });
    Tracked(BitsSet { of: self.id(), bits })
  }

  #[inline]
  pub fn clear(&self, bit: u8)
    requires os_has_no_more(self.id(), bit),
  {
    proof { use_type_invariant(self); }
    open_atomic_invariant!(self.held.borrow() => held => { self.bits.fetch_and(Tracked(&mut held), !bit); });
  }
}

}
