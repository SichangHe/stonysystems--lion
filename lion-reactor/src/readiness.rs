//! What is known of a socket's readiness: a few bits and a count of the events, which any thread may
//! change at any time.
//!
//! A module of its own, so that nothing else can touch the atomic: a `park` can set bits, but not
//! clear any, as `clear` requires what verified code cannot show.

use vstd::atomic::{AtomicCellId, PAtomicU32, PermissionU32};
use vstd::invariant::{AtomicInvariant, InvariantPredicate};
use vstd::open_atomic_invariant;
use vstd::prelude::*;

verus! {

pub const READABLE: u32 = 1;
pub const WRITABLE: u32 = 2;
/// The other side sends no more, or takes no more. Then no event comes again, so these stay.
pub const READ_CLOSED: u32 = 4;
pub const WRITE_CLOSED: u32 = 8;
/// The reactor is gone, so no event comes any more.
pub const ABANDONED: u32 = 16;
/// The rest of the word counts events.
pub const ONE_EVENT: u32 = 32;

/// The OS was asked and had no more for this bit. Only the plain Rust that asks the OS knows it.
pub uninterp spec fn os_has_no_more(bits: AtomicCellId, bit: u32) -> bool;

struct SomeBits;

impl InvariantPredicate<AtomicCellId, PermissionU32> for SomeBits {
  closed spec fn inv(id: AtomicCellId, held: PermissionU32) -> bool {
    held@.patomic == id
  }
}

pub struct Readiness {
  bits: PAtomicU32,
  held: Tracked<AtomicInvariant<AtomicCellId, PermissionU32, SomeBits>>,
}

/// Shows that an event was counted, and then these bits, and no others with them, were set. Any thread
/// may have cleared them since.
pub tracked struct BitsSet {
  ghost of: AtomicCellId,
  ghost bits: u32,
}

impl BitsSet {
  pub closed spec fn of(self) -> AtomicCellId {
    self.of
  }

  pub closed spec fn bits(self) -> u32 {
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

  pub fn new(bits: u32) -> Self {
    let (bits, Tracked(held)) = PAtomicU32::new(bits);
    let held = Tracked(AtomicInvariant::new(bits.id(), held, 0));
    Readiness { bits, held }
  }

  #[inline]
  pub fn load(&self) -> u32 {
    proof { use_type_invariant(self); }
    let bits;
    open_atomic_invariant!(self.held.borrow() => held => { bits = self.bits.load(Tracked(&held)); });
    bits
  }

  /// In this order: whoever sees the new count, but not yet the bits, asks the OS after the event
  /// came, so it may clear what it saw. The other way round, a `clear` between the two could take
  /// the new bits away.
  pub fn note_event(&self, bits: u32) -> (set: Tracked<BitsSet>)
    ensures
      set@.of() == self.id(),
      set@.bits() == bits,
  {
    self.count();
    self.set(bits);
    Tracked(BitsSet { of: self.id(), bits })
  }

  /// After 2^27 events it begins again, and leaves the bits as they are.
  pub fn count(&self) {
    proof { use_type_invariant(self); }
    open_atomic_invariant!(self.held.borrow() => held => {
      self.bits.fetch_add_wrapping(Tracked(&mut held), ONE_EVENT);
    });
  }

  pub fn set(&self, bits: u32) {
    proof { use_type_invariant(self); }
    open_atomic_invariant!(self.held.borrow() => held => { self.bits.fetch_or(Tracked(&mut held), bits); });
  }

  /// Does nothing if there was an event since the word was `seen`.
  // Not proven to end. Argued in `TCB_and_limitations.md` ("One loop is not proven to end").
  #[verifier::exec_allows_no_decreases_clause]
  #[inline]
  pub fn clear(&self, seen: u32, bit: u32)
    requires os_has_no_more(self.id(), bit),
  {
    proof { use_type_invariant(self); }
    let mut word = seen;
    loop
      invariant self.wf(),
    {
      let result;
      open_atomic_invariant!(self.held.borrow() => held => {
        result = self.bits.compare_exchange_weak(Tracked(&mut held), word, word & !bit);
      });
      // Fails also if another task just cleared the other bit.
      match result {
        Ok(_) => return,
        Err(now) if now / ONE_EVENT != seen / ONE_EVENT => return,
        Err(now) => word = now,
      }
    }
  }
}

}
