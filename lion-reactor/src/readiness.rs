//! What is known of a socket's readiness: a few bits and a count of the events, which any thread may
//! change at any time.
//!
//! A module of its own, so that nothing else can touch the atomic: a `park` can set bits, but not
//! clear any, as `clear` requires what verified code cannot show.

mod word;

use vstd::atomic::{AtomicCellId, PAtomicU32, PermissionU32};
use vstd::invariant::{AtomicInvariant, InvariantPredicate};
use vstd::open_atomic_invariant;
use vstd::prelude::*;
use vstd::resource::Loc;
use word::{Counted, Word};
pub use word::BitsSet;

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

/// The OS was asked after the word was `seen`, and had no more for this bit. Only the plain Rust that asks the OS knows it.
pub uninterp spec fn os_has_no_more(bits: AtomicCellId, seen: u32, bit: u32) -> bool;

/// The atomic has what the `Word` with the given ID says.
struct Follows;

impl InvariantPredicate<(AtomicCellId, Loc), (PermissionU32, Word)> for Follows {
  closed spec fn inv(ids: (AtomicCellId, Loc), held: (PermissionU32, Word)) -> bool {
    &&& held.0@.patomic == ids.0
    &&& held.1.id() == ids.1
    &&& held.1.wf()
    &&& held.1.value() == held.0@.value
  }
}

pub struct Readiness {
  bits: PAtomicU32,
  held: Tracked<AtomicInvariant<(AtomicCellId, Loc), (PermissionU32, Word), Follows>>,
}

impl Readiness {
  #[verifier::type_invariant]
  spec fn wf(self) -> bool {
    self.held@.constant().0 == self.bits.id()
  }

  pub closed spec fn id(&self) -> AtomicCellId {
    self.bits.id()
  }

  /// Which `Word` it follows.
  pub closed spec fn word_id(&self) -> Loc {
    self.held@.constant().1
  }

  pub fn new(bits: u32) -> Self {
    let (bits, Tracked(held)) = PAtomicU32::new(bits);
    let tracked word = Word::new(held@.value);
    let held = Tracked(AtomicInvariant::new((bits.id(), word.id()), (held, word), 0));
    Readiness { bits, held }
  }

  #[inline]
  pub fn load(&self) -> u32 {
    proof { use_type_invariant(self); }
    let bits;
    open_atomic_invariant!(self.held.borrow() => held => { bits = self.bits.load(Tracked(&held.0)); });
    bits
  }

  /// In this order: whoever sees the new count, but not yet the bits, asks the OS after the event
  /// came, so it may clear what it saw. The other way round, a `clear` between the two could take
  /// the new bits away.
  pub fn note_event(&self, bits: u32) -> (set: Tracked<BitsSet>)
    requires bits < ONE_EVENT,
    ensures
      set@.of() == self.word_id(),
      set@.bits() == bits,
  {
    let Tracked(counted) = self.count();
    proof { use_type_invariant(self); }
    let tracked set;
    open_atomic_invariant!(self.held.borrow() => held => {
      self.bits.fetch_or(Tracked(&mut held.0), bits);
      proof { set = held.1.set_of_event(bits, &counted); }
    });
    Tracked(set)
  }

  /// After 2^27 events it begins again, and leaves the bits as they are.
  pub fn count(&self) -> (counted: Tracked<Counted>)
    ensures counted@.of() == self.word_id(),
  {
    proof { use_type_invariant(self); }
    let tracked counted;
    open_atomic_invariant!(self.held.borrow() => held => {
      self.bits.fetch_add_wrapping(Tracked(&mut held.0), ONE_EVENT);
      proof { counted = held.1.count(held.0@.value); }
    });
    Tracked(counted)
  }

  /// For bits that no event brings.
  pub fn set(&self, bits: u32)
    requires bits < ONE_EVENT,
  {
    proof { use_type_invariant(self); }
    open_atomic_invariant!(self.held.borrow() => held => {
      self.bits.fetch_or(Tracked(&mut held.0), bits);
      proof { held.1.set(bits); }
    });
  }

  /// Does nothing if there was an event since the word was `seen`.
  // Not proven to end. Argued in `TCB_and_limitations.md` ("One loop is not proven to end").
  #[verifier::exec_allows_no_decreases_clause]
  #[inline]
  pub fn clear(&self, seen: u32, bit: u32)
    requires
      bit == READABLE || bit == WRITABLE,
      os_has_no_more(self.id(), seen, bit),
  {
    proof { use_type_invariant(self); }
    let mut word = seen;
    loop
      invariant
        self.wf(),
        bit == READABLE || bit == WRITABLE,
        os_has_no_more(self.id(), seen, bit),
        word / ONE_EVENT == seen / ONE_EVENT,
    {
      let result;
      open_atomic_invariant!(self.held.borrow() => held => {
        result = self.bits.compare_exchange_weak(Tracked(&mut held.0), word, word & !bit);
        proof {
          if result is Ok {
            held.1.clear(self.id(), seen, bit);
          }
        }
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
