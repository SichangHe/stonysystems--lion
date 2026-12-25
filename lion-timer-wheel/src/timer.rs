//! One timer: a single reference-counted allocation, held by whoever waits for it and, while
//! it is in the wheel, by the wheel's entry for it.
//!
//! It knows where that entry is. Only the wheel that made the timer can use this, through the
//! permission that it keeps in `TimerPlaces`.

use crate::wheel::{WheelPos, NOWHERE};
use std::sync::Arc;
use vstd::atomic_ghost::AtomicU64;
use vstd::atomic_with_ghost;
use vstd::cell::pcell::{PCell, PointsTo};
use vstd::cell::CellId;
use vstd::prelude::*;
use vstd::resource::map::{GhostMapAuth, GhostPersistentPointsTo, GhostPersistentSubmap};
use vstd::resource::Loc;

verus! {

pub struct Timer {
  /// The number of its wheel.
  wheel: u64,
  /// `NOWHERE` if the wheel has no entry for the timer.
  place: PCell<WheelPos>,
  /// Which wheel has that number, and that it made this timer.
  made_by: Tracked<(WheelNumber, GhostPersistentPointsTo<CellId, ()>)>,
}

/// The number of its wheel, and the timer's own cell.
pub type TimerId = (u64, CellId);

impl Timer {
  #[verifier::type_invariant]
  spec fn wf(self) -> bool {
    &&& self.made_by@.0.is(self.wheel)
    &&& self.made_by@.1.id() == self.made_by@.0.wheel()
    &&& self.made_by@.1.key() == self.place.id()
  }

  /// Tells timers apart, also after they are freed.
  pub closed spec fn id(&self) -> TimerId {
    (self.wheel, self.place.id())
  }

  /// `TimerWheel::number` of the wheel that made it.
  pub fn wheel(&self) -> u64 {
    self.wheel
  }
}

/// Shows which wheel has a number. A wheel is named by the `Loc` of its `TimerPlaces::made`.
pub tracked struct WheelNumber {
  tracked entry: GhostPersistentPointsTo<u64, Loc>,
}

impl WheelNumber {
  #[verifier::type_invariant]
  spec fn wf(self) -> bool {
    self.entry.id() == numbers()
  }

  spec fn is(self, number: u64) -> bool {
    self.entry.key() == number
  }

  spec fn wheel(self) -> Loc {
    self.entry.value()
  }

  proof fn duplicate(tracked &self) -> (tracked r: Self)
    ensures r.entry@ == self.entry@,
  {
    use_type_invariant(self);
    WheelNumber { entry: self.entry.duplicate() }
  }

  proof fn agree(tracked &self, tracked other: &Self, number: u64)
    requires
      self.is(number),
      other.is(number),
    ensures
      self.wheel() == other.wheel(),
  {
    use_type_invariant(self);
    use_type_invariant(other);
    let tracked mut mine = self.entry.duplicate();
    mine.intersection_agrees(&other.entry);
  }
}

/// The numbers that wheels have.
tracked struct Taken {
  tracked auth: GhostMapAuth<u64, Loc>,
  /// The same numbers, to give away copies: they show that the next number never falls.
  tracked all: GhostPersistentSubmap<u64, Loc>,
}

struct Numbers;

impl vstd::atomic_ghost::AtomicInvariantPredicate<Loc, u64, Taken> for Numbers {
  closed spec fn atomic_inv(k: Loc, next: u64, taken: Taken) -> bool {
    &&& taken.auth.id() == k
    &&& taken.all.id() == k
    &&& taken.all@ == taken.auth@
    &&& forall |n: u64| #[trigger] taken.all@.contains_key(n) <==> n < next
  }
}

/// The next number for a wheel.
exec static NUMBERS: AtomicU64<Loc, Taken, Numbers>
  ensures NUMBERS.well_formed(),
{
  let tracked (auth, none) = GhostMapAuth::new(Map::empty());
  AtomicU64::new(Ghost(auth.id()), 0, Tracked(Taken { auth, all: none.persist() }))
}

/// `NUMBERS.constant()`: a spec cannot read a static.
uninterp spec fn numbers() -> Loc;

#[verifier::external_body]
#[inline(always)]
fn numbers_static() -> (r: &'static AtomicU64<Loc, Taken, Numbers>)
  ensures
    r.well_formed(),
    r.constant() == numbers(),
{
  &NUMBERS
}

/// Where the entries of all timers of one wheel are.
pub struct TimerPlaces {
  number: u64,
  is_number: Tracked<WheelNumber>,
  made: Tracked<GhostMapAuth<CellId, ()>>,
  places: Tracked<Map<CellId, PointsTo<WheelPos>>>,
}

/// By `Timer::id`, for every timer that this wheel ever made.
impl View for TimerPlaces {
  type V = Map<TimerId, WheelPos>;

  closed spec fn view(&self) -> Map<TimerId, WheelPos> {
    Map::new(
      self.places@.dom().map_by(|c: CellId| (self.number, c), |t: TimerId| t.1),
      |t: TimerId| *self.places@[t.1].value(),
    )
  }
}

impl TimerPlaces {
  proof fn keys(self)
    ensures forall |t: TimerId| #![trigger self@.contains_key(t)] #![trigger self.places@.contains_key(t.1)]
      self@.contains_key(t) <==> t.0 == self.number && self.places@.contains_key(t.1),
  {
    broadcast use Set::lemma_map_by_contains;
  }

  /// The wheel has an entry for this timer.
  pub open spec fn holds(&self, timer: TimerId) -> bool {
    self@.contains_key(timer) && self@[timer] != NOWHERE
  }

  pub closed spec fn wf(self) -> bool {
    &&& self.is_number@.is(self.number)
    &&& self.is_number@.wheel() == self.made@.id()
    &&& self.made@@.dom() == self.places@.dom()
    &&& forall |c: CellId| #[trigger] self.places@.contains_key(c) ==> self.places@[c].id() == c
  }

  /// `None` if there are no numbers left. A try fails only if another wheel took the number, so the
  /// next one is higher.
  pub(crate) fn new() -> (r: Option<Self>)
    ensures
      r matches Some(places) ==> places.wf() && places@ == Map::<TimerId, WheelPos>::empty(),
  {
    let tracked (made, _) = GhostMapAuth::new(Map::empty());
    let next = numbers_static();
    let tracked mut seen;
    let mut number = atomic_with_ghost!(
      next => load();
      ghost taken => { seen = taken.all.duplicate(); }
    );
    while number < u64::MAX
      invariant
        made@ == Map::<CellId, ()>::empty(),
        next.well_formed(),
        next.constant() == numbers(),
        seen.id() == numbers(),
        forall |n: u64| #[trigger] seen@.contains_key(n) <==> n < number,
      decreases u64::MAX - number,
    {
      let tracked mut is_number = None;
      let result = atomic_with_ghost!(
        next => compare_exchange(number, number + 1);
        returning result;
        ghost taken => {
          if result is Ok {
            let tracked entry = taken.auth.insert(number, made.id()).persist();
            taken.all.combine_points_to(entry.duplicate());
            is_number = Some(WheelNumber { entry });
          } else {
            seen.agree(&taken.auth);
            if number > 0 {
              assert(seen@.contains_key((number - 1) as u64));
              assert(taken.all@.contains_key((number - 1) as u64));
            }
            seen = taken.all.duplicate();
          }
        }
      );
      match result {
        Ok(_) => {
          let r = TimerPlaces {
            number,
            is_number: Tracked(is_number.tracked_unwrap()),
            made: Tracked(made),
            places: Tracked(Map::tracked_empty()),
          };
          proof { r.keys(); }
          assert(r@ =~= Map::<TimerId, WheelPos>::empty());
          return Some(r);
        }
        Err(now) => number = now,
      }
    }
    None
  }

  pub(crate) fn number(&self) -> u64 {
    self.number
  }

  pub(crate) fn new_timer(&mut self) -> (r: Arc<Timer>)
    requires old(self).wf(),
    ensures
      final(self).wf(),
      !old(self)@.contains_key(r.id()),
      final(self)@ == old(self)@.insert(r.id(), NOWHERE),
  {
    let (place, Tracked(mut perm)) = PCell::new(NOWHERE);
    let ghost id = place.id();
    proof {
      self.keys();
      if self.places@.contains_key(id) {
        perm.is_exclusive(self.places.borrow().tracked_borrow(id));
      }
      assert(!self.made@@.contains_key(id)) by {
        assert(self.made@@.dom().contains(id) == self.places@.dom().contains(id));
      }
    }
    let tracked made = self.made.borrow_mut().insert(id, ()).persist();
    proof {
      self.places.borrow_mut().tracked_insert(id, perm);
      assert(self.made@@.dom() =~= self.places@.dom());
      self.keys();
      assert(self@ =~= old(self)@.insert((self.number, id), NOWHERE));
    }
    let tracked made_by = (self.is_number.borrow().duplicate(), made);
    Arc::new(Timer { wheel: self.number, place, made_by: Tracked(made_by) })
  }

  #[inline(always)]
  pub(crate) fn owns(&self, timer: &Timer) -> (r: bool)
    requires self.wf(),
    ensures r == self@.contains_key(timer.id()),
  {
    proof {
      self.keys();
      use_type_invariant(timer);
      if timer.wheel == self.number {
        self.is_number.borrow().agree(&timer.made_by.borrow().0, self.number);
        timer.made_by.borrow().1.agree(self.made.borrow());
        assert(self.made@@.dom().contains(timer.id().1));
      }
    }
    timer.wheel == self.number
  }

  /// `NOWHERE` for a timer of another wheel, which another thread may be changing. Verified code
  /// has none, but any code may call the wheel.
  #[inline(always)]
  pub(crate) fn get(&self, timer: &Timer) -> (r: WheelPos)
    requires
      self.wf(),
      self@.contains_key(timer.id()),
    ensures r == self@[timer.id()],
  {
    if !self.owns(timer) {
      return NOWHERE;
    }
    proof { self.keys(); }
    timer.place.read(Tracked(self.places.borrow().tracked_borrow(timer.id().1)))
  }

  /// Leaves a timer of another wheel alone, as `get` does.
  #[inline(always)]
  pub(crate) fn set(&mut self, timer: &Timer, place: WheelPos)
    requires
      old(self).wf(),
      old(self)@.contains_key(timer.id()),
    ensures
      final(self).wf(),
      final(self)@ == old(self)@.insert(timer.id(), place),
  {
    if !self.owns(timer) {
      return;
    }
    proof { self.keys(); }
    let tracked mut perm = self.places.borrow_mut().tracked_remove(timer.id().1);
    timer.place.write(Tracked(&mut perm), place);
    proof {
      self.places.borrow_mut().tracked_insert(timer.id().1, perm);
      assert(self.places@.dom() =~= old(self).places@.dom());
      self.keys();
      assert(self@ =~= old(self)@.insert(timer.id(), place));
    }
  }
}

}
