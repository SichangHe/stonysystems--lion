//! A lock that is proven, not trusted: one thread at a time holds it, and it gives back what was
//! put in. That a waiting thread gets it at some time is not claimed: the loop in `lock` is not proven to end.
//!
//! TODO: slow: a thread that waits spins and then yields to the system, over and over. It never sleeps. If
//! the holder is stopped, all that wait burn their time slices. `std::sync::Mutex` sleeps instead.

use vstd::atomic::{PAtomicBool, PermissionBool};
use vstd::invariant::{AtomicInvariant, InvariantPredicate};
use vstd::open_atomic_invariant;
use vstd::prelude::*;

verus! {

/// The flag, and what it guards while nobody has the lock.
pub tracked struct Guarded<V> {
  tracked flag: PermissionBool,
  tracked v: Option<V>,
}

pub struct GuardedInv<P> {
  p: core::marker::PhantomData<P>,
}

impl<K, V, P: InvariantPredicate<K, V>> InvariantPredicate<(K, int), Guarded<V>> for GuardedInv<P> {
  #[verifier::prophetic]
  closed spec fn inv(k: (K, int), g: Guarded<V>) -> bool {
    &&& g.flag.view().patomic == k.1
    &&& !g.flag.view().value ==> (g.v matches Some(v) && P::inv(k.0, v))
  }
}

/// Guards the proof value `V`, for which `P` holds while nobody has the lock. With `V` goes the
/// permission to use the real data, which lies beside the mutex.
#[verifier::reject_recursive_types(K)]
#[verifier::reject_recursive_types(V)]
#[verifier::reject_recursive_types(P)]
pub struct Mutex<K, V, P: InvariantPredicate<K, V>> {
  is_locked: PAtomicBool,
  inv: Tracked<AtomicInvariant<(K, int), Guarded<V>, GuardedInv<P>>>,
}

/// The right to unlock. Without `unlock` the mutex stays locked.
#[verifier::reject_recursive_types(K)]
#[verifier::reject_recursive_types(V)]
#[verifier::reject_recursive_types(P)]
pub struct Held<'a, K, V, P: InvariantPredicate<K, V>> {
  mutex: &'a Mutex<K, V, P>,
}

impl<K, V, P: InvariantPredicate<K, V>> Mutex<K, V, P> {
  #[verifier::type_invariant]
  spec fn wf(self) -> bool {
    self.inv@.constant().1 == self.is_locked.id() && self.inv@.namespace() == 6
  }

  pub closed spec fn constant(&self) -> K {
    self.inv@.constant().0
  }

  pub fn new(k: Ghost<K>, v: Tracked<V>) -> (r: Self)
    requires P::inv(k@, v@),
    ensures r.constant() == k@,
  {
    let (is_locked, Tracked(flag)) = PAtomicBool::new(false);
    let Tracked(v) = v;
    let tracked guarded = Guarded { flag, v: Some(v) };
    let tracked inv = AtomicInvariant::new((k@, is_locked.id()), guarded, 6);
    Mutex { is_locked, inv: Tracked(inv) }
  }

  /// Verus cannot prove that this ends: that takes a promise of the system about the other threads.
  #[verifier::exec_allows_no_decreases_clause]
  #[inline(always)]
  pub fn lock(&self) -> (r: (Held<'_, K, V, P>, Tracked<V>))
    ensures
      r.0.constant() == self.constant(),
      P::inv(self.constant(), r.1@),
  {
    proof { use_type_invariant(self); }
    let mut n_tries: u32 = 0;
    loop
      invariant self.wf(),
    {
      let r;
      let tracked mut got = None;
      open_atomic_invariant!(self.inv.borrow() => g => {
        r = self.is_locked.compare_exchange_weak(Tracked(&mut g.flag), false, true);
        proof { if r is Ok { got = Some(g.v.tracked_take()); } }
      });
      if r.is_ok() {
        return (Held { mutex: self }, Tracked(got.tracked_unwrap()));
      }
      n_tries = wait(n_tries);
    }
  }
}

impl<K, V, P: InvariantPredicate<K, V>> Held<'_, K, V, P> {
  pub closed spec fn constant(&self) -> K {
    self.mutex.constant()
  }

  #[inline(always)]
  pub fn unlock(self, v: Tracked<V>)
    requires P::inv(self.constant(), v@),
  {
    let mutex = self.mutex;
    proof { use_type_invariant(mutex); }
    let Tracked(v) = v;
    open_atomic_invariant!(mutex.inv.borrow() => g => {
      mutex.is_locked.store(Tracked(&mut g.flag), false);
      proof { g.v = Some(v); }
    });
  }
}

/// Lets other threads go on: spins at first, then yields to the system. No claims.
#[verifier::external_body]
#[cold]
fn wait(n_tries: u32) -> u32 {
  if n_tries < 6 {
    (0..1u32 << n_tries).for_each(|_| std::hint::spin_loop());
    n_tries + 1
  } else {
    std::thread::yield_now();
    n_tries
  }
}

}
