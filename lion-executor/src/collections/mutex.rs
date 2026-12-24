#![cfg_attr(verus_keep_ghost, verus::trusted)]
//! `std::sync::Mutex`, with what the proofs know about it: one thread at a time holds it, and it gives
//! back what was put in. That a waiting thread gets it at some time is not claimed.

use std::mem::ManuallyDrop;
use std::marker::PhantomData;
use std::sync::{Mutex as StdMutex, MutexGuard};
use vstd::invariant::InvariantPredicate;
use vstd::prelude::*;

verus! {

/// Guards the proof value `V`, for which `P` holds while nobody has the lock. With `V` goes the
/// permission to use the real data, which lies beside the mutex.
#[verifier::external_body]
#[verifier::reject_recursive_types(K)]
#[verifier::reject_recursive_types(V)]
#[verifier::reject_recursive_types(P)]
pub struct Mutex<K, V, P: InvariantPredicate<K, V>> {
  inner: StdMutex<()>,
  proof: PhantomData<fn(K, V, P)>,
}

/// The right to unlock. Without `unlock` the mutex stays locked.
#[verifier::external_body]
#[verifier::reject_recursive_types(K)]
#[verifier::reject_recursive_types(V)]
#[verifier::reject_recursive_types(P)]
pub struct Held<'a, K, V, P: InvariantPredicate<K, V>> {
  guard: ManuallyDrop<MutexGuard<'a, ()>>,
  proof: PhantomData<fn(K, V, P)>,
}

impl<K, V, P: InvariantPredicate<K, V>> Mutex<K, V, P> {
  pub uninterp spec fn constant(&self) -> K;

  #[verifier::external_body]
  pub fn new(k: Ghost<K>, v: Tracked<V>) -> (r: Self)
    requires P::inv(k@, v@),
    ensures r.constant() == k@,
  {
    Mutex { inner: StdMutex::new(()), proof: PhantomData }
  }

  #[verifier::external_body]
  #[inline(always)]
  pub fn lock(&self) -> (r: (Held<'_, K, V, P>, Tracked<V>))
    ensures
      r.0.constant() == self.constant(),
      P::inv(self.constant(), r.1@),
  {
    // A panic while a thread holds the lock leaves it locked, so it cannot be poisoned.
    let guard = self.inner.lock().unwrap_or_else(|e| e.into_inner());
    (Held { guard: ManuallyDrop::new(guard), proof: PhantomData }, Tracked::assume_new())
  }
}

impl<K, V, P: InvariantPredicate<K, V>> Held<'_, K, V, P> {
  pub uninterp spec fn constant(&self) -> K;

  #[verifier::external_body]
  #[inline(always)]
  pub fn unlock(self, v: Tracked<V>)
    requires P::inv(self.constant(), v@),
  {
    drop(ManuallyDrop::into_inner(self.guard));
  }
}

}
