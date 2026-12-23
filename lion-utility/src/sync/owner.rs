//! In a private module, so that nobody outside can call `semaphore` on a mutex and then add permits.

use crate::sync::permit_kernel::PermitsId;
use crate::sync::semaphore::Semaphore;
use vstd::prelude::*;

verus! {

/// What a permit can keep: a semaphore or a mutex, borrowed or shared.
pub trait HasSemaphore: Sized {
  spec fn permits_id(&self) -> PermitsId;

  fn semaphore(&self) -> (r: &Semaphore)
    ensures r.id() == self.permits_id(),
  ;

  /// As `clone`.
  fn share(&self) -> (r: Self)
    ensures r.permits_id() == self.permits_id(),
  ;
}

}
