use std::task::Waker as StdWaker;
use vstd::prelude::*;
use crate::spec::types::WakerView;

verus! {

pub struct Waker {
  pub inner: StdWaker,
}

/// Whom a waker wakes.
pub uninterp spec fn wakes(waker: StdWaker) -> WakerView;

impl View for Waker {
  type V = WakerView;

  open spec fn view(&self) -> WakerView {
    wakes(self.inner)
  }
}

impl Clone for Waker {
  #[verifier::external_body]
  fn clone(&self) -> (result: Self)
    ensures
      result@ == self@
  {
    Waker {
      inner: self.inner.clone(),
    }
  }
}

impl Waker {
  pub fn from_std(waker: StdWaker) -> (result: Self)
    ensures result@ == wakes(waker),
  {
    Waker { inner: waker }
  }
}

} // end verus!
