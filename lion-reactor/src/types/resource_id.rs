use vstd::prelude::*;
use crate::spec::types::ResourceIdView;

verus! {

/// Never used twice. Names the resource in the ghost log only: no table is indexed by it.
#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct ResourceId(pub u64);

impl View for ResourceId {
  type V = ResourceIdView;

  open spec fn view(&self) -> ResourceIdView {
    self.0 as nat
  }
}

}
