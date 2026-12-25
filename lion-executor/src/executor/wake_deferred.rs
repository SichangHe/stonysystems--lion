use crate::types::TaskId;
use crate::spec::log::*;
use crate::spec::fifo_queue::*;
use crate::proof::invariants::*;
use crate::proof::helpers::*;
use crate::proof::fifo_helpers::*;
use super::Executor;
use vstd::prelude::*;

verus! {

impl Executor {
  pub fn wake_deferred(&mut self)
    requires
      old(self).inv(),
    ensures
      final(self).inv(),
      final(self).log@.len() == old(self).log@.len() + 1,
      old(self).log@ =~= final(self).log@.subrange(0, old(self).log@.len() as int),
      is_drain_deferred_at(final(self).log@, old(self).log@.len() as int),
      final(self).queue().len() >= old(self).queue().len(),
  {
    self.drain_deferred_into_local();
  }
}

} // end verus!
