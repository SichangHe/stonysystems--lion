use vstd::prelude::*;
use super::{Turn, TID};

verus! {

/// A task, whose exec ID is its `TaskKey`, together with its ghost ID.
pub struct IdPair {
  pub exec_id: Turn,
  pub ghost_id: Ghost<TID>,
}

}
