use vstd::prelude::*;
use super::{TaskId, TID};

verus! {

/// A task's exec (runtime) ID together with its ghost ID.
#[derive(Clone, Copy)]
pub struct IdPair {
  pub exec_id: TaskId,
  pub ghost_id: Ghost<TID>,
}

}
