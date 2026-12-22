use vstd::prelude::*;
use super::{Ticket, TID};

verus! {

/// A task, whose exec ID is its address, together with its ghost ID.
pub struct IdPair {
  pub exec_id: Ticket,
  pub ghost_id: Ghost<TID>,
}

}
