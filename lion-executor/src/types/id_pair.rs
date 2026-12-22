use vstd::prelude::*;
use super::TaskId;

verus! {

// An exec (runtime) ID together with its ghost ID. The ghost half is
// proof-only and costs nothing at runtime. The view is (exec ID, ghost ID).
#[derive(Clone, Copy)]
pub struct IdPair {
  pub exec_id: TaskId,
  pub ghost_id: Ghost<nat>,
}

impl View for IdPair {
  type V = (nat, nat);

  open spec fn view(&self) -> (nat, nat) {
    (self.exec_id@, self.ghost_id@)
  }
}

} // verus!
