use vstd::prelude::*;
use super::TaskId;

verus! {

// A real (runtime) task ID together with the task's ghost ID. The ghost half
// is proof-only and costs nothing at runtime. The view exposes both halves:
// (real ID, ghost ID).
#[derive(Clone, Copy)]
pub struct TaskIdPair {
  pub real: TaskId,
  pub ghost: Ghost<nat>,
}

impl View for TaskIdPair {
  type V = (nat, nat);

  open spec fn view(&self) -> (nat, nat) {
    (self.real@, self.ghost@)
  }
}

} // verus!
