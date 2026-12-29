pub mod spec;
pub mod invariants;
pub mod contracts;
pub mod proof;

use vstd::prelude::*;
use crate::executor::spec::log::*;
use crate::executor::spec::events::*;
use crate::framework::module_spec::ModuleSpec;

verus! {

pub open spec fn is_complete_tick_cycle(l: Log, start: int, end: int) -> bool {
  0 <= start < end && end <= l.len() &&
  is_tick_begin_at(l, start) &&
  is_tick_end_at(l, end - 1) &&
  (forall |k: int| start < k < end - 1 ==>
    !#[trigger] is_tick_begin_at(l, k) && !is_tick_end_at(l, k))
}

// Paper reference: §4's `step` (lst:liveness-framework). Note that this step
// relation CARRIES the module invariant — `executor_inv(l_prime)` is a conjunct
// — so the framework's `progress_preserves_wf` clause holds by construction for
// Lion's instances. The inductive work it stands for is done in the
// implementation: the postcondition of `Executor::tick`
// (lion-executor/src/executor/tick.rs) says that `executor_inv` still holds.
// It does not say that the call appended a complete tick. That part of this
// relation is not proven of the code: see TCB_and_limitations.md.
pub open spec fn executor_progress(l: Log, l_prime: Log, per_tick: nat) -> bool {
  l_prime.len() > l.len() &&
  l =~= l_prime.subrange(0, l.len() as int) &&
  is_complete_tick_cycle(l_prime, l.len() as int, l_prime.len() as int) &&
  invariants::executor_inv(l_prime, per_tick)
}

pub open spec fn executor_module_spec(per_tick: nat) -> ModuleSpec<Log> {
  ModuleSpec {
    well_formed: |l: Log| invariants::executor_inv(l, per_tick),
    progress: |l: Log, l_prime: Log| executor_progress(l, l_prime, per_tick),
  }
}

}
