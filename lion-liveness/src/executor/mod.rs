pub mod spec;
pub mod invariants;
pub mod contracts;
pub mod proof;

use vstd::prelude::*;
use crate::executor::spec::log::*;
use crate::executor::spec::events::*;
use crate::framework::module_spec::ModuleSpec;

// The step is defined in lion-executor-spec, so that it is the same one that `Executor::tick` ensures.
pub use lion_executor_spec::log::is_complete_tick_cycle;
pub use lion_executor_spec::progress::executor_progress;

verus! {

pub open spec fn executor_module_spec(per_tick: nat) -> ModuleSpec<Log> {
  ModuleSpec {
    well_formed: |l: Log| invariants::executor_inv(l, per_tick),
    progress: |l: Log, l_prime: Log| executor_progress(l, l_prime, per_tick),
  }
}

}
