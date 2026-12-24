pub mod spec;
pub mod invariants;
pub mod contracts;
pub mod proof;

use vstd::prelude::*;
use crate::reactor::spec::log::*;
use crate::reactor::spec::events::*;
use crate::reactor::spec::types::*;
use crate::framework::module_spec::ModuleSpec;

verus! {

// ============================================================================
// Park Cycle Definition
// ============================================================================

pub open spec fn is_complete_park_cycle(l: Log, start: int, end: int) -> bool {
  0 <= start < end && end <= l.len() &&
  is_park_begin_at(l, start) &&
  is_park_end_at(l, end - 1) &&
  (forall |k: int| start < k < end - 1 ==>
    !#[trigger] is_park_begin_at(l, k) && !is_park_end_at(l, k))
}

// ============================================================================
// Progress Definition
// ============================================================================

/// What the reactor logs when a task calls it between two parks. That is a call from outside, or the system call for a
/// socket that the task registers or drops.
pub open spec fn may_be_outside_a_park(e: ReactorEvent) -> bool {
  is_inbound_non_park(e) || is_io_syscall_register(e) || is_io_syscall_deregister(e)
}

pub open spec fn reactor_progress(l: Log, l_prime: Log) -> bool {
  l_prime.len() > l.len() &&
  l =~= l_prime.subrange(0, l.len() as int) &&
  (exists |park_start: int, park_end: int|
    l.len() as int <= park_start &&
    park_start < park_end &&
    park_end <= l_prime.len() as int &&
    is_complete_park_cycle(l_prime, park_start, park_end) &&
    (forall |i: int| l.len() as int <= i < park_start ==>
      may_be_outside_a_park(#[trigger] l_prime[i])) &&
    (forall |i: int| park_end <= i < l_prime.len() as int ==>
      may_be_outside_a_park(#[trigger] l_prime[i]))
  ) &&
  invariants::reactor_inv(l_prime)
}

// ============================================================================
// Module Specification
// ============================================================================

pub open spec fn reactor_module_spec() -> ModuleSpec<Log> {
  ModuleSpec {
    well_formed: |l: Log| invariants::reactor_inv(l),
    progress: |l: Log, l_prime: Log| reactor_progress(l, l_prime),
  }
}

}
