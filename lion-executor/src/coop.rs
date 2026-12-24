#![cfg_attr(verus_keep_ghost, verus::trusted)]
//! Where a task will pause after many operations that were ready at once, so that others get their turn.
//! TODO: it never pauses yet. A task that is always ready can keep the others of its worker waiting, and the
//! theorem's limit on one poll does not hold for it. `everything` has a budget for each poll. It adds
//! work to each poll of a task, so measure it.

use std::task::{Context, Poll};

/// What an operation will cost.
pub const CHEAP: u32 = 1;
pub const SYSTEM_CALL: u32 = 8;

#[inline(always)]
pub fn limited<T>(
  cx: &mut Context<'_>,
  _cost: u32,
  operation: impl FnOnce(&mut Context<'_>) -> Poll<T>,
) -> Poll<T> {
  operation(cx)
}
