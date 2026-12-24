//! A task's word, in its header: flags, and above them the number of references to the task.
//! 🧑 "The flags. I think the number of references and. The flags can go into the same. 64 bit."
//!
//! The widths stand only here: `FLAGS` says which bits are flags, and the rest follows from it. An
//! operation on the flags must leave the count alone, so none is a store or a swap.

use vstd::prelude::*;

verus! {

/// The bits that are flags: the lowest 8.
pub const FLAGS: u64 = 0xff;
/// The bits that count references: all others, 56.
pub const REFS: u64 = !FLAGS;
/// One reference.
pub const ONE_REF: u64 = FLAGS + 1;
/// Half of the references that the word can count.
pub const HALF_OF_REFS: u64 = REFS / 2;

/// Whoever sets this flag while no other is set has won the wake, and must put the task into the
/// queue. The worker clears it when it starts a poll.
pub const QUEUED: u64 = 1;
pub const RUNNING: u64 = 2;
/// The task finished, or its executor went away before it did. The other flags mean nothing then.
pub const DONE: u64 = 8;
/// The task is not yet among the live tasks.
pub const NEW: u64 = 16;
/// Stands in for `block_on`'s future.
pub const BLOCK_ON: u64 = 32;

/// From one state to the next, where the first is certain.
pub const NEW_TO_QUEUED: u64 = 17;
pub const NEW_TO_BLOCK_ON: u64 = 48;
pub const QUEUED_TO_RUNNING: u64 = 3;

/// The word of a new task.
pub const NEW_WITH_2_REFS: u64 = NEW + 2 * ONE_REF;

pub open spec fn flags_in(word: u64) -> u64 {
  word & FLAGS
}

pub open spec fn n_refs_in(word: u64) -> nat {
  ((word & REFS) / ONE_REF) as nat
}

/// These are flags.
pub open spec fn are_flags(flags: u64) -> bool {
  flags & FLAGS == flags
}

proof fn lemma_layout()
  ensures
    FLAGS & REFS == 0,
    REFS == !FLAGS,
    ONE_REF == add(FLAGS, 1) && ONE_REF & FLAGS == 0,
{
  assert(FLAGS & REFS == 0 && ONE_REF & FLAGS == 0) by (compute);
}

pub proof fn lemma_flags()
  ensures
    are_flags(QUEUED) && are_flags(RUNNING) && are_flags(DONE),
    are_flags(NEW_TO_QUEUED) && are_flags(NEW_TO_BLOCK_ON) && are_flags(QUEUED_TO_RUNNING),
    NEW ^ NEW_TO_QUEUED == QUEUED,
    NEW ^ NEW_TO_BLOCK_ON == BLOCK_ON,
    QUEUED ^ QUEUED_TO_RUNNING == RUNNING,
{
  assert(are_flags(QUEUED) && are_flags(RUNNING) && are_flags(DONE)) by (compute);
  assert(are_flags(NEW_TO_QUEUED) && are_flags(NEW_TO_BLOCK_ON) && are_flags(QUEUED_TO_RUNNING)) by (compute);
  assert(NEW ^ NEW_TO_QUEUED == QUEUED && NEW ^ NEW_TO_BLOCK_ON == BLOCK_ON && QUEUED ^ QUEUED_TO_RUNNING == RUNNING) by (compute);
}

pub proof fn lemma_new()
  ensures
    flags_in(NEW_WITH_2_REFS) == NEW,
    n_refs_in(NEW_WITH_2_REFS) == 2,
{
  assert(flags_in(NEW_WITH_2_REFS) == NEW) by (compute);
  assert((NEW_WITH_2_REFS & REFS) / ONE_REF == 2) by (compute);
}

pub proof fn lemma_set_flags(word: u64, flags: u64)
  requires are_flags(flags),
  ensures
    flags_in(word | flags) == flags_in(word) | flags,
    n_refs_in(word | flags) == n_refs_in(word),
{
  lemma_layout();
  let (f, r) = (FLAGS, REFS);
  assert((word | flags) & f == (word & f) | flags && (word | flags) & r == word & r) by (bit_vector)
    requires flags & f == flags, f & r == 0;
}

pub proof fn lemma_flip_flags(word: u64, flags: u64)
  requires are_flags(flags),
  ensures
    flags_in(word ^ flags) == flags_in(word) ^ flags,
    n_refs_in(word ^ flags) == n_refs_in(word),
{
  lemma_layout();
  let (f, r) = (FLAGS, REFS);
  assert((word ^ flags) & f == (word & f) ^ flags && (word ^ flags) & r == word & r) by (bit_vector)
    requires flags & f == flags, f & r == 0;
}

pub proof fn lemma_clear_flags(word: u64, flags: u64)
  requires are_flags(flags),
  ensures
    flags_in(word & !flags) == flags_in(word) & !flags,
    n_refs_in(word & !flags) == n_refs_in(word),
{
  lemma_layout();
  let (f, r) = (FLAGS, REFS);
  assert((word & !flags) & f == (word & f) & !flags && (word & !flags) & r == word & r) by (bit_vector)
    requires flags & f == flags, f & r == 0;
}

/// Also read from the end: one reference less.
pub proof fn lemma_one_more_ref(old: u64, new: u64)
  requires new == old + ONE_REF,
  ensures
    flags_in(new) == flags_in(old),
    n_refs_in(new) == n_refs_in(old) + 1,
{
  lemma_layout();
  let (f, r, one) = (FLAGS, REFS, ONE_REF);
  assert(new == add(old, one) && old <= new);
  assert(new & f == old & f && new & r == add(old & r, one) && old & r <= sub(0xffff_ffff_ffff_ffff, one)) by (bit_vector)
    requires f & r == 0, r == !f, one == add(f, 1), one & f == 0, new == add(old, one), old <= new;
  assert((new & r) as int == one + (old & r));
  vstd::arithmetic::div_mod::lemma_div_plus_one((old & r) as int, one as int);
}

/// So its count can go down by one.
pub proof fn lemma_has_ref(word: u64)
  requires n_refs_in(word) >= 1,
  ensures word >= ONE_REF,
{
  let r = REFS;
  assert(word & r <= word) by (bit_vector);
}

/// `drop_ref` knows the last reference so.
pub proof fn lemma_last_ref(word: u64)
  ensures word & REFS == ONE_REF <==> n_refs_in(word) == 1,
{
  lemma_layout();
  let (f, r, one) = (FLAGS, REFS, ONE_REF);
  let count = word & r;
  assert(count & f == 0) by (bit_vector)
    requires f & r == 0, count == word & r;
  assert(n_refs_in(word) == 1 ==> one <= count < 2 * one);
  if one <= count && count - one < one {
    let rest = (count - one) as u64;
    assert(rest == 0) by (bit_vector)
      requires count & f == 0, one == add(f, 1), one & f == 0, rest == sub(count, one), rest < one, one <= count;
  }
}

}
