crate: lion-executor
# M78 — the count of references spills into the flags

**Target**: `ONE_REF` in `types/task_word.rs`.
**Mutation**: half of it, which is the highest of the flags.
**Violation**: with an odd count an idle task seems to have a flag, so its wakes win nothing and it never runs again.
**Predicted catch**: `lemma_layout`: one reference is no flag.
**Validity**: compiles; the tests of lion-utility must fail or hang.
