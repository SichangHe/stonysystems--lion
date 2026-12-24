crate: lion-utility
# M38 — `split` refuses though there are enough

**Target**: `Permit::split` in `sync/semaphore.rs`.
**Mutation**: it returns `None` for more than one permit.
**Violation**: the caller hears that it has too few. No permit is lost.
**Predicted catch**: `None` only if `n` is more than it has.
**Validity**: compiles.
