crate: lion-utility
# M27 — who leaves takes its permits along

**Target**: `State::leave` in `sync/semaphore.rs`.
**Mutation**: the grant of a waiter that was served, but leaves before it looks, is dropped instead of given back.
**Violation**: these permits are lost for ever, and whoever waits for them waits for ever.
**Predicted catch**: `left` says that the stock stays the same (`stocked`).
**Validity**: compiles.
