crate: lion-executor
# M89 — a wake that finds the mark takes no lock

**Target**: `WokenQueue::wake`, for a task that this worker stole but has not put into its queue yet.
**Mutation**: look for the mark before the lock, and return if it is there.
**Liveness violation**: the next poll may miss what the waking thread wrote before the wake.
**Predicted catch**: none: Verus accepts it. The test `a_wake_between_the_holds_comes_before_the_poll` fails under Miri with a data race.
**Validity**: compiles.
