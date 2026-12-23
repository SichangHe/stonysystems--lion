# Review of socket-wake b4ed0fe
(authored by agents)

No fault found in the fix. One gap in its tests, closed by this branch.

## Gap: nothing tests the clears after a short read or write
With `seen` replaced by a fresh readiness at the two clears in `lion-utility/src/net/stream.rs`, one run of
all 8 tests of `socket_threads.rs` still passed. `lion-utility/tests/socket_threads_review.rs` has a
fixed-order test for each. They replace the C functions `recv` and `send` in the test program, so that the
event comes after the call and before the clear. Both pass on b4ed0fe and fail with that change.

## What was attacked
- `mark_ready` against `readiness`, `clear` and `set_waker_elsewhere`: `socket_wake_model.py` goes
  through every interleaving of one direction, with 1 waiter and 3 writes or 2 waiters and 2 writes, and with
  closing. No event is lost. It does lose events if the clear ignores `seen`, if the second look is left out,
  or if the bits are set before the count.
- several waiters: in the model, by reading, and `several_threads_wait_for_one_stream` (3 threads, 20,000
  rounds). All waiters are woken, and each clears only what it saw.
- `ready()` with both directions and the guard: right. Bits and `seen` come from the same word, read at the
  direction that answered, so `seen` is not too new for the other one. Tested.
- `set_waker` inside a park: a timer's waker that polls a socket, whose event the same park has already
  polled, gets its wake. Tested.

## Small points, only reasoned
- A side marked closed stays ready. If the OS still says `WouldBlock` there (a FIFO that gets a new writer),
  a poll on another thread wakes itself again and again until data comes. No event is lost.
- A socket polled after its own runtime is gone waits for ever. Tokio gives an error there. It is
  related to the known problem that a socket gets events only while its own thread polls.

## Checked
Both test files: 25 more runs on b4ed0fe, one on spawn-wake 9d4a058, no failure. The `io_resource` tests pass.
Verus on lion-reactor and lion-utility: 0 errors.

## Not checked
- the model assumes one global order of steps, so not weaker memory orders; no Miri run here
- the model has one direction only, and takes the loop in `clear` as one step
- the bench's hang program, speed, and the other test suites: not run again
- systems other than Linux; pipes and UDP on another thread
