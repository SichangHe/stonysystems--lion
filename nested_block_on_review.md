# Review of nested-block-on 3bb831f against 7f7c8a1
(authored by agents)

Tests: `lion/tests/nested_block_on_review.rs`. Five of its 16 fail here: two for finding 1, two for
finding 2, one for finding 3.

## 1. A socket's event can be lost if the nested call runs in the middle of that socket's poll
Tests: `an_event_that_a_park_in_the_middle_of_a_sockets_poll_takes`,
`an_event_that_a_destructor_of_the_replaced_waker_takes`. Both pass on 7f7c8a1.

`ReactorHandle::set_waker` does not look at the readiness again on the reactor's own thread: "On its own
reactor's thread no event can have come since". That was true while a poll could not park. Now foreign code
that `Io::poll` runs between its look and `set_waker` can: the clone of the new waker, and the destructor of the
one it replaces. If that calls `Handle::block_on`, the inner park takes the event, and nobody is woken. The
task waits for ever. The second case can happen in ordinary code, if rarely: the old waker is the last to hold a
future whose destructor blocks to clean up.

Fix, tried: look again after storing the waker on the own thread too, and wake if ready, outside the borrow of the
reactor. Both tests pass with it, and so do the suites of lion-utility and eight test files of lion. It costs
one more atomic load, and as I wrote it one clone of the waker, for each wait.

## 2. With `Runtime::handle()` on a worker, only the first level uses the worker's reactor
Tests: `the_runtimes_handle_twice_on_a_worker`, `the_runtimes_handle_entered_on_a_worker`. They hang on
7f7c8a1 too, so nothing got worse, but the text of `block_on` and TOKIO_GAPS.md promise that they work.

`host` finds the worker through the current handle. `runtime.handle().block_on(..)` or `.enter()` in a task makes
the runtime's own handle the current one, whose reactor is on another thread. A further `block_on` inside then
finds no host and makes a new reactor, and a socket of the worker gets no events. With `Handle::current()` at every
level it works.

Suggestion: ask the thread's current reactor for its group, not the current handle. After `enter` there is no
current reactor on the worker, so that case needs more, or a line in TOKIO_GAPS.md.

## 3. A paused clock now jumps to timers of the tasks outside
Test: `a_paused_clock_while_a_nested_call_waits_for_another_thread`. Passes on 7f7c8a1.

The inner call waits for a plain thread, which the clock does not know of, and a task outside has a timer in an
hour. The clock goes forward by an hour. Before, the inner reactor had no timer, so it stood still.
`Runtime::block_on` has always done this, so it may be right; it is only a change that no text names.
`spawn_blocking` holds the clock.

## What held
- Lost wakes: a task gets 3000 messages from another thread beside nested calls that end at once, yield, sleep,
  panic, nest twice, or have another runtime between. 7 runs, no loss. Without the interrupt in `SetFlagsAgain`
  it fails in 7 of 7. The part of `BLOCK_ON_WOKEN` was not left out here.
- Three levels of two runtimes in the order first, second, first, with the futures of all levels woken by another
  thread, 100 rounds: none is late.
- `Runtime::handle()` at home before, inside and after `block_on`, with one socket that then goes to a worker.
- A timer that ends in the middle of its own poll; sleeps with other clocks and `enter` between, none early.
- Destructors of tasks that block on a socket while the runtime ends, with one thread and with a worker.
- A nested call that waits while events and timers of outer tasks are due uses under 50 ms of CPU time in 500 ms.
- A process inside.
By reading: `flush_pending_deregister` and freeing in the middle of a poll; an `AsyncFd` guard, whose clear
compares the count; budget and task IDs.

The 11 tests that pass were repeated 7 times. The suites of lion-executor and lion-reactor pass on 3bb831f.

## Not checked
- Verus, Miri, speed
- the whole suite of lion; the suites named under 1 ran only with the trial fix
- a waker of an outer task that panics in the inner park: the panic then goes to the inner call
- the same programs on Tokio; how late sleeps end
