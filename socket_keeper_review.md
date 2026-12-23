# Review of socket-keeper b5c1853
(authored by agents)

The move itself held against every attack below. Two things got worse than on spawn-wake 3716233. Each has a
test in `lion/tests/socket_moves_review.rs` that passes there and fails here, every time.

## 1. A socket dies with a second runtime that only borrowed it
Test: `a_socket_works_after_a_second_runtime_that_used_it_is_gone`.

A socket is made in runtime A, which polls all the time. A task on a worker of runtime B waits for it once,
so it moves to that worker. B ends, the socket goes back to A, and there it waits for ever. It cannot
move again, as `moved` is set only once. `TCB_and_limitations.md` says that a moved socket gets no events once
"that runtime is gone", but not that this breaks a program that worked.

Suggestion: let a socket move only between reactors of the same `MultiRuntime`, for example by an ID that its
block_on reactor, its workers and `Handle::block_on` share. Those end together.

## 2. A nested park takes the outer park's panic
Test: `a_nested_park_does_not_take_the_outer_parks_panic`.

A waker panics in a park, and `WAKER_PANIC` keeps that. Another waker of the same park then runs a runtime of its
own. The end of that inner park raises the outer panic, inside a `block_on` that has no part in it. If the waker
catches it, the outer `block_on` never gets a panic at all. This needs an unusual waker.

Suggestion: `park` takes what is in `WAKER_PANIC` when it starts and puts it back when it ends.

## 3. Wrong line in TOKIO_GAPS.md
"a socket polled after its own runtime is gone waits for ever, unless a worker of another one polls it": not for a
socket that was made on a worker or has moved. Its reactor counts as always polled also after it is gone, so it
does not move. The author's own test shows that such a socket does not move between workers.

## What held
Tested, 307 runs of these four tests without a failure:
- waits of two worker tasks cancelled again and again by `select!`, beside short `block_on` calls with timeouts on the
  same socket; at the end one epoll instance has it
- the first runtime dropped while workers take over 8 of its sockets
- pipes of a process that move, including their end
- a listener that moves, leaves by `into_std`, and is registered with the first reactor again

By reading:
- the second `deregister_io_resource`: once, under the kernel's lock with `moved` set; the source is the same
  number; `deregister` takes `&mut self`. The first runtime's registry is a copy that outlives the runtime.
- if the old deregistration fails, the registration keeps its reference, so late events find live memory. They only
  wake the waiters once too often.
- events in the old reactor's hand: the old resource is freed at that reactor's next poll at the earliest, and `self`
  holds it too.
- a waiter that starts during the move is in the list before the wake, or sees `moved` through the list's lock
- a closed `AsyncFd` number that means another file by then: a move registers that file. The document says so, and
  the caller broke the contract.
- park's early return on an error raises the panic too. A panic during unwinding aborts as before, unless caught.

## Not checked
- Miri, weaker memory orders, speed, the cost of a move per connection, leaks over a long time
- a failing old deregistration and a failing epoll in a park: only read, not run
- the author's model: not read or run
- a waker whose destructor panics; the kept panic would then come out of a later park (only reasoned)
- systems other than Linux; the same programs on Tokio

Also run on b5c1853, all pass: `socket_moves`, `waker_panics`, `socket_threads`, `socket_threads_review`, the unit tests
of lion-utility, `socket_without_block_on`, and Verus on lion-reactor.
