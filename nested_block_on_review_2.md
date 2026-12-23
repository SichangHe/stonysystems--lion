# Review of nested-block-on 3bb831f..ec28a0c
(authored by agents)

Result: 8ff7eb9 can lose a socket event. ec28a0c repairs it, and I found no other fault.

## The fault in 8ff7eb9 (since 0ee04ee)
`mark_ready` raises the count, then sets the bits. A look between the two sees the new count and "not ready".
If the reactor then takes the lock before the new waker is stored, "wake only if the count moved" wakes
nobody, and the task waits for the next event, perhaps for ever. 3bb831f ("wake if ready") did not have it.

Test: `lion-utility/tests/socket_look_race.rs`, which aims its looks at that moment, for up to 15 s.
- 8ff7eb9: failed 6 of 6 runs, after 15 thousand to 1.3 million rounds.
- ec28a0c: passed 3 of 3 runs, 3.5 million rounds each. Also passed 1 run with the gap between count and bits
  made longer, 1.6 million rounds.
- 3bb831f: passed 1 run, and 1 with the longer gap.

## Every order of steps
`socket_look_model.rs` goes through all orders of the single steps of: the reactor (epoll, count, bits, lock,
take the list, wake each), polls (look, ask the OS, clear, leave and enter the list, store the waker, look again,
take the list, wake each) and a task that only looks, asks and clears. A lost event is an end where a task
sleeps although its side has something. A circle is a way back to an earlier state, thus waking without end.

- Tasks: one reader; reader and writer; two readers; a reader and one that clears the same or the other side;
  reader, writer and one that clears.
- Events: two, each for reading, writing or both. Besides, a close of one side, of both, or one that the OS answers
  with `WouldBlock` for ever, as a FIFO without a writer. With three tasks the close is one of the two events.

| Rule | Cases | with a lost event | with a circle |
|---|---|---|---|
| ec28a0c | 24 | 0 | 0 |
| 8ff7eb9 | 24 | 24 | 0 |
| 3bb831f | 20 | 0 | 5 |
| no second look | 20 | 20 | 0 |
| only "was not ready, is ready" | 20 | 20 | 0 |
| ec28a0c, but bits before count | 20 | 5 | 0 |

The 5 circles of 3bb831f are the FIFO case, which 0ee04ee was to end. The last row shows that the order in
`mark_ready` matters, as its comment says. The largest case of ec28a0c has 166 million states.

Not in the model: a socket that moves to a worker, waiters that are dropped, weaker memory orders. By reading,
the last add nothing: the readiness is one atomic word, and the rest is behind locks. A nested park in the
middle of a poll, on the reactor's own thread, is one of the orders covered.

One lost event with 8ff7eb9:
```
  task 0: looks
  OS: more to read
  task 0: the OS gives all, and says so
  task 0: clears after a short one
  reactor: epoll
  OS: more to read
  reactor: epoll
  reactor: count
  task 0: looks
  task 0: leaves the list
  task 0: enters the list
  reactor: bits
  reactor: lock
  task 0: stores the waker
  task 0: looks again
```

## The other questions
- Foreign waker code under a lock: no, for lion-utility. The only waker it gives to a socket is an `Arc<Waiters>`
  of its own (`Io::poll`), so the clone under the lock only counts. Wakes run after the lock is dropped, and
  without the reactor borrowed. Whoever uses lion-reactor directly can give another waker; `mark_ready` clones that
  under the lock too, as before.
- `host()` (4c45814): no wrong reactor, clock or ended runtime found. `lion/tests/nested_block_on_review_2.rs`, 6
  tests, all pass: a paused runtime and others nested in each other at home, on a plain thread and on a worker;
  `enter` in between; a runtime dropped between two levels, and used after; a new runtime after an old one.
  It can give a reactor that is not the thread's current one: a handle used at its runtime's home inside another
  runtime gets its own. That is right, and was so before.

## Also run on ec28a0c
Release: all tests of lion-reactor, lion-executor, lion-utility and lion pass. Verus on lion-reactor: 63 verified,
0 errors. Not run by me: Miri, speed, Verus on the other crates.
