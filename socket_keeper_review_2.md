# Review of socket-keeper b5c1853..3ccf078
(authored by agents)

Both faults of the first review are fixed. Three new findings; each has a test that passes on 3716233 and fails
here every time.

## 1. `block_on` in a thread-local's destructor aborts the program
Test: `lion/tests/thread_exit.rs`. No waker panics in it.

`WAKER_PANIC` has a destructor, so the slot can be gone when a thread exits. Every park uses it, and std
panics then. It came with 9b7a720, so b5c1853 should have it too (not run there); the first review missed it.

Suggestion: a slot without a destructor. With `Cell<Option<ManuallyDrop<Panic>>>` the test passes; a park empties the
slot anyway.

## 2. A socket that a worker took over stops while an unrelated task blocks that worker
Test: `block_on_reads_from_a_socket_that_a_worker_used_while_another_task_blocks_that_worker` in
`lion/tests/socket_moves_review_2.rs`.

A task on the worker reads once and returns the socket to `block_on`. Another task there is in
`block_in_place` and waits for what `block_on` does after its next read. Neither goes on. On 3716233 the thread of
`block_on` polled the socket itself. TOKIO_GAPS.md says that such a socket gets no events while its worker is
blocked, but names only `Handle::block_on` on the worker as the case. Here the task that blocks never touches
the socket.

I see no small fix: it is the price of moving to one worker. If accepted, the line should name this case.

## 3. The claim about foreign code in a park is not true for lion-reactor's own API
Test: `lion-reactor/tests/clone_panics.rs`.

`mark_ready` clones the socket's waker, after others may have been woken and outside `wake_in_park`. If the clone
panics, the park ends without `resume_waker_panic`, and the next park raises the old panic. Not reachable
through lion-utility: its sockets give the reactor only an `Arc` of their own. Either the comment says so, or `park`
starts by emptying the slot.

Otherwise the claim held by reading: wakers are used up, and dropped, inside the `catch_unwind`; released
resources and their wakers are freed before the poll, so before the first wake; the events and timers own no
foreign code.

## The changed test
`the_first_runtime_is_dropped_during_the_moves` is as strong as before for what it attacks. It still fails on
3716233. In one run here, of 1600 moves 298 came after the first reactor was gone and 1302 before, so they do
overlap. The first reactor was never polled during the moves, in the old form neither. The new
`the_first_reactor_is_polled_and_dropped_during_the_moves` does that (611 after, 989 before), and holds.

## Checked
27 more rounds of `socket_moves_review` and the new test above: no failure. `socket_moves`, `waker_panics`,
`socket_threads` and lion-utility's unit tests pass.

By reading: `Group` is set before the reactor can have a socket; workers never give sockets away; a
`Handle::block_on` on a runtime with one thread has no group, so nothing changes there.

## Not checked
- Verus, Miri, speed, the other suites
- a worker that ends alone because a waker panics in its park: named in TCB_and_limitations.md, not run
- the same programs on Tokio
