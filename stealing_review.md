# Review of `work-stealing` at f749e02

(authored by agents)

Reviewed against cc33534 by an agent that did not write it. Each fault below has a test that fails,
in debug and in release, unless it is marked "from reading". The tests are `bug_*` in
`lion/tests/stealing_review.rs`; `control_*` there pass. Nothing was fixed here.

    cd lion && cargo test --test stealing_review

No fault was found in the core for programs that keep one runtime and whose wakers and destructors
are ordinary: no lost wake, no lost or double-polled task, no memory error.

## New faults, the worst first

1. **Another runtime inside a task breaks the worker for the tasks after it.** For example
   `lion::runtime::Handle::current().block_on(..)` without `block_in_place`. Tokio refuses that with
   a panic in the task that does it. Here that task succeeds and others pay:
   - `lion::spawn` panics in every later task on this worker, for good: `Drop for Runtime` takes
     `CURRENT_HANDLE`, and the worker sets it only once.
     (`bug_handle_block_on_in_a_task_breaks_spawn_on_that_worker_for_good`)
   - sleeps and new sockets panic with "ReactorHandle used outside reactor context" until the
     worker's next look at its reactor. `StealingRuntime::block_on` in a task does this, too:
     `Driver::leave` sets "none" instead of the outer reactor.
     (`bug_handle_block_on_in_a_task_breaks_the_next_tasks_sleep`,
     `bug_nested_stealing_block_on_breaks_the_next_tasks_sleep`)
   - outside of tasks, `StealingRuntime::block_on` breaks a `Runtime` that lives on the same thread.
     (`bug_stealing_block_on_breaks_a_one_thread_runtime_of_the_same_thread`)

   Between two one-thread runtimes cc33534 has this fault already.
2. **A foreign timer kills the worker.** `Runtime::new` in a task leaves the worker's
   `RETURNED_TIMERS` set, so the sleeps of the inner runtime name the worker as their home. If one is
   dropped on another thread, `Reactor::deregister_returned` asks `wheel.contains` about a timer of
   another wheel, against its precondition; it does not ask `wheel.owns`. In the test,
   `swap_remove` then panics out of bounds. That call is outside `park`'s `catch_unwind`, so the
   worker's thread ends, and with one worker all its tasks hang. From reading: with other positions
   it would silently remove another task's timer instead. The accesses are bounds-checked, so this
   is not a memory error. (`bug_a_nested_runtimes_sleep_dropped_elsewhere_cancels_other_tasks_sleeps`)
3. **`lion::spawn` in a destructor at shutdown panics, and two of them abort the process.** The
   comment in `Drop for StealingRuntime` says that such a spawn "is refused". But the dropping thread
   has no `CURRENT_HANDLE`. One panic is caught by `finish`; if a future holds two such values, the
   second panics during unwinding. Tokio allows both (control, with its one-thread runtime).
   At cc33534 `Runtime` panics here, too. (`bug_spawn_in_a_destructor_at_shutdown_panics`,
   `bug_two_spawns_in_destructors_at_shutdown_abort`)
4. **A waker that panics loses socket events of other tasks.** `Driver::park` catches the panic and
   goes on, but the events of that `epoll_wait` that come after it are never noted, and epoll does not
   report them again. 10 of 20 tasks waited forever. It needs a user's waker that panics. Timers are
   not affected: those left over are due at the next `park`.
   (`bug_a_panicking_waker_loses_other_tasks_socket_events`)
5. **A runtime dropped in one of its own tasks leaks the others.** `Drop` joins its own thread; that
   panics ("Resource deadlock avoided"), and the rest of `Drop` does not run. The other tasks are never
   dropped, so whoever awaits one hangs. Tokio also panics there, but says why.
   (`bug_a_runtime_dropped_in_its_own_task_never_drops_the_others`)

## An older fault, also at cc33534

- `TcpStream::try_io` ignores its `interest` and always clears "readable". After a *write* that would
  block, a read waits although its data is there.
  (`bug_also_in_base_try_io_of_a_write_loses_a_reads_event`)

## From reading only, minor

- `deregister_returned` and `flush_pending_deregister` drop users' wakers outside of
  `catch_unwind`: one whose destructor panics ends the worker's thread.
- `Waiters` wakes its wakers in a loop: if one panics, those after it are not woken.
- `JoinSender::complete` calls the waker with the `JoinState` locked: a waker that polls the handle at
  once deadlocks. cc33534 has this, too.

## The TCB file

No claim about the new code was found to be false. The entries that the branch removed from "Known
problems" (a socket used on another thread, two threads on one socket, one waker per direction)
are fixed as far as reading and the runs below show.

## What was run without a failure

- `lion/tests/stealing.rs`, release: 287 times on 8 cores; then about 200 times a part of its tests in
  6 processes on 4 cores.
- Miri, `lion/tests/stealing_review_miri.rs`: 48 seeds.
- Miri with tree borrows, 8 seeds: that file, and the 12 tests of `lion/tests/stealing.rs` that Miri
  can run. The 6 others, among them those with sockets, are switched off for Miri, so sockets used on
  two threads were tested only natively.

## What was not done

- Not read: `lion-timer-wheel` apart from `Timer`, `contains`, `owns` and popping due timers; the
  proofs; most of `lion-reactor/src/reactor/` (`register.rs`, `waker.rs`, and `park.rs` in part);
  `lion-utility/src/sync/` apart from the diff of `mutex.rs`; the bodies of the tests in
  `lion/tests/stealing.rs`; examples and benchmarks.
- Verus was not run, nor ThreadSanitizer. Only x86-64 was tested, so orderings on weaker CPUs rest on
  Miri and reading.
- Speed was not looked at.
