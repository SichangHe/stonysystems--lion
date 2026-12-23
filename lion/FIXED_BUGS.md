# Bugs fixed on branch `tokio-parity`
(authored by agents)

Real bugs only; missing features are in `TOKIO_GAPS.md`. Not reported anywhere yet.

- each bug is in both cc33534, where the branch starts, and upstream `main` at d728be2
  - at d728be2 shown: the program named in brackets goes wrong there, and is `ok` on this branch
    - the first two bugs are shown with Miri instead
  - at cc33534 from reading only
  - "same file": the file is identical in both; otherwise only the relevant lines were compared
- the programs are in `lion/examples/fixed_bugs.rs`: `cargo run --example fixed_bugs [-- NAME]`
  - to run them at d728be2: copy the file there, add the dev-dependency `futures-util`, and set
    `RUSTFLAGS="--cfg d728be2"`
  - "hangs" there means no end after 5 s
- tests are in `lion-utility/tests/` unless a path is given

## First to look at

- two threads can use the data of a locked `Mutex` at once through `&MutexGuard`, though it may
  be a `Cell`, which only one thread may use: a data race in safe code
  - the guards were `Sync` by default, whatever the data; found by exxact_lion_pointers.md
  - 440d907 here, and ee81091 on branch `mutex-guard-sync` for the older code
  - the doctests of `Guard` in `lion-utility/src/sync/mutex.rs`: such a program must not compile
  - shown with Miri at d728be2, with only the crate `lion`: "Data race detected", for
    `MutexGuard` and `OwnedMutexGuard`; the program is at the end
  - in both: `sync/mutex.rs`, same file
- the current reactor was a raw pointer, which dangled if the reactor was dropped before its
  guard; a waker that used a timer while the reactor woke it got a second `&mut Reactor`
  - undefined behaviour; 694eb4e
  - tests `a_guard_keeps_its_reactor`, `a_waker_cannot_use_the_reactor_during_a_park` in
    `lion-reactor/src/`
  - shown with Miri at d728be2, by calling `lion_reactor` directly, all in safe code:
    - use after free: `enter` a `Reactor`, drop it, then call `ReactorHandle::register_timer`
    - a waker that calls `register_timer` during `park`: against the rules of both of Miri's
      models of borrowing, Stacked and Tree Borrows
    - with only the crate `lion`, no use after free was found, but both models reject a program
      that opens a TCP listener in `block_on` and drops the runtime
      - these models are still experimental, and nothing visible goes wrong
  - in both: `lion-reactor/src/reactor/enter.rs`, same file
- a socket or `yield_now` inside `FuturesUnordered` or the like hangs: it wakes the task, not
  the waker that polled it, so the combinator never polls it again
  - 05d7136; `sockets.rs`: `a_socket_wakes_the_waker_that_polled_it`
  - shown [`socket_in_futures_unordered`, `yield_in_futures_unordered`]
  - in both: they ignore `cx` and call `create_reactor_waker_for_current` or `defer_current`
- if an `mpsc` receiver is dropped, what is queued lives as long as the senders, so a task that
  sent a request with a `oneshot::Sender` for the answer waits forever
  - 440d907; `channels.rs`: `a_dropped_mpsc_receiver_drops_what_is_queued`
  - shown [`request_queued_when_the_receiver_goes`]
  - in both: `sync/mpsc.rs`, same file

## Something waits forever

- the `JoinHandle` of a task that panicked, or whose runtime was dropped, never finishes
  - the panic leaves `block_on` instead
  - a04c675; `panic_abort.rs`: `panicking_task_yields_panic_error_and_runtime_keeps_running`,
    `handle_of_task_dropped_with_its_runtime_resolves_cancelled`
    - the idea and the tests are Shuai Mu's, upstream a2c8fc8
  - shown [`panic_in_a_task`, `handle_of_a_dropped_runtime`]
  - in both: `types/join_handle.rs`, same file
- a panic in `spawn_blocking` ends a thread of the pool, and what is queued there never runs
  - a04c675; `panic_abort.rs`: `panicking_blocking_closure_yields_panic_error_and_pool_keeps_working`
  - shown [`panic_in_a_blocking_closure`]
    - with `LION_BLOCKING_THREADS=1`; with more threads only the queue of one is lost
  - in both: `lion-executor/src/blocking.rs`
- a blocking closure that waits for a later one hangs if both are queued on one pool thread
  - 9e954fa; `files.rs`: `blocking_closures_may_wait_for_later_ones`
  - shown [`blocking_closure_waits_for_a_later_one`]
  - in both: `lion-executor/src/blocking.rs`
- if the last data and the end of a stream come in one event, and a read is not filled, the
  next read never sees the end
  - 6ff7f0c; `sockets.rs`: `data_and_the_end_of_a_stream_may_come_together`
  - shown [`data_and_end_in_one_event`]
  - in both: a short read clears the readiness, and no further event comes
- of two tasks that wait for the same direction of one socket, only the last one is woken
  - 712fd53; `sockets.rs`: `many_tasks_accept_and_receive_on_one_socket`
  - shown [`two_tasks_accept`]
  - in both: the reactor keeps one waker for each direction
- after `Receiver::close`, `mpsc`'s `recv` waits until all senders are gone
  - 440d907; `channels.rs`: `a_closed_mpsc_channel_ends_once_it_is_empty`
  - shown [`recv_after_close`]
  - in both: `sync/mpsc.rs`, same file
- two `borrow`s of one `watch` channel on one thread deadlock
  - 440d907; `channels.rs`: `a_watch_value_can_be_borrowed_twice`
  - shown [`two_borrows_of_a_watch`]
  - in both: `sync/watch.rs`, same file
- `notify_waiters` misses a `Notified` that was made before it but not polled yet
  - a02b039; `cancel.rs`: `notify_waiters_reaches_one_made_before_it`
  - shown [`notify_waiters_before_the_first_poll`]
  - in both: `sync/notify.rs`, same file

## Something else goes wrong

- with two runtimes on one thread, timers, sockets and `spawn` use the one made last, and
  dropping either leaves the other without a current runtime
  - 694eb4e, 411b3b3; `runtime_context.rs`: `each_of_two_runtimes_has_its_own_timers_and_tasks`
  - shown [`two_runtimes_spawn`, `two_runtimes_sleep`, `two_runtimes_one_dropped`]
  - in both: `Runtime::with_config` and its `drop`
- a sleep ends up to 1 ms early
  - 2c7f787; `time.rs`: `a_sleep_never_ends_early`
  - shown [`sleep_ends_early`]
  - in both: `lion-reactor/src/types/time.rs`, same file, rounds the time down
- the first tick of `interval` comes after one period, not at once as in Tokio
  - 2c7f787; `time.rs`: `an_interval_ticks_at_once_and_then_once_per_period`
  - shown [`first_tick`]
  - in both: `time/interval.rs`, same file
- `TcpStream::poll_read_ready` wakes itself without end until data comes, which uses a full CPU
  - 712fd53; `sockets.rs`: `poll_read_ready_waits_without_spinning`
  - shown [`poll_read_ready_spins`]
  - in both: `net/tcp/stream.rs`
- a name lookup in `connect` or `bind` blocks all tasks of the runtime
  - 712fd53; `sockets.rs`: `names_are_looked_up_off_the_runtime_thread`
  - shown [`names_are_looked_up_off_the_thread`]
  - in both: `net/addr.rs`, same file
    - the program's own address type notes the thread; no slow lookup was timed
- `connect` gives up if the first address refuses, though a name may have more
  - ce78712; `streams.rs`: `connect_and_bind_try_all_addresses`
  - shown [`connect_tries_all_addresses`]
  - in both: `TcpStream::connect` returns the first attempt's result
    - this program and the one for name lookup need d728be2's `ToSocketAddrs`, so on this branch
      only the tests check it
- dropping an `OwnedWriteHalf` does not tell the other side that the stream ends
  - ce78712; `streams.rs`: `halves_run_in_different_tasks`
  - shown [`dropped_write_half`]
  - in both: the half has no `drop`
- `notify_one` keeps a permit for each call; Tokio's keeps one
  - 440d907; `channels.rs`: `notify_keeps_one_permit`
  - shown [`notify_one_twice`]
  - in both: `sync/notify.rs`, same file
- `watch` and `broadcast` accept a value when no receiver is left, and `broadcast` counts
  senders as receivers
  - 440d907; `channels.rs`: `watch_tells_that_nobody_listens`,
    `broadcast_knows_its_receivers`
  - shown [`watch_without_receivers`, `broadcast_without_receivers`]
  - in both: `sync/watch.rs` and `sync/broadcast.rs`, same files
- `#[lion::main]` and `#[lion::test]` read `flavor` and `worker_threads` and ignore them
  - ba3862e; `lion/tests/facade.rs`: `a_test_runs_on_many_threads`
  - shown [`flavor_is_ignored`]
  - in both: `lion-macro/src/lib.rs`, same file

## On upstream's branch `srpc-lion`

Run at d697b77, its tip on 2026-12-23, with the programs unchanged; the two runs of `fixed_bugs`
agree. The branch is Shuai Mu's and rebuilds the sockets and what happens at a panic.

- fixed
  - `socket_in_futures_unordered`
  - `data_and_end_in_one_event`
  - `poll_read_ready_spins`
  - `panic_in_a_blocking_closure`, `panic_in_a_task`, `handle_of_a_dropped_runtime`
- still there, shown with Miri, under both of its models of borrowing
  - the data race through `&MutexGuard` and `&OwnedMutexGuard`
  - the use after free, if the reactor is dropped before its guard
  - the second `&mut Reactor`, if a waker registers a timer during `park`
- still there, a hang
  - `yield_in_futures_unordered`: `yield_now` still ignores `cx`
  - `two_tasks_accept`
  - `request_queued_when_the_receiver_goes`
  - `two_borrows_of_a_watch`
  - `blocking_closure_waits_for_a_later_one`, `recv_after_close`,
    `notify_waiters_before_the_first_poll`, `dropped_write_half`
- still there, a wrong result
  - `sleep_ends_early`, `first_tick`, `notify_one_twice`, `watch_without_receivers`,
    `broadcast_without_receivers`, `flavor_is_ignored`
- changed: `two_runtimes_*`; a second runtime on a thread now panics on purpose, with a clear message
- not run: `connect_tries_all_addresses`, `names_are_looked_up_off_the_thread`

## Looked at, and no race found

- one TCP listener, or the two halves of a TCP stream, used by two threads at once at d728be2
  - safe code can do this, and both threads then get a `&mut` to the same kernel or stream
    - from reading: against Rust's rules, but a poll writes nothing there, as the kernel's log
      exists only in proofs
  - Miri finds no data race, also with 6 other thread schedules under Tree Borrows
    - with runtimes that are never dropped, or with the check of borrows off; otherwise it stops
      at the reactor's pointer first
  - `UdpSocket`: from reading the same; Miri has no UDP
  - a whole `TcpStream` cannot: its reads and writes need `&mut`
- apart from races, a socket used on another thread than its reactor's can miss a wake; this is
  a known problem, not fixed here

## Programs for Miri

With `MIRIFLAGS="-Zmiri-disable-isolation"` at d728be2. A test in `lion/tests/`:

```rust
let mutex = lion::sync::Mutex::new(std::cell::Cell::new(0));
let guard = mutex.try_lock().unwrap();
std::thread::scope(|s| {
  s.spawn(|| guard.set(1));
  s.spawn(|| guard.set(2));
});
```

A test in `lion-reactor/tests/`:

```rust
let guard = {
  let IoResult::Ok((mut reactor, _)) = Reactor::new() else { panic!() };
  reactor.enter()
};
// `waker` is any `std::task::Waker`. Use after free:
let _ = ReactorHandle::new().register_timer(Instant { inner: 1000 }, Waker::from_std(waker));
drop(guard);
```

And with a `waker` whose `wake` calls `register_timer` itself:

```rust
let IoResult::Ok((mut reactor, _)) = Reactor::new() else { panic!() };
let guard = reactor.enter();
let soon = Instant { inner: Instant::now().inner + 2 };
let _ = ReactorHandle::new().register_timer(soon, Waker::from_std(waker));
std::thread::sleep(std::time::Duration::from_millis(10));
let _ = reactor.park(Some(Duration::from_millis(0)));
drop(guard);
```
