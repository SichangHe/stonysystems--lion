# Bugs fixed on branch `tokio-parity`
(authored by agents)

Real bugs only; missing features are in `TOKIO_GAPS.md`. Not reported anywhere yet.

- "in both": cc33534, where the branch starts, and upstream `main` at d728be2 have the bug
  - known from reading their code; nothing was run on d728be2
  - "same file": the file is identical in both; otherwise only the relevant lines were compared
- tests are in `lion-utility/tests/` unless a path is given
- seen to fail on the old code: only the tests marked (fails before)
  - for the others this was not noted, so run them on the old code before reporting

## First to look at

- the current reactor was a raw pointer, which dangled if the reactor was dropped before its
  guard; a waker that used a timer while the reactor woke it got a second `&mut Reactor`
  - undefined behaviour; 694eb4e
  - tests `a_guard_keeps_its_reactor`, `a_waker_cannot_use_the_reactor_during_a_park` in
    `lion-reactor/src/`
  - in both: `lion-reactor/src/reactor/enter.rs`, same file
- a socket or `yield_now` inside `FuturesUnordered` or the like hangs: it wakes the task, not
  the waker that polled it, so the combinator never polls it again
  - 05d7136; `sockets.rs`: `a_socket_wakes_the_waker_that_polled_it` (fails before)
  - in both: they ignore `cx` and call `create_reactor_waker_for_current` or `defer_current`
- if an `mpsc` receiver is dropped, what is queued lives as long as the senders, so a task that
  sent a request with a `oneshot::Sender` for the answer waits forever
  - 440d907; `channels.rs`: `a_dropped_mpsc_receiver_drops_what_is_queued` (fails before)
  - in both: `sync/mpsc.rs`, same file

## Something waits forever

- the `JoinHandle` of a task that panicked, or whose runtime was dropped, never finishes
  - the panic leaves `block_on` instead
  - a04c675; `panic_abort.rs`: `panicking_task_yields_panic_error_and_runtime_keeps_running`,
    `handle_of_task_dropped_with_its_runtime_resolves_cancelled`
    - the idea and the tests are Shuai Mu's, upstream a2c8fc8
  - in both: `types/join_handle.rs`, same file
- a panic in `spawn_blocking` ends a thread of the pool, and what is queued there never runs
  - a04c675; `panic_abort.rs`: `panicking_blocking_closure_yields_panic_error_and_pool_keeps_working`
  - in both: `lion-executor/src/blocking.rs`
- a blocking closure that waits for a later one hangs if both are queued on one pool thread
  - 9e954fa; `files.rs`: `blocking_closures_may_wait_for_later_ones`
  - in both: `lion-executor/src/blocking.rs`
- if the last data and the end of a stream come in one event, and a read is not filled, the
  next read never sees the end
  - 6ff7f0c; `sockets.rs`: `data_and_the_end_of_a_stream_may_come_together`
  - in both: a short read clears the readiness, and no further event comes
- of two tasks that wait for the same direction of one socket, only the last one is woken
  - 712fd53; `sockets.rs`: `many_tasks_accept_and_receive_on_one_socket`
  - in both: the reactor keeps one waker for each direction
- after `Receiver::close`, `mpsc`'s `recv` waits until all senders are gone
  - 440d907; `channels.rs`: `a_closed_mpsc_channel_ends_once_it_is_empty` (fails before)
  - in both: `sync/mpsc.rs`, same file
- two `borrow`s of one `watch` channel on one thread deadlock
  - 440d907; `channels.rs`: `a_watch_value_can_be_borrowed_twice` (fails before)
  - in both: `sync/watch.rs`, same file
- `notify_waiters` misses a `Notified` that was made before it but not polled yet
  - a02b039; `cancel.rs`: `notify_waiters_reaches_one_made_before_it`
  - in both: `sync/notify.rs`, same file

## Something else goes wrong

- with two runtimes on one thread, timers, sockets and `spawn` use the one made last, and
  dropping either leaves the other without a current runtime
  - 694eb4e, 411b3b3; `runtime_context.rs`: `each_of_two_runtimes_has_its_own_timers_and_tasks`
  - in both: `Runtime::with_config` and its `drop`
- a sleep ends up to 1 ms early
  - 2c7f787; `time.rs`: `a_sleep_never_ends_early`
  - in both: `lion-reactor/src/types/time.rs`, same file, rounds the time down
- the first tick of `interval` comes after one period, not at once as in Tokio
  - 2c7f787; `time.rs`: `an_interval_ticks_at_once_and_then_once_per_period`
  - in both: `time/interval.rs`, same file
- `TcpStream::poll_read_ready` wakes itself without end until data comes, which uses a full CPU
  - 712fd53; `sockets.rs`: `poll_read_ready_waits_without_spinning`
  - in both: `net/tcp/stream.rs`
- a name lookup in `connect` or `bind` blocks all tasks of the runtime
  - 712fd53; `sockets.rs`: `names_are_looked_up_off_the_runtime_thread`
  - in both: `net/addr.rs`, same file
- `connect` gives up if the first address refuses, though a name may have more
  - ce78712; `streams.rs`: `connect_and_bind_try_all_addresses`
  - in both: `TcpStream::connect` returns the first attempt's result
- dropping an `OwnedWriteHalf` does not tell the other side that the stream ends
  - ce78712; `streams.rs`: `halves_run_in_different_tasks`
  - in both: the half has no `drop`
- `notify_one` keeps a permit for each call; Tokio's keeps one
  - 440d907; `channels.rs`: `notify_keeps_one_permit` (fails before)
  - in both: `sync/notify.rs`, same file
- `watch` and `broadcast` accept a value when no receiver is left, and `broadcast` counts
  senders as receivers
  - 440d907; `channels.rs`: `watch_tells_that_nobody_listens` (fails before),
    `broadcast_knows_its_receivers`
  - in both: `sync/watch.rs` and `sync/broadcast.rs`, same files
- `#[lion::main]` and `#[lion::test]` read `flavor` and `worker_threads` and ignore them
  - ba3862e; `lion/tests/facade.rs`: `a_test_runs_on_many_threads`
  - in both: `lion-macro/src/lib.rs`, same file
