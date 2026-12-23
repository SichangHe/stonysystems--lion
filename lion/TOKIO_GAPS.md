# Gaps between Lion and Tokio
(authored by agents)

Compared by reading: Lion at cc33534, Tokio 1.55.0.
Real bugs that were fixed are listed in `FIXED_BUGS.md`.
Groups are in the order of work. In a group, the most needed comes first.

- need: high = most servers use it; mid = many programs do; low = few do
- size of the change, with tests: S < 100 lines, M < 400, L more
- core: whether lion-executor's scheduler or lion-reactor must change

## 1. How a task ends (done)

- `JoinHandle` waits forever if the task panicked or its runtime was dropped
  - need high, size M, core: no
    - a wrapper around the future does it, as upstream a2c8fc8
- a panic in a task leaves `block_on`; Tokio catches it and gives it to the `JoinHandle`
  - need high, same change
- `abort` is empty; `is_finished`, `abort_handle`, `AbortHandle`, `task::Id` are missing
  - need high, same change
- a panic in `spawn_blocking` ends a pool thread; what is queued there never runs
  - need high, same change
- `JoinSet` is missing
  - need high, size M, core: no

## 2. Which runtime is meant (done)

Before, `spawn`, timers and sockets used the runtime made last on this thread, and
`runtime::Handle` was a stub.

This can break existing Lion programs: outside `block_on` and `enter`, `spawn`, timers and
sockets now panic, as in Tokio. Before, making a runtime was enough.

What still differs from Tokio:

- `Handle::block_on` on a thread that is not the runtime's gives timers and sockets a reactor of their
  own, gone when it returns
  - a socket made there works afterwards only in tasks on the runtime's workers; elsewhere a wait for it
    gives an error
- `Handle::enter` on another thread than the runtime's lets only `spawn` work
  - this counts for `Runtime::handle().enter()` in a task on a worker too; `Handle::block_on` after it has a
    new reactor, so sockets that the worker has get no events during that call
- `block_in_place` does not move the thread's other tasks away, except with `Builder::work_stealing`
  - so `block_in_place(|| Handle::current().block_on(..))` waits for ever for a task of the same thread, e.g.
    one of `lion::spawn`; Tokio's goes on
  - with work stealing the other workers take them, but nobody does while all workers block at once, e.g. the only
    one; Tokio starts another thread
- a thread that blocks polls no reactor. So if `block_on` or a task joins a thread that waits in
  `Handle::block_on` for a socket made by that `block_on` or task, both wait for ever; Tokio's goes on
  - `lion/tests/known_hangs.rs` has this and other programs that hang, as ignored tests
- shutting down never waits for blocking closures, also not `shutdown_timeout`

## 3. Wrong behaviour under an existing name (done)

- a read waits forever if data and the end of the stream come in one event
  - need high, size S, core: no
- `interval` ticks first after one period; Tokio's first tick is at once
  - need high, size S, core: no
- a sleep ends up to 1 ms early
  - need high, size S, core: reactor's `Instant` and `Duration`, trusted code
- `notify_waiters` does not reach a `Notified` made before it but not polled yet; Tokio's does
  - need high: check a flag between `notified()` and `.await`, size S, core: no
- `#[lion::main]` and `#[lion::test]` ignore `flavor` and `worker_threads`
  - need mid, size S, core: no
- of two tasks waiting for the same direction of a socket, the first never wakes
  - need mid, size M, core: no
    - the utility layer can keep a list and give the reactor one waker
- `TcpStream::poll_read_ready` wakes itself in a loop until data comes
  - need mid, size S, core: no
- `to_socket_addrs` looks up names on the runtime's thread and blocks it
  - need mid, size S, core: no

What still differs from Tokio:

- a socket made in the `block_on` of a runtime with several threads gets its events only during a `block_on`,
  until a task on a worker waits for it; then that worker's thread takes it over for good
  - so one that is used only by `Handle::block_on` on another thread, or by another executor under
    `enter`, waits for ever once the main `block_on` is over, where Tokio's goes on
  - need low
- a socket whose runtime is gone gives an error only where it would wait; Tokio's gives one for each read
  and write
  - so data that came before can be read, but not what comes after a read that found nothing
  - in the case above too, once the reactor that it belongs to is gone
- a socket that a worker made or took over gets no events while a task there blocks the worker in other
  code than `Handle::block_on`, also in `block_in_place`, where Tokio's goes on
  - so `block_on`, or a task on another worker, that waits for the socket waits until that task is done:
    for ever if that one waits for the reader
- without arguments `#[lion::main]` runs all on one thread; Tokio's has one per CPU
- `spawn` on a runtime of many threads stays on its thread; only `Handle`s of `MultiRuntime` spread

## 4. Futures that are not `Send`, and macros

- `spawn_local` and `LocalSet` ask for `Send` (done)
  - need mid, size M, core: no, as upstream c91784a
- `select!`, `join!`, `try_join!`, `pin!`, `task_local!` are missing (done)
  - need high, size S, core: no
    - re-exported from Tokio, not written for Lion
- sockets and `yield_now` hang inside `FuturesUnordered` and the like: they wake the task, not
  the waker that polled them (done)
  - need high, size S, core: a waker function
- nothing makes a task that is always ready give way, as Tokio's budget (`task::coop`) does (done)
  - need mid, size M, core: no

What still differs from Tokio:

- the tasks of a `LocalSet` run as tasks of the runtime, also while nobody polls the set
  - they stay with the first runtime that drives the set
  - a dropped set aborts them; their futures go when their turn comes, not at once
- `spawn_local` works without a `LocalSet`
- the budget lets a task do 1024 cheap operations in a turn, where Tokio stops after 128; reads and
  writes on sockets are limited to 128 as there
- the budget does not count `JoinHandle` and files
- `spawn_local` panics in `Handle::block_on` on another thread than the runtime's

## 5. Sockets (done)

- `TcpStream`: no `split`, `readable`, `writable`, `ready`, `try_read`, `try_write`, `peek`,
  `into_std`, `reunite`, and few options
  - need high, size M, core: no
- `UdpSocket`: no `connect`, `send`, `recv`, `try_*`, `poll_*`, `peek_from`, and few options
  - need high, size M, core: no
- `UnixStream`, `UnixListener`, `UnixDatagram` are missing
  - need mid, size M, core: `OsSource` for more mio types
- `AsyncFd` is missing
  - need mid, size M, core: `OsSource`; upstream 3496113 has one for the old reactor
- `TcpSocket` has few options
  - need mid, size S, core: no
- `connect` gives up after the first address that fails; Tokio's tries the others
  - need high: `localhost` often has two addresses, size S, core: no
- dropping an `OwnedWriteHalf` does not end the stream for the other side; Tokio's does
  - need high, size S, core: no

What still differs from Tokio:

- `Interest::PRIORITY` and `ERROR`, alone or with others, give an error of kind `Unsupported`: the
  reactor waits only for reading and writing
  - an error of a socket counts as ready for reading, so that the next read gives it
- `net::unix::SocketAddr` is std's
- `is_write_vectored` says `false` for streams, though vectored writes work: `false` alone made
  axum on 4 cores send 13% more files of 4 KiB, and 3% fewer of 64 KiB

## 6. Files, signals, processes (done)

- `signal::ctrl_c`, `signal::unix` are missing
  - need high, size M, core: no
- `fs::File`, `OpenOptions` are missing; `read_dir` gives the blocking `std` iterator
  - need high, size L, core: no
- `process` is missing
  - need mid, size L, core: no; needs signals and pipes
- `io::stdin`, `stdout`, `stderr` are missing
  - need mid, size M, core: no
- the blocking pool has a fixed number of threads, each with its own queue
  - need mid: a closure that waits for a later one can hang, size S, core: no
    - now up to 512 threads, as Tokio's, which end after 10 s without work
    - at first a thread started whenever none was idle, as in Tokio; axum sent up to 18% fewer files

What still differs from Tokio:

- `fs::read_dir` was `std`'s blocking iterator; programs that looped over it must now `.await`
- the blocking pool starts one thread per core at once, and more only when none became free for
  0.2 ms, as a spare thread sees; Tokio starts one whenever none is idle
  - 50 tasks that read a file on 4 cores: about 15% more reads, with 7 threads instead of 77 to 472
  - axum on 4 cores sends as many files as at cc33534, with 5 threads
  - on one core it still starts 51 threads for 50 connections, and sends 16% fewer files of 4 KiB and
    10% fewer of 64 KiB than at cc33534; still not behind Tokio
    - a guess, not tested: the queue may stand still for 0.2 ms because nobody got the CPU, and the
      pool takes that for blocked closures
  - 100 closures that block 10 ms at once take 14 to 16 ms instead of 13 to 14
- `Command::spawn` listens to `SIGCHLD`; Tokio uses a pidfd where Linux has one
- one thread, `lion-signal`, passes on the signals of all runtimes; Tokio's runtime does it

## 7. More of `sync` and `time`

- wrong behaviour under an existing name, found while adding methods (done)
  - need high, size M, core: no
    - a closed `mpsc` channel ended only when all senders were gone
    - what was queued when an `mpsc` receiver was dropped lived as long as the senders
      - who waited for the answer to a queued request hung
    - `watch` and `broadcast` did not tell a sender that nobody listens
    - two `borrow`s of a `watch` value on one thread hung
    - `Notify` kept more than one permit
- `RwLock`, `OnceCell`, `SetOnce`, `Barrier` are missing (done)
  - need high for `RwLock`, size S, core: no
    - re-exported from Tokio, not written for Lion, not verified
- channels, `Semaphore`, `Notify` and `Mutex` have only the most used methods (done)
  - need high, size L, core: no
- `time::Duration` and `Instant` are Lion's own types with few methods; Tokio's `Duration` is
  `std`'s (done, in group 3)
- `timeout_at`, `Interval::reset`, `MissedTickBehavior` are missing (done, in group 3)
- `time::pause`, `advance` are missing (done)
  - need mid, only in tests, size M, core: reactor's clock
    - each runtime has a clock; `lion-reactor/src/clock.rs`

What still differs from Tokio:

- a sleep costs about 8% more CPU than at cc33534, before no sleep could end early (2c7f787)
  - making one costs the same again, about 30 ns; a poll that registers it about 3 ns more
  - the likely rest: it has the exact deadline too, 56 bytes instead of 40, so 10000 tasks with
    two sleeps each miss the cache more; not checked, as a smaller one is no small change
- waiting for many permits takes none until all are there; Tokio's collects them one by one
  - seen only in `available_permits`
- the futures of `Semaphore` and guards of `Mutex` are aliases of generic types
- `broadcast` keeps exactly the asked capacity; Tokio's rounds up to a power of two
- paused time jumps to the next timer also if that is one of a task outside, while `Handle::block_on` in a task
  waits for another thread; Tokio does not allow that call
- paused time jumps to the next timer only if no socket is ready either; Tokio does not look
- `time::pause` moves the time up to 1 ms on, to a whole tick, so that timers end exactly on time

## 8. Runtime options and counters (done)

- `Builder` ignores `thread_name`; no `on_thread_start`, `max_blocking_threads`, `start_paused`
  (done)
  - need mid, size S, core: no
    - also done: `thread_name_fn`, `thread_stack_size`, `thread_keep_alive`, `on_thread_stop`,
      `event_interval`, and `start_paused` for `lion::test` and `lion::main`
- `RuntimeMetrics` is missing (done)
  - need low, size S for the number of workers and live tasks, core: a counter
- `MultiRuntime` never moves a task to another thread
  - need high for uneven load, size L, core: yes
  - done with `Builder::work_stealing(true)`, a `StealingRuntime`; not verified

What still differs from Tokio:

- work stealing is off unless asked for. With it:
  - `LocalSet::block_on` on the runtime panics, and so does `spawn_local` outside a `block_on` of another
    runtime
  - after `enter`, outside `block_on`, only `spawn` works: timers and sockets panic
  - a socket made in `Runtime::handle().block_on(..)` gives an error if the next such call waits for it, also on
    the thread that made the runtime; one made in `Runtime::block_on` goes on working
  - `Handle::block_on` in a task panics as Tokio's, unless in `block_in_place`; the other runtimes allow it
- with several threads and no work stealing, only `Runtime::spawn` spreads tasks over the workers
  - `Runtime::handle().spawn` gives all to one worker
  - `lion::spawn` and `Handle::current().spawn` keep them on the current thread; inside `block_on`,
    or after `enter`, that is the thread of `block_on`, and they run only while someone calls that
- many tasks spawned at once from outside onto 4 idle workers cost about 1950 ns each, Tokio's 470; with
  busy workers 313 against 809
- runtimes share one pool for blocking closures, unless an option about threads is set
- a blocking closure that waits when its runtime goes, or comes later, still runs; Tokio cancels it
- `RuntimeMetrics` has only `num_workers` and `num_alive_tasks`; Tokio's stable ones also have
  `global_queue_depth`, `worker_park_count`, `worker_park_unpark_count` and `worker_total_busy_duration`
- missing: `global_queue_interval`, `max_io_events_per_tick`, `on_thread_park`, `on_thread_unpark`, and all
  that Tokio calls unstable, but for `Command::spawn_with`
- `time::error::Error` is missing: nothing in Lion or in Tokio's stable functions gives one
  - they and the missing counts belong to how a thread parks and takes tasks, which is changing now

## What popular crates use

Counted on 2026-12-23 in the sources of the 400 most downloaded crates on crates.io that depend on Tokio:

- they import 216 names that Tokio has; Lion had 203 of them, and now has all but one that only
  Tokio's macros should use
- added since then, with the number of crates: `time::error::Elapsed` 4, `RuntimeFlavor` 4,
  `coop::poll_proceed` 4, `runtime::Id` 2, `fs::DirBuilder` 2, `AsyncFd::poll_read_ready` and
  `poll_write_ready` 4, `try_read_buf` 2, `set_zero_linger` 2, `File::set_times` 2, `net::unix::pipe` 1,
  `peer_cred` 1, `LocalRuntime` 1, `LocalOptions` 1, `Handle::metrics` 1, `bind_device` 1,
  `poll_read_ready_mut` or `poll_write_ready_mut` 1, `Command::spawn_with` 1
- also added, though none uses them: `quickack`, `tos`, `peek_sender`, `set_max_buf_size`, `AsyncFd`'s other
  `*_mut` methods; `UnixSocket` and `Builder::name` were not counted
- a search in the text, not a build: macros and re-exports can hide uses
- with Tokio replaced by Lion, the tests of `inotify` and `netlink-sys` pass, and `futures-buffered` and
  `tokio-vsock` compile

## Benchmark programs

Checked at 241aa3c: `micro`, `correctness-stress`, axum, `rumqttd` and the pingora `server` example
build and run. The three unit tests of `pingora-runtime` fail. At cc33534 they did not compile.
None of the three shows a gap in Lion:

- `test_no_steal_runtime`, `test_no_steal_shutdown`: `current_handle` asks for Tokio's runtime
  - the adapter notes its own handle only on the threads of its pool, not in its `block_on`
- `test_steal_runtime`: uses a Lion timer in a Tokio runtime
  - so does a Tokio timer panic without a Tokio runtime

## Not planned

- `io_uring`, task dumps, tracing, Windows: few programs need them, or not on Lion's platforms
- `Runtime` is not `Send`: its proofs rest on staying on one thread
