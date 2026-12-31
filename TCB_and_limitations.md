# Lion — Trusted Computing Base (TCB) & Known Limitations

Every verification claim in this repository is machine-checked **modulo** the trusted
base inventoried here. This file lists, per item, exactly what is trusted and not
verified. Regenerate the raw list with:

```
grep -rn "external_body" lion-reactor/src lion-executor/src lion-timer-wheel/src lion-slab/src lion-utility/src
```

**Only tested: that a task in the list of a socket is woken.** For each direction of a socket, the reactor's log shows the own
waker of one task on the socket's worker: of the first that waits there or, among those that wait with `poll_*` methods
(all of `AsyncRead` and `AsyncWrite`), of the last, which replaces the others. All other tasks that wait for that direction are in a
list (`Waiters` in `lion-utility/src/net/waiters.rs`, plain Rust), which the log does not show. So the theorem says nothing of them;
only tests show that they are woken after an event. In the list are:
- further tasks that wait for the same direction of the socket
- the second wait of a task that waits twice for one direction, as with two reads in one `join!`
- each task that waits for a socket of another worker or of another runtime, or while the socket's reactor is in use
- each task that waits with another waker than its own, as inside `FuturesUnordered`: the reactor clones what is in its
  place under a lock, where a user's waker could wait for itself
- a task that waits with another method, such as `readable`, after a `poll_*` method waited for the same direction and its task
  ended or did not come back. Nothing tells that this wait is over, so its place stays taken until another task has to wait
  there with a `poll_*` method, takes the place over and is done

**Not covered: a task that waits for a socket of another worker.** A socket stays with one reactor: that of the
runtime of one thread in which it was made, or of the worker that got it (§2). A task elsewhere may use it and wait for it. But the reactor's log shows neither
that task's waker nor that it was called, so the theorem says nothing of such a task. Only tests check that it is woken
(`lion-utility/tests/{socket_threads,socket_threads_in_order,other_thread}.rs`, `lion/tests/first_wait.rs`). The same holds for
who waits until a worker has registered the socket. More in §2.

**Count**: 120 trusted `external_body` items: lion-reactor 52, lion-executor 44,
lion-timer-wheel 6, lion-slab 4, lion-utility 14. By trust kind: 42 `semantic`,
17 `ghost-log`, 36 `raw`, 25 `view` (definitions in §3). The ghost-log family of
lion-reactor is macro-generated, so a raw grep undercounts (109 attribute lines for 120
items); the §3 tables plus the macro-invocation list are the authoritative
inventory. lion-executor writes its log in verified code. Beyond these: the plain-Rust glue of
the task allocation (listed under lion-executor in §3), the `#[verifier::external]` item (`lion-slab
Slab::get_mut` — safe bounds-checked code, external only because Verus cannot
express `&mut` returns),
three short functions of safe Rust that Verus skips (`PanicPayload::resume` in `lion-executor/src/types/task_raw.rs`, which goes on
with a panic, and `Data::into_inner` and `Data::get_mut` in `lion-utility/src/sync/guarded.rs`), and the pinned Verus toolchain (`setup.sh`,
`verus.config`) with its Z3 solver.

**Model↔implementation correspondence.** Event vocabulary and invariant
definitions live in shared spec crates (`lion-framework-spec`,
`lion-executor-spec`, `lion-reactor-spec`, `lion-utility-spec`) consumed by
both the liveness proof and the impl-verified crates, so the two sides cannot
drift silently. The one intentional divergence — io registration anchored on
API success by lion-reactor but on syscall success by lion-liveness — is
closed by a proven bridge (`lion-reactor-spec::bridge::io_anchor_bridge`).
The informal residue: the ghost-log call protocol (each action invoked exactly
once, in order, around its real effect — the verifier enforces this only on
the caller side) and the utilities layer's crate-local invariants. There is no
mechanized refinement proof from the compiled runtime to the model.

---

## 1. Riskiest trust points (read these first)

Ranked by how much a buggy trusted body could silently break the verified
theorems:

1. **The ghost-log action family** — every theorem quantifies over the ghost
   log, so the log faithfully reflecting real execution is the foundational
   guarantee everything above rests on. The trusted surface for log updates is
   kept minimal: lion-executor writes both its logs, the worker's and the queue's, in verified
   code. In lion-reactor each action is an empty body appending exactly one fixed-shape
   event and touching nothing else, and the family expands from one macro
   (`reactor_log_action!`), so auditing it reduces to the macro body. What
   remains trusted in both is the call protocol (each action invoked once, in order,
   around its real effect); mechanized refinement is out of scope.
2. **mio / OS boundary** — `poll_events_action` (poll effects; tokens returned
   faithfully, and none of a resource that was deregistered before the poll; flags reflect
   real readiness), the memory of a registered socket (`SocketPoller`),
   `register/deregister_io_source_action`,
   `Instant::now`, `SocketPoller::new` (creates the handles of the OS, and says that nothing is registered yet).
3. **The task allocation and the waker vtable** — `poll_future` runs user code. It gets no
   access to the executor; wakes and yields come back through the task's own waker and
   thread-local storage. The memory of a task is trusted at its leaves only (allocate, poll,
   drop, free); that they are called on live memory, by one owner, and free it once is
   proven. A waker's data pointer is trusted to stand for one counted reference, as the
   `RawWaker` contract demands.
4. **The mutex of the queue** — `std::sync::Mutex` (`src/collections/mutex.rs`). Trusted: one thread at a
   time holds it, and it gives back what was put in. All else about the queue is verified, also
   that it is first in, first out, and that its log is right. Not claimed: that a thread that waits
   for the lock gets it (see §2). The flags of a task and the live task list, which the same lock guards, are verified.
5. **Trusted data-structure models** — what vstd, the library of Verus, says of `std::collections::VecDeque`
   (the order of the queue rides on it),
   the slot-mutation leaves of the timer wheel (including their exact
   `level_counts` deltas), and the four lion-slab leaves.

---

## 2. Known modeling limitations

- **Resource ids are a monotone counter** (internal data management): they are never
  reused. They name resources in the ghost log only; no table is indexed by them. The
  no-reuse liveness theorem is faithful to exactly this
  implementation. Planned: generational ids `(index, gen)` to support id reuse
  and reclamation. In lion-reactor the disabled reuse branches (`free_rids.push`/
  `pop`) are commented out behind `[RID-REUSE DISABLED]` markers while the
  `free_rids_wf` invariant plumbing is retained live (it appears in
  `alloc_resource_id`'s contract and its preservation lemmas are still called);
  the invariant is maintained over a provably-empty free list, so it constrains
  nothing today and is ready for the generational-id restoration.
- **What the proof about wakes covers**: the flags of a live task are plain memory under the lock of its worker's queue
  (`Listed`, `Guarded` in `src/types/queues.rs`). Whenever nobody has the lock, a task is in the queue exactly if its flags
  say so, and it is there once. Whoever wakes a task must end with a proof (`WakeNoted`): that the task was woken already or had
  finished before this wake, that this thread put it into the queue of the task's own worker and told that worker, or that the
  executor is gone. Trusted: the plain Rust of the waker makes one `OneWake` per call. A task woken during its poll cannot go
  idle. This holds for wakes from any thread. In the hold in which a task that was woken gets its place, the log of the queue
  gets the entry `Joined`. A turn that ends takes a proof (`Polled`) that `poll_future` ran in this very turn. A
  task leaves the live task list only after its future returned `Ready` or panicked, or as the executor goes. Not covered:
  - A wake that nobody sends.
  - The delay when a thread is paused while it tells the worker: `InterruptHandle::wake` lowers a flag and then makes
    a system call. If it stops between the two, other threads see that the flag is down and skip their call, so
    the worker may sleep on for up to 100 ms. Their tasks are in the queue, and the worker finds them after its sleep.
  - What follows a panic. `Joined` (`types/join_handle.rs`) catches that of a task. That of a foreign waker
    inside the reactor's park leaves the ghost sleep token as if the worker slept. `block_on`, which is not
    verified, calls `tick` again after it, though what `tick` requires is not shown then. The code uses neither
    the log nor the token.
  - That a thread which wakes a task ever gets the lock. Proven is that its wake cannot return before the task has
    joined, if it was idle. How long it may take is not proven. The
    theorem assumes that the task is in the queue in time (`called_wakers_wake` and `somebody_wakes_in_time` in
    lion-liveness), counted in ticks of the worker that owns the task.
  - That the worker writes the end of a poll to its log during the hold that ends it. `Executor::next_task` does. Proven is that
    the poll comes first in that log, before a `Joined` of the same task that follows from it.
  - That shutdown and the last reference free everything. Tests under Miri check that.
- **Memory ordering is only tested.** vstd's atomics, which hold a task's count and the word that says whether it is live, are
  sequentially consistent, but its contracts say nothing about what else one thread sees of another's writes.
  A poll must see what was written before each wake, also before one that changed nothing because the
  task was woken already. The code gets this from the lock: every wake of a live task takes it, and so does the
  worker before each poll. Verus demands both, as the flags are plain memory that only the lock gives access to. That the lock
  orders all other writes too is the contract of `std::sync::Mutex`. `lion-utility/tests/writes_before_wakes.rs` tests it under Miri. A wake
  that finds the word `DONE` takes no lock and orders nothing: no poll follows.
  A wake that finds the mark `MOVING` changes no flag, as the new owner will queue the task anyway. It must still take the
  new owner's lock before it returns, or that poll may miss what was written before the wake. The code does so. *Not proven*: a return before
  the lock would verify, too. `a_wake_between_the_holds_comes_before_the_poll` in `lion-executor/src/executor/steal_tests.rs` tests it under Miri.
- **What the proof about steals covers.** A worker steals in two holds, first of the victim's lock and then of its own, and never has
  both. Proven: thief and victim are two different workers of one runtime; the thief found its own queue empty since its last steal, and
  in the same tick; it takes half of the victim's queue, rounded up, or less, and always the first tasks; it can neither poll, look into
  its queue nor steal again before it has put all of them down, so none is lost; the first goes to its poll, the others to the front; the log of
  each queue gets its entry in the hold in which the tasks go or come, and the thief's entry names the worker that was robbed.
  The logs of both queues agree at any time: each `StolenFrom` belongs to one `StolenBy` in the log of the worker that it names, with the
  same tasks in the same order and the right thief, and no two share one (`each_theft_is_logged_twice` in `src/types/receipts.rs`). Not covered:
  - That a steal takes as many as it could, nor that it takes any task. It stops at the limit (`steal_limit`, 128 unless the builder says
    otherwise).
  - That a worker without tasks tries to steal, and whom it asks. `Executor::steal` asks all others once, from a random one on, each under
    its lock. It does so only right after `Executor::park` asked all before a sleep, and saw a task. Then it does not sleep. Tested in
    `steal_tests.rs` and `lion/tests/stealing.rs`.
  - **That a sleeping worker learns of a task that comes to a busy one.** `src/crew.rs` wakes it: plain Rust, called by `WakeCtx::tell`,
    `block_on_woken_before_sleep`, `awake` and the poll. **Nothing of it is proven.** A mistake there loses no task, but costs time: such a task
    may wait up to 100 ms for a thief, or until its own worker is free. It can also cost a whole CPU for ever, if workers without tasks wake each other
    in a ring. Such a mistake was there, and `lion/tests/idle.rs` now looks for it. The wake of a task's own worker comes first and does not depend on it.
    It remembers only which workers sleep. Its four rules stand at its top. All orders of their steps were tried with a program, for 2 and 3 workers, but not
    those that only a weak memory allows. That `Executor::park` looks at all queues after the worker entered the list, and that a worker steals only once
    after a look that saw a task (`Executor::may_steal`), is so by reading. Miri tests a copy of these steps (`crew.rs`, 32 seeds), and finds each of
    them turned round. `lion/tests/wakes_end_sleeps.rs` tests the real ones, and `steal_tests.rs` that nobody overlooks what a thief brought.
    With one worker or `never_steal` there is no crew.
  - **A worker whose `block_on` future is woken again before each sleep never steals**, as it never looks at the others. The workers of `MultiRuntime` wait there
    only for the end of the runtime, and `MultiRuntime::block_on` runs on a thread that is no worker. So this concerns only who calls `RuntimeBuilder::start_worker`
    in `lion-executor`. Its own tasks and `block_on` run as always, and other workers may steal from it.
  - **Known cost:** a worker that has polled its last task goes through `Executor::park` before it steals, without waiting there. That is one
    system call and a few locks more for each theft, together about 0.4 to 1.1 us.
  - **`poll_future` first looks into the queues, if `crew.rs` asks for it** (`Table::has_waiting`): only their lengths, one lock after the other. It promises
    nothing of this, and no proof uses it. No lock is held then, and no code of the user runs in the look: by reading.
  - A panic while a thread holds the lock of a queue would leave it locked for ever, and whoever wants it then waits. Nothing in a hold is known to panic.
  - **With the wake limit, a task may wait beside a long poll while other workers sleep.** A task that comes to a busy worker wakes a sleeping one only if
    more than `wake_limit` tasks then wait there, itself included. So up to that many tasks per busy worker wait until its poll ends, or until a sleeper looks by
    itself, up to 100 ms. The default is `DEFAULT_WAKE_LIMIT` in `lion-executor/src/config.rs`; `RuntimeBuilder::wake_limit` sets another, and 0 means that each such
    task wakes one. The environment variable `LION_WAKE_LIMIT` changes only the default, for trials, and is read only if the program sets no limit. The limit concerns no task whose worker sleeps.
    `lion/tests/wakes_end_sleeps.rs` tests it. Proven is nothing of it, as of `crew.rs` in all.
  - **Known cost, not measured in detail:** before a sleep, an idle worker takes the lock of each other queue. With `wake_limit` 0, two tasks that wake each
    other in turn, beside idle workers, are stolen again and again, which makes them many times slower. That is why there is a limit.
  - That these pairs come in the same order in both logs, and that at most one `StolenBy` per thief, the last, has no `StolenFrom` yet. Both are
    true, as a thief carries one loot at a time. Proven is only that one worker cannot steal twice before it has put the first loot down.
  - **What the theorem about steals (`lion-liveness/src/stealing/spec/steps.rs`) says of the steps of the code, and is not proven of the code.**
    All else in that file is proven of it.
    - `PutsDown`: that the worker's own log gets its `StolenFrom` in the same hold as the log of its queue. By reading: `put_loot`.
      Proven is that it comes before all else that the worker logs.
    - `may_log`: that a poll or `FoundEmpty` gets into the worker's log in the hold that ends the poll or finds nothing. By reading: `next_task`.
    - `Steals`, `PutsDown`: the order of the pairs, as said above.
    - `Other`: that the steps of all workers form one sequence. Each queue and its log change together under its lock, but nothing has all logs.
    - `may_log`: that a tick begins only after the last one has ended. True of `Executor::tick` unless a panic ends it.
    - `only_grows`: that the logs of reactor and tasks only grow rests on trusted functions, and that `events` ties a task's log to
      the reactor's is assumed. These logs are in three crates.
    - `worker_ok`: that the rules about whole ticks hold in the middle of a tick, too, and that one tick is one park in the reactor's log.
    - `keeps_the_rules`: that `tick` is called with what it requires. The loop in `block_on` is plain Rust.
- **A task that blocks its thread holds up timers and sockets of tasks that have left.** A timer or socket stays with the reactor of
  its worker. The other tasks of a blocked worker can be stolen. But one that waits for a timer or socket of that worker, wherever it is now, is not
  woken before the worker goes on. Without steals this happens only to tasks of the blocked worker.
- **Tasks of `spawn_local` and of a `LocalSet` never move.** A steal is proven to be between two workers of one table. Such tasks are only
  spawned in runtimes whose table has one worker: that of one thread, and the one that each `block_on` of a runtime of several
  threads has for its own thread. On a worker of several, both panic (`NO_LOCAL_TASK`). That they do is plain Rust, tested in
  `lion/tests/spawn_local.rs` and `lion/tests/stealing.rs`.
- **Wakes of `block_on`'s own future** go through a flag (`WakeCtx::wake_block_on`), as that future is no
  task. Proven is only that the worker does not wait in a park in which it found that flag set. Verus accepts code that
  never sets it; `lion-utility/tests/block_on_wake.rs` catches that. A wake that is missed costs a sleep of up to
  100 ms, as `block_on` polls its future after every tick.
- **That work ends the sleep.** Other threads make the system call only while the worker sleeps or is about to:
  `WakeCtx::will_sleep` raises a flag in `InterruptHandle`, and whoever brings work reads it. Proven,
  with `SleepToken`: before each wait the worker raises the flag, then looks at the queue under the lock and at the
  flag of `block_on`, and finds both empty; it lowers its flag only when it will not wait. So a look before the
  flag is raised does not verify. Trusted: `will_sleep` raises the flag, `tell` and `wake_block_on` read it after the
  task joined or the other flag was set, and the system call ends the wait. Nothing
  forbids verified code to add work on the worker's own thread after the look; `Executor::park` does not. That whoever comes after the look sees the flag
  raised follows from the lock, or from the swaps of `block_on`'s flag, which both sides use.
  `lion-reactor/tests/interrupt.rs` tests this rule under Miri, which finds a look that comes too early and an ordering
  that is too weak. That test has its own copy of the worker's steps. `lion-utility/tests/sleep_and_wake.rs` runs the
  executor's, but rarely hits the few nanoseconds that matter.
- **Several runtimes on one thread**: inside `block_on`, `lion::spawn`, timers and sockets use the runtime
  that runs. In a closure of `spawn_blocking` or `block_in_place`, `lion::spawn` uses the runtime that called it, also if the closure has
  built another one. Sockets, timers and `spawn_local` there, outside of any `block_on`, still use the one that was built last on
  the thread, where Tokio's all use the runtime that called the closure. Else, outside of any `block_on`, all use the latest one that was built on the thread and still
  lives. If nobody drives that one, what is spawned there does not run. `src/current.rs` does this in plain
  Rust. `lion-utility/tests/runtime_context.rs` tests it.
- **In a runtime of several threads, a socket gets its worker when somebody first waits for it**, not when it is made:
  the one whose task waits. If that is no task on a worker of its runtime, as in `block_on`, a worker in turn is asked to
  register it, as only the thread of a reactor can do that. The socket stays there. `Io::poll_registered` and
  `lion-utility/src/net/hand_over.rs` do this in plain Rust; `lion/tests/first_wait.rs` tests it. What follows:
  - An error of the OS that it cannot watch the socket comes from that wait, not when the socket is made.
  - Data, a close or an error from before is not lost: the OS reports it when the socket is registered.
  - A read or write that need not wait works without a worker. The first one that has to wait asks the OS once more.
  - While the worker that was asked runs a long task, the socket waits for it.
  - A listener that `block_on` waits for, and a connection that is first waited for there, belong to a worker, so each of
    their events costs a wake between threads. The same holds for the half of a split stream that waits on another worker.
    Sockets do not move to the worker that uses them.
- **A socket gets events only while its own runtime runs.** In a runtime of one thread, a socket is registered when it is made. A task
  elsewhere may wait for it, but is woken only when that runtime parks. If nobody calls `block_on` of that runtime, it waits forever.
  Once the runtime of a socket is gone, a wait for it gives an error. Two more limits:
  - A socket made in `Handle::block_on` of a runtime of one thread, as in `spawn_blocking`, belongs to the thread that calls it. It gets events only
    while that is in `block_on`, and gives an error once that thread has ended.
  - In `block_in_place`, an inner `block_on` cannot wait for a socket of the worker that called it, as that worker waits
    for the closure. It gets an error of the kind `Unsupported` (`lion/tests/block_in_place.rs`). A socket without a worker goes to
    another one; if there is none, the error is the same. Sockets made in `Handle::block_on` there work.
- **What the reactor proves about its storage**, function by function. Treat all else as at most tested.
  - `Reactor::park`: of the timers that were registered before it, exactly those are gone after it that were due at the time
    that it logged when it looked at the clock (`due_are_gone`). None is gone without a logged wake
    (`active_timers_in_heap`, and `is_one_park` says that it logs no deregistration), which has the waker that the timer was registered with
    (`timer_waker_validity`).
    *Not proven*: that the logged time is the time. `get_current_time_action` could log a later one, and all timers would fire
    early. Tests catch that.
  - `Reactor::set_waker`: the log got the call and its return, with this socket, interest and waker, and nothing else.
    The socket's place for the reactor's waker then holds this waker (`io_wakers_held`, `data_inv`).
    *Not proven*: that it returns the wakers that this one replaces. It may drop them itself, which can run any code while the reactor is borrowed.
  - `Reactor::park`: for an event, it logs a wake of the waker that `Reactor::set_waker` set last for the event's socket and direction,
    if there is one. `SocketRecord::set_waker_elsewhere` has no contract: one that does nothing verifies.
  - Its trusted calls take a socket only while it is registered, so its memory is not used after the reactor may have freed it.

  Not covered: a socket used or dropped outside its own
  runtime. One that is dropped there is deregistered from the OS, but its reactor's proofs do
  not hear of it, and its wakers live until that reactor polls again. One that is polled there stores its
  waker in a place of its own, without a log entry (see "What is proven about a `park`").
  A sleep that is polled in another runtime moves there; the old timer stays in the
  first until its time. **If another thread of the same runtime polls or drops it, a worker or one in `block_on` but not a stand-in, the old timer goes back to its reactor**, by a
  locked list beside it (`IoDriver::give_back`, plain Rust). That deregisters it before its next sleep: after up to 100 ms if its
  worker sleeps, and later if that is in a long poll or in `block_in_place`. So the log has this later than the task dropped the sleep, or with `result: false` if it had fired. No proof covers that the timer in the list is the
  reactor's own: `ReactorId::has_made` compares the numbers of their wheels. `lion/tests/timers.rs` tests it.
  Each park takes one more lock for this list, also if it is empty. On an earlier form of this change, no slowdown showed in servers (0.99 to 1.06 of the
  throughput before, with 1 and 4 workers) or in timers (0.98 to 1.00 of the time before). The case closest to this lock, a server with one connection, says
  little, as it varied by up to 40% from run to run. What it costs that a timer goes back was not measured. **Known limit**: a timer that
  is dropped outside of the runtime, as in `spawn_blocking`, or in another one, still stays until its time, with its waker. One that a thread in
  `block_on` made, and that is dropped elsewhere, stays until its time has come and that thread is in `block_on` again, or until the thread ends.
  A sleep that is reset or dropped in its own runtime is deregistered in the
  log at that point, with `result: true`, or `false` if its timer had fired. In the wheel it may
  stay until just before the next `park` (`pending_deregister`), and the proofs allow for that. The
  log has no deregistration if the sleep is dropped in another runtime or outside of all, or by a
  waker while `park` calls it, unless the timer goes back as above. Also not covered: `reactor/enter.rs`, which holds the current reactor.
  If the OS refuses to forget a socket, as when its descriptor was closed too early but a copy of it is open, its record stays until
  the reactor ends, also with wakers that are still in it. Events that still come for it reach only this record (plain Rust;
  `io_resource.rs` tests it). **Known limit**: the OS knows a socket by the number of its descriptor. If a program closes that too early, a copy
  is open, and another socket of the same reactor gets the number, then the first one's deregistration takes away the second one's
  instead, and succeeds. The next event of the first is then a use of freed memory. So Lion assumes that a descriptor stays open, and
  that nobody closes it, as long as a socket that is registered with it uses it. `OsSource` is an `unsafe` trait, whose safety comment says so. The
  sockets of Lion do it, unless a program closes a descriptor that it does not own, which takes `unsafe`. A program that uses lion-reactor
  itself must deregister a socket before it drops it; safe code can forget that. Nothing checks it, and nothing is proven of it.
- **Events are not lost by a look at the OS outside `park`, as far as today's functions go**: each function that `park` does not share says that
  it does not look (`polls_nothing`). Nothing forces a *new* function of the reactor to say so. `deregister_io_resource` ensures that the socket is
  gone from the reactor's list, and that this is logged.
- **No theorem on the log forbids waking a timer that was deregistered or has fired.**
  `timer_waker_validity` speaks only of wakes of timers that are still registered. The code does
  not do it: `park` runs only when nothing is in `pending_deregister`, and then the wheel holds
  just the registered timers (`timers_held`).
- **The waker of a dropped timer must go before the last look for work** (`flush_dropped_timers`). Its destructor
  may wake a task on the same thread, which ends no sleep. Verus accepts any order; `block_on_wake.rs` catches the
  wrong one. **Known limit**: a socket that was dropped outside its own runtime, as in another one on the thread, keeps its
  wakers until the next park of its own (`free_released`), which is after the look. If the destructor of such a waker wakes
  a task of that runtime, the task may wait up to 100 ms. Nothing is proven of this, and no test runs it.
- **What is proven about a `park`** (`is_one_park` in `lion-reactor/src/proof/park_events.rs`), and what is not:
  - It handles each event that its poll returned, once and in order: it sets the socket's
    readiness bits (`Marked` shows that they were set), logs the event, and wakes the waker that waits for it.
  - The time limit that it gives to its poll is no longer than asked, nor than until the first timer, counted
    from its look at the clock before.
  - It calls `free_released` before each poll (`has_freed`), and keeps all sockets registered.
  - A panic of a waker goes on only after all of this (`resume_waker_panic` requires it).
  - A waker that was set elsewhere, as on another thread (`SocketRecord::set_waker_elsewhere`), has its own place beside the
    reactor's. For each event, `park` calls one that the place held at some time (`Marked`), or none if it was empty then. The code looks
    after it set the bits, but **that order is not proven**: a `park` that looks first verifies too, and may miss a waker that
    comes in between, so that its task sleeps for ever. No test looks for this. To prove it, the trusted lock would have to
    promise more: that what it hands out was read after the bits were set. *Trusted*:
    `call_waker_set_elsewhere` really calls it. **The log does not show these wakers, so the theorem says
    nothing of a task that waits for a socket of another thread's reactor.** A second log per reactor could change that.
    Also unproven: that `Seen::wake_if_event_since` finds an event that came before the waker was stored. Tests in
    `io_resource.rs` check it.
  - *Not covered*: that no thread takes the lock of a socket's wakers (`lock.rs`) twice, which would hang it. `Lock::lock` requires nothing. The code
    takes it for a few lines at a time and calls no other function that takes it. A key per thread, as the semaphore has, would
    prove it, but is a new trusted promise.
  - *Trusted*: the list of `poll_events_action` is all that the OS reported. `collect_io_events` makes it from
    mio's events, in plain Rust, and leaves out only the interrupt; if it lost an event,
    no proof would see it. **So `collect_io_events` is tested, not proven**: the tests in `io_driver.rs` compare what a poll gives with what the
    OS has to say of sockets and pipes that are ready, closed or have an error (a refused
    UDP datagram, a pipe that nobody reads, a reset TCP connection), and of 300 at once, three times as many as one look at the OS
    takes there. On Linux it also asks for *urgent data* of TCP: an event for it counts as readable, as mio cannot tell whether normal
    data came, too. So urgent data alone wakes the reader in vain, which then waits on (tested). *Trusted*, too: that the poll keeps to its limit, that a logged wake
    wakes, and that `free_released` frees all that was released before the call.
  - It cannot clear a readiness bit, of any direction: `Readiness::clear` (`readiness.rs`) requires `os_has_no_more`, an
    uninterpreted claim that no verified code can show. The sockets are plain Rust, where nothing checks it: they must clear a
    bit only if the OS had no more when it was asked after the look (`Seen`) that they clear with. After a read that gave less than asked they clear it at once, unless `Seen::may_stop_early`: Linux
    ends a read at urgent data, with more behind it. After a write that took less than it was given they clear it at once, too. **`SocketRecord::has_urgent`, which says whether the driver ever saw urgent data come, is
    plain Rust that decides whether a bit is cleared: tested (`lion-utility/tests/short_reads.rs`), not proven.** A read or write that ends at the
    OS's cap of one call, just below 2 GiB, clears nothing. That is tested only by
    its rule (`is_short` in `net/stream.rs`), not with a call of that size. But `try_io` and `async_io` believe the closure that says `WouldBlock`. **`clear` takes away only that one bit, and only while
    the word has the count of that look**, so not the bit of an event that was counted since. Each change of the word is one of the three steps in
    `readiness/word.rs`: an event is counted, bits are set, or a bit is cleared so. An event is whatever the code counts as one. The count begins again after 2^27 events: if exactly so many come in between, or a multiple,
    `clear` does not notice. *Not proven*: that `clear` clears anything; one that does nothing verifies, and costs a core. `Marked` shows that exactly the event's bits were set (`BitsSet`, which only `readiness/word.rs` makes),
    after a count that serves no other event. *Not proven*: that this count was made after the event came. With an older one, `clear` could take the event's bits away. `note_event` counts just before it sets them. Another thread may have cleared the bits since. A second call of `set` could set more bits. That loses no wake, but tasks may ask the OS in vain.
  - *Not covered*: that `park` reads the clock (the time in the log is only not before the last one), that a kept panic
    goes on at all, and that the poll waits as long as it may: a park that never waits verifies, and burns a core.
    Tests catch all three: those of lion-reactor hang without a clock; `lion-utility/tests/waker_panics.rs`, and
    `a_park_without_events_waits` in lion-reactor.
  - *Only a convention*: the log changes by the trusted `*_action` functions alone. `Reactor::log` is a public ghost
    field, so verified code of the reactor that writes an event into it by itself needs no `Marked`.
  - *Not covered*: a `park` that a waker's `clone` or destructor ends by a panic (next item). lion-executor's
    `park_raw` drops the result of `park`, and its proofs do not use what `park` ensures.
- **If a waker panics inside `park`**, the panic waits until all timers and events of that park are
  handled, as the OS does not send events twice. Of several panics, the first goes on and the
  others are leaked. Plain Rust (`types/waker.rs`); `lion-utility/tests/waker_panics.rs` checks it. **Known limits**, only with wakers
  that are not Lion's own; nothing is proven of them, and they are found by reading:
  - If the `clone` of a socket's waker panics there, the park ends at once. The waker of that event is not called, and the later events
    of that park are lost: their tasks may wait for ever.
  - If the destructor of a waker panics while `park` frees a socket that was dropped before (`free_released`), the park ends before it asks
    the OS. That loses no event: the next park gets them. A destructor that runs inside the waker's own call is caught with it.
  - On a worker of a runtime of several threads, that panic ends the worker. Nobody is told but by the panic's message: its tasks
    are cancelled, and so are all that it gets later.
- **If a waker panics in a channel or lock** (`lion-utility/src/sync`), the others are woken, and a value that is being received
  is not lost: tested, in `lion-utility/tests/waker_panics.rs`. **Known limits**, only with wakers that are not Lion's own. Nothing is
  proven of them, and no test here runs them:
  - If a task panics while it holds a guard or an end of a channel, and dropping that wakes a waker that panics too, the
    process aborts.
  - If the *destructor* of a waker panics as a wait ends, what the wait was about to give can be lost: a value of `mpsc` or `oneshot`, a place
    that `reserve` got, permits of a semaphore, the lock of a mutex, which then stays locked, a permit of `Notify`, and the result of a
    `JoinHandle`. This needs that it came between two looks of the same poll: the first found nothing, so the poll cloned its waker, and
    the second finds it and drops the clone.
  - `watch::Sender::send_replace` loses the old value if a receiver's waker panics.
- **Code that runs while the reactor is borrowed**: `park` wakes tasks, and frees released
  sockets with their wakers. The current reactor is a counted `RefCell`, so
  a waker that is not Lion's own cannot get a second `&mut Reactor` there. If it registers a
  timer or socket, it panics. If it waits for a socket, it goes into the socket's list. A timer that it drops stays until its time, but on a
  worker of a runtime of several threads only until the next park; and
  of a socket that it drops, the reactor's proofs do not hear.
- **The blocking pool** (`lion-executor/src/blocking.rs`, plain Rust): nothing of it is proven. On Linux, it
  measures how long some closures wait and compute, and how much CPU time the whole process gets, which tells
  whether other programs compete for the cores. For that it has two `unsafe` calls of `libc` (`clock_gettime`,
  `getrusage`), and it reads in `/proc` which threads sleep and how long they waited for a core. This only
  decides how many threads there are. If `/proc` cannot be read, they are more than useful, not too few.
- **Sockets** (`lion-utility/src/net`, plain Rust but for `IoKernel`). *Trusted*:
  - Any number of tasks may wait for one direction of a socket, and an event calls the wakers in two places. `Waiters` decides
    who gets the reactor's place, which the log shows, and puts everybody else into its list, whose waker is in the other place.
    That this loses no wake rests on four rules at the top of `waiters.rs`, and on the tests in `io.rs`.
  - `Io::poll` gives the reactor the waker of the task that polls, if that gets the place. No proof connects the two. That it is the task's own is
    seen by its data, the address of the task (`is_own_waker` in lion-executor's `tls.rs`).
  - The `poll_*` methods share one key per direction, so only the last task that waits with them is woken.
  - `ReactorHandle::set_waker` and `SocketRecordRef::deregister` compare the socket's reactor with the current one, and leave the log
    alone if they differ. `Reactor::set_waker` is public, so a program that uses lion-reactor alone can break its requirement.
  - The place for wakers from elsewhere is also used on the socket's own thread: for all in the list, and while its reactor
    is in use, as when a waker polls the socket inside `park`. `wake_if_event_since` and `abandon` call wakers from both places without a log entry.
    That breaks no rule: each event must be followed by a logged wake, but not each wake must be logged.
  - If a user's waker panics when it is dropped, and its socket was dropped before, that panic ends the `block_on` whose
    reactor frees the socket.
  - `Io::poll` looks at the readiness before it asks the OS, and gives this same look to `set_waker` and `clear`. An older
    or newer one could lose an event.
  - `Io::try_io` clears the readiness without `IoKernel`, and so does a read or write that moved less than it could: we
    trust that the OS then has no more, and sends an event when it has. The kernel's log shows neither. After the error that the
    runtime of the socket has ended, or stands still in `block_in_place`, that log says wrongly that the socket waits.
  - `Io` meets what `IoKernel` requires: it is registered once, and no poll suspends before that. Who waits for a worker to
    register the socket is not in the kernel's log.
  - Sockets are registered by the number of their descriptor (`OsSource`), which must stay open until they are
    deregistered: else events are lost, or freed memory is used (the known limit in §2). A worker that was asked to register one does so under a lock; before the socket is closed, its number is taken away
    under the same lock. `SocketRecordRef` cannot be copied and `deregister` uses it up, so this happens at most once.
  - `read_into` gives memory that is not initialized to a read of the OS (2 `unsafe` lines).
  - Missing: Unix sockets, pipes, `AsyncFd`, and moving a socket to the worker that uses it.
- **`lion::spawn` in a task gives the new task to the same worker.** It starts there, unless a worker without tasks steals it. In
  `MultiRuntime::block_on` it gives tasks to the workers in turn, as the runtime's handles do everywhere.
- **The thread that calls `block_on` is no worker**: `worker_threads = 3` starts three. It runs what `block_on` is given and
  the tasks of `spawn_local`, and both only while it is inside `block_on`. `spawn_local` on a worker panics.
  Each such thread has an executor of its own, `CALLER` in `lion-executor/src/lib.rs`, until it ends. So several threads may be
  inside `block_on` at once. Inside another `block_on` or a task, both `MultiRuntime::block_on` and dropping the
  runtime panic: a worker could wait for itself. `lion/tests/callers.rs` tests this; nothing of it is proven.
  `block_in_place` makes an inner `block_on` possible. The worker that waits there runs no task and serves no socket meanwhile. On the
  thread that it waits for, `spawn` and the first wait for a socket leave it out, unless there is no other. All other threads, also those of
  `spawn_blocking`, do not know that it waits, and may still give it tasks and sockets. If the closure waits for one of these, or, with
  one worker, for any task, it waits forever. The same holds for a task that blocks its worker in another way, as with `block_on` of a
  runtime of its own.
- **`Handle::block_on` inside `block_in_place` uses a stand-in**: a further worker with its own thread, reactor and table, which the
  runtime keeps and ends with itself, or, if it is in use then, after that call. It gets the tasks and sockets of that call, so these work even
  if all workers wait in `block_in_place`. They stay there after the call. What the closure gives to `Handle::spawn` or `lion::spawn` goes to one as
  well; the first time, that starts a thread. A runtime has at most as many stand-ins as there were such calls at the same time, one more, and one for each that waited itself for a call. If a task
  that an earlier call has left there blocks its thread, those of the next call wait for it. If two tasks that earlier calls have left wait in
  `block_in_place`, and one of them for the other, a call of the other may get the thread of the first. Then both wait forever. `MultiRuntime::block_on` has no stand-in,
  nor has a `Handle::block_on` in `spawn_blocking` for which a closure in `block_in_place` waits: with all workers waiting, these can wait forever.
  During such a call, the thread of its stand-in knows which workers wait for it, and so do closures in `block_in_place` there. So a task that
  would wait for a socket of these workers gets an error of the kind `Unsupported`, and a socket without a worker goes to another worker, or
  gives this error if there is none. All tasks there get the error, also those that nobody waits for, and those of an earlier call. It
  comes at once, also if the task has a timeout around its read, or selects between that and something else. A closure in
  `block_in_place` there keeps what it knew at its start, so it may get the error also when that call has ended.
  A thief brings no task to a worker that waits: a worker steals only between two polls, and it waits inside one. Nobody steals from a stand-in.
  But a task may be stolen after it first waited for its socket, and then call `block_in_place` on another worker than that of the socket. So the
  same program may get this error in one run and not in the next.
  `lion-executor/src/stand_in.rs`, plain Rust, does this; `lion/tests/handle.rs` tests it; nothing of it is proven.
- **Do not wait in `block_in_place` for a task that uses a socket from outside of the closure**, unless `lion::spawn` started it inside
  `Handle::block_on`. Else it can wait forever: the socket may need the very worker that waits for the closure, and the task does not know that. So in
  - `let task = handle.spawn(read); handle.block_on(task)`,
  - `handle.block_on(async { handle.spawn(read).await })`, with a handle from outside of the call,
  - a closure that waits for its task by other means than `Handle::block_on`, such as a channel of `std`,
  - a call that waits for a task of an earlier call, if that has begun to wait before,
  - `MultiRuntime::block_on` in the closure, which has no stand-in: its tasks go to workers that do not know who waits.

  What to write instead: `handle.block_on(async { lion::spawn(read).await })` gives an error of the kind `Unsupported` where these wait forever. To make it work, make
  the socket inside the call, or wait for the task outside of `block_in_place`.
- **`Handle::current()` and `block_in_place` panic as Tokio's do**: the first outside of any runtime (`try_current` gives an error), the second in a
  runtime of one thread. Unlike Tokio's, `block_in_place` also panics in destructors that run as such a runtime is dropped.
- **A `LocalSet` belongs to the thread and runtime that first run it**; in others it panics, where Tokio's may move. Until its first
  `run_until` or `block_on` it keeps its tasks. Then they go into the queue of that thread's executor, and run whenever that runs, also
  while nobody waits in the set. Dropping the set drops their futures at once. `lion-executor/src/local_set.rs`, plain Rust, does this;
  `lion/tests/local_set.rs` tests it. To the proofs, such a task is any other that ends when it is cancelled. A task of
  `spawn_local` without a set stays, also when the runtime of several threads is gone, until its thread ends.
- **Each worker watches only its own sockets and timers.** While one task runs for long without a pause, no socket of its worker is
  looked at: tasks on other workers that wait for such a socket wait as well. So give long work to `spawn_blocking`, which has
  threads of its own. `block_in_place` does not help: its worker waits until the closure is done.
- **Each `park` scans the timer wheel for the next deadline**, as nothing sets the wheel's `cached_min`. This was found by reading, not measured.
- **A timer that gets due while `park` waits for the OS is woken only by the next `park`.** This is a known limit: `park` looks for due
  timers with the time from before its wait. The next one comes after `block_on`'s own future and the rest of this tick and the start of the
  next had their polls, and it does not wait then. Proven is that a park wakes exactly the timers that were due at the
  time that it logged when it looked at the clock (`due_are_gone`), and that it waits no longer than until the first timer
  (`waits_no_longer`). How late a timer is after all is not proven here.
- **A task may keep the others waiting.** Lion does not make a task pause after many
  operations in a row that were ready at once: `lion-executor/src/coop.rs` has only the place for it. So a
  task whose locks, channels, timers or sockets are always ready can go on in one poll for as long as it
  likes, and the other tasks of its worker wait. The theorem's limit on one poll does not hold for such
  a task.
- **Tested, not proven: that safe code cannot cause these memory errors.** Threads share a mutex guard only if its data is `Sync` (doc tests
  in `mutex.rs`), any thread may give closures to the blocking pool (`blocking_threads.rs`), two threads may use one socket at once
  (`socket_races.rs`), a `lock()` that gave its guard and is polled again panics (`one_guard.rs`), and a timer wheel leaves the timers of
  another one alone (`lion-timer-wheel/tests/foreign_timer.rs`). Other `unsafe` code was read by agents, who found no more. That is no proof.
- **What Miri does not run** (`cargo +nightly miri test`, with `-Zmiri-disable-isolation`). It has no UDP, so the tests
  that need it are marked to be ignored there: `grep -rn "ignore = \"Miri"`. It leaves out `tests/socket_threads_in_order.rs` and
  `tests/sleep_and_wake.rs` as a whole. So Miri never sees the code of `UdpSocket`. It does run the tests with TCP and Unix sockets. `tests/block_on_wake.rs` and
  `tests/spawn_wakes_park.rs` measure time and fail under Miri, as it is too slow. `tests/waker_panics.rs`
  leaks all panics of a park but the first on purpose, so it needs `-Zmiri-ignore-leaks`. So do
  - as the threads of the pool never end: `lion-utility/tests/{blocking_threads,join,sync_breadth,panic_abort,sockets,socket_threads}.rs`
    and the unit tests of lion-utility;
  - as Lion leaks a panic whose drop could panic too: `lion/tests/destructors.rs` and the unit tests of lion-executor;
  - as the test itself leaks a runtime, or leaves threads that never end: `lion-utility/tests/{runtime_context,other_thread}.rs`.

  `lion-utility/tests/socket_threads.rs` needs at least 4 threads of the pool, so no lower `LION_BLOCKING_THREADS`.

  Miri cannot run `lion/tests/in_own_process.rs`, as each case starts the program again. With `LION_IN_OWN_PROCESS=1`, a case runs in the
  program itself: `cargo +nightly miri test --test in_own_process -- --exact test::NAME`. So up to 31 of the 33 pass; not
  `a_refused_udp_read_gives_an_error` (no UDP) and `main_obeys_its_arguments` (Miri's threads are not in `/proc`).
  `tasks_run_without_block_on` can fail there too, as it measures time.
- **Miri checks slightly other code than runs.** Under Miri the reactor does not ask the OS for urgent data, as Miri does not know
  it (`cfg(miri)` in `io_driver.rs`). So there `has_urgent` is never set, and `lion-utility/tests/short_reads.rs` is left out.
- **A `lion_executor::Runtime` stays on the thread that made it**: it is not `Send`. A program that moves one does not compile.
- **What was reviewed**: agents other than the author reviewed lion-executor's code when
  each task had just got an allocation of its own: its trusted functions and axiom, `Send` and `Sync`, shutdown and panics, reference
  cycles, and what the ticket proof of that time ruled out. Another agent later reviewed the atomic flags that tasks had then, and the
  trusted items, by reading only, and found no lost or doubled wake. Both are replaced by plain flags under the lock of the queue. Nobody has reviewed
  what changed between these two reviews as a whole.
- **The lock of the queue may hold a thread up.** The worker takes it once per turn, once more in each loop of turns, and twice in each
  park, any thread for each new task and for each wake of a live task, also if that task was woken already. No user code runs while it is held, only a few steps. But the system may stop a
  thread just then, and `std::sync::Mutex` does not promise who gets it next. That the worker gets it falls under
  the assumption that a tick ends. That others get it falls under those that a called waker, or somebody else's wake, puts the task
  into the queue in time (`called_wakers_wake`, `somebody_wakes_in_time`). The wait comes before `Joined`.
  When an executor goes away, it holds the lock until all its tasks are marked as done, however many there are.
- **Not proven: that each call of `Executor::tick` adds a complete tick to the log.** The theorems count ticks, so they rely on it.
- **A second theorem, for workers that steal, is not joined to the code yet.** `lion-liveness/src/stealing/spec/theorem.rs` says it and
  `stealing/proof/every_task_finishes.rs` proves it, for a task that may itself be stolen, any number of times. It is about
  the steps in `stealing/spec/steps.rs`. What is not proven of the code there is listed above, under "What the proof about steals covers". It counts the ticks of the worker that
  owns the task at that moment. If this worker hangs, the theorem says nothing of the task. It needs one source of task IDs for all
  workers, which `Seat::for_all` in lion-executor makes. What it assumes is in `stealing/spec/assumptions.rs`.
  - **A tick may also end with a logged steal.** Proven of a tick that begins with a task in the queue is only that it polls
    something, or that its log names a steal from this worker.
  - **Assumed, not proven: that a task which waits for a socket of another worker is woken in time.** After a steal this is the usual case.
    It falls under the assumption for waits for another task or thread (`somebody_wakes_in_time`). So it is assumed of Lion's own code,
    too: that worker goes on, hears that the socket is ready, and wakes all in the socket's list (`Waiters`). Only tests check it
    (`lion-utility/tests/{socket_threads,socket_threads_in_order,other_thread}.rs`).
  - **Not covered:** the second of two tasks that wait for one direction of a socket of their own worker; a task that waits for a quiet
    socket of its own worker and a busy one of another; and a task that polls only some
    of its futures and asks for nothing new, as with `FuturesUnordered`. The last one also with one worker.
  - Three whole runs show that the assumptions do not contradict each other. In each, a task is stolen. In `stealing/proof/example_run.rs`
    it yields once, in `example_run_with_a_timer.rs` it then waits for a timer, and in `example_run_with_a_wait_elsewhere.rs` for a socket
    of its old worker. In the last one the old worker hangs, so the wake
    comes from nowhere: it shows only that the assumptions fit together, and is no run of Lion. No run has a socket of the task's own worker.
- **A third theorem, in time, is proven for the model, and not joined to the code yet.** `lion-liveness/src/in_time/theorem.rs` says it, and
  `in_time/proof/every_task_finishes.rs` proves it: after `time_to_finish`, every task is finished, whoever steals it, and whichever worker watches its
  sockets. It says nothing of Lion's code until what it asks of the code, below, is proven there. One example run shows that its
  conditions can hold together (`the_theorem_applies` in `lion-user-program/src/example_run.rs`): 1 worker, no steal, no timer, no socket, shorter than `max_tick_time`.
  - Assumed of the system and the program (`in_time/assumptions.rs`), 4 things: each worker begins a tick in any `max_tick_time`, if Lion asks for no sleep
    above its own limit; at least one thing that an idle task waits for comes within `max_wait_time`, be it a timer, a socket or a call of its waker
    (a wait that was dropped, as by `select!`, is no longer something it waits for, so an event for it does not count); the
    task is finished after `max_polls` polls; at most `max_local_q` tasks wait in its queue.
  - Asked of the code (`in_time/code.rs`), and not proven of it as a whole: an event of a socket, a timer or a call of a waker wakes the task. Each condition says
    there what is proven of it. Two logs that it speaks of, of what happens to sockets and of calls of wakers, are not in the code yet.
  - Trusted once such a log is there, unless a proof links them to the code: 5 kinds of notes about sockets (`in_time/sockets.rs`). A wrong note can hide a lost wake.
    `NoMore`: only the system knows, or the user's closure says it (`try_io`, `async_io`); after a short read or write it is what the system's
    documentation says, not its answer. A wrong one: an event counts as used up. `Waits`: that the waker wakes the task that the note names, or none, as for
    the future of `block_on`. A wrong one: nothing is asked for the task that really waits. `by_poll_method`: a wrong `true` ends the wait once another task calls a
    `poll_*` method. `LooksAgain`: that Lion looked, and called the waker if the socket was ready. A wrong one excuses what was used up before
    it. `Ends`: that the wait is over. A wrong one: nothing is asked for that wait, and an assumption about the program fails instead, so the program gets the
    blame for Lion's fault.
  - The code must change first: the reactor logs an event after it has marked the socket, not before (`process_io_events`). And while a socket is
    being registered by another worker, a `poll_*` method can push out the waker of another task and then return without a wait
    (`poll_registered` in `lion-utility/src/net/io.rs`). By reading only.
  - Not covered: a wait with a waker that wakes no task or that another library made; and a wait until a worker has registered the socket, which counts as a wait for a
    call of the waker. Two waits of one task at once for the same direction of one socket: the task's log counts only the later, so if that one ends, nothing asks for the wake of the
    first. Tasks that wait through the wakers of a library, as `FuturesUnordered` makes them, are a common case of the first kind.
- **A trial, `lion-user-program`: a program takes part in the proof that its tasks finish in time.** 2 tasks and a channel for one value.
  `src/finishes.rs` proves a time for this program, but it takes the following as given.
  - It uses the third theorem, which is proven for the model. **That Lion's code does what this theorem asks (`lion-liveness/src/in_time/code.rs`) is not proven as a whole**,
    and what it asks of the system and the program (`assumptions.rs` there) is assumed, but for two things: that what a task waits for comes in time, and
    how many polls it takes. These two are proven here, from the rest of this list.
  - Assumed of a channel for one value, not proven of `lion-utility/src/sync/oneshot.rs` (all in `lion-liveness/src/in_time/program.rs`):
    - `sends_settle`: once a task has logged that it sent, or that the receiver was gone, nobody has to wait there any more, for ever.
    - `nobody_waits_in_vain`: a receive waits only if at that moment nothing was sent and no side was gone. `OneshotKernel` proves this decision;
      that the lock makes it and the park one step is by reading.
    - `sends_wake`: when the poll ends in which a task sent, the receiver does not wait for this channel any more. False for a poll that begins to
      receive, gives that up, and waits for something else, as a timeout does.
    - `wakes_have_a_cause`: a task that has only ever waited for this channel is polled again only after something was sent or a side was gone.
      This limits the number of its polls, which the theorem asks for.
  - Of the program, in `is_run_of_the_program`: task 1 is spawned at most `max_spawn_time` after task 2. If the thread that spawns them stands still for longer
    in between, the theorem says nothing of that run.
  - `polls_fit`: the log of a task and the logs of the workers tell of the same polls, and each poll that ends Pending has asked for a wake.
  - `keeps_promise`: in a run, the log of a task keeps its promise. Verus checks the promise in the code of the task, but that this log is the one in the run is
    assumed, and so is which task of the run runs which code. Verus accepts code that breaks the promise unnoticed: a task may await any future, also one that
    logs nothing and never wakes it; it may make a second log with another promise; or it may lend its log to another task.
  - Trusted functions and types: section 3 lists them, under `lion-user-program`.
  - `src/example_run.rs` has one run that meets all these conditions at once, so they do not contradict each other. It has 1 worker, no steal, and is
    shorter than `max_tick_time`.
- **The top theorem holds under assumptions.** `lion-liveness/src/composed/spec/theorem.rs` says it for any number
  of workers (`every_task_finishes`), and `composed/proof/every_task_finishes.rs` proves it. The proof speaks of logs. That the
  code writes such logs is proven only where that file says PROVEN. The assumptions do not contradict each other. Three whole
  runs show it: `the_assumptions_can_hold` with one timer,
  `the_assumptions_can_hold_with_a_socket` with a socket, a timeout dropped early, and a wake by another
  thread, and `the_assumptions_can_hold_for_a_server`, where the future of `block_on` accepts connections
  and spawns a task for each. There a connection is registered as it is accepted; in the code, when its task first waits for it. That a called waker puts the task into its queue in time is assumed. That a
  woken task joins only the queue of its owner is proven at the code (`WokenQueue::wake` in lion-executor),
  and is no part of the theorem. What the statement assumes is marked ASSUMED in that file, but for
  `grows_when_polled`, of which the head of `composed/spec/alignment.rs` says so. Known limits:
  - **It assumes that nobody steals our task** (`stays_with_its_worker`). A runtime with several workers now steals of itself, and nothing in it
    keeps our task from it. So the theorem holds only where the runtime has one worker, or stealing is switched off
    (`Builder::never_steal`), or nobody happens to steal our task. Other tasks may be stolen. The theorem above is the one for a task that may be stolen.
  - In this theorem, each worker has its own reactor and its own task numbers. In the code, all workers of a runtime take their numbers from one source, which gives none twice. One reactor for all workers does not fit.
  - **Nobody may take a socket or timer away while our task waits for it.** A task may use a socket that another one opened,
    one may read while another writes, and nothing is asked of sockets that our task does not wait for. But until our waker
    is called, nobody may drop the socket, nor set a different waker for the same direction. If two tasks wait for one
    direction with `poll_*` methods, the last one replaces the waker of the first. Then the theorem does not cover
    the first, which may really wait for ever. Otherwise the first keeps its place and stays covered.
  - Other tasks can still break it for ours if they block the thread, or put more than `max_local_q` tasks into the queue.
  - It assumes that the reactor does one round per tick, and that each wait of a task for a timer or socket has its event in
    the reactor's log. No proof links the logs of the crates.
  - Within one worker the logs fit for timers that are set again, dropped early, or dropped after they fired. This is
    checked by reading the code and against the statement, not proven. `SleepKernel` gives the utility log
    `result: true` in each case, also for a timer that had fired. The rules ignore that field.
  - **A socket or sleep waited for on another worker than its own.** The wait has no event in the right reactor, so the
    theorem says nothing about the task while it waits so. Other tasks are not affected. A connection of
    a server belongs to the worker whose task first waits for it, so this is about tasks that wait for a socket later than a task of another
    worker, or than somebody outside of the workers, as in `block_on`. They work, but are not covered. The same holds for a socket of another runtime on the
    same thread.
  - **Wakers without a log entry are not covered.** These are the wakers in the list of a socket (`set_waker_elsewhere`, see the
    top of this file). They have a place of their own, so they never replace the waker that the log shows, and the tasks
    whose waker it shows stay covered.
  - A sleep that is dropped outside of all runtimes, or by a waker inside a park, has no event for the drop. The theorem says
    nothing about the task whose log has that drop. The timer stays until its time, unless it goes back to its reactor (§2). Then the event
    comes later, before that reactor's next park. No assumption asks for it earlier, as a task only waits for timers of its last poll.
- **That a wake reaches the queue in time is assumed in the theorem** (lion-liveness does not see the
  waker's code). In lion-executor it is proven for wakes from any thread: whoever wakes an idle task puts
  it at the back of the queue, and the log of the queue gets its `Joined` in the same hold. The worker copies
  that log to its own whenever it looks, so its log has the same events in the same order.
  Only the worker takes tasks out for a poll. Others may steal the first ones, which both logs show. `Executor::park` sleeps at most once, and what joined before the look that follows
  the sleep is in the worker's log right after `Park`. Trusted: `park_raw` sleeps once. The log does not tell wakes in the sleep from those just before it. The two
  crates share only the logs.
- **The clock need not move between two looks.** The reactor looks at the clock once per park, in milliseconds, so
  many ticks of a busy worker see the same time. The theorem covers such runs. It assumes only that the deadline of a timer that the task waits for
  shows within `max_timer_rounds` rounds of the reactor (`deadline_comes_within`). For a busy worker that number is large,
  as it counts rounds. That the clock never goes back is not assumed: the proof of the wake (`timer_wakes`) does not need it.
- **All loops that Verus reads are proven to end, except two.** Trusted and plain Rust is not read. This does not cover the code that a
  drop at the end of a scope runs, nor a wait for a lock (see the semaphore's part below).
- **One loop is not proven to end**: that of `Readiness::clear` (`lion-reactor/src/readiness.rs`), which each read or write of a socket
  calls that finds nothing. It is argued only, and Verus accepts a `clear` that never returns. The loop
  tries to take one bit out of the socket's word, and tries again if another thread changed the word
  meanwhile. It gives up when the word counts a new event. Until then others can change the word only a few times:
  the last event sets its bits once, the end of the reactor sets one, and each of the two bits that are ever cleared can
  only be cleared as often as it was set. On some processors, not on x86, the exchange may also fail without a reason, which the hardware does not keep up.
  What it takes away is proven: see "It cannot clear a readiness bit" above.
- **The other loop that is not proven to end** is that of `TaskRef::wake_by_ref` (`lion-executor/src/types/task.rs`), which each wake of a task calls.
  It reads which worker has the task, takes the lock of that worker's queue, and reads again. If another worker stole the task in between, it tries
  again there. So each further try needs one more steal of this very task, just between the look and the lock.
  Between two polls a task can be stolen only so often: each steal takes the first tasks of a queue, polls one, and puts the others at the front of the
  thief's. So a wake without end would need a task that is polled and stolen again without end. Nothing in the code rules that out.
  What a wake has done when it returns is proven. *What Verus does not catch*: a wake that tries the old worker again and again. The test
  `a_wake_that_comes_too_late_goes_to_the_new_owner` in `steal_tests.rs` does.
- `tools/check_source.py` refuses any other loop or recursion with this mark or with `assume_termination`. Verus has no other mark that switches this check off.
- **The compiler may read other code than Verus** where a `cfg` mark stands, and Verus does not notice. `tools/check_source.py`, which `ci.sh` runs first,
  lists all these marks and refuses each that is not a `use` line for Verus only, test code, or on its short list. It also refuses
  `include!`, a `#[path]` out of the folder, and `cfg` under another name. It reads text and knows no macros. *Not covered*: a `use` line for
  Verus only that gives a name another meaning than the compiler sees, marks that a macro of another crate brings, and what else misleads a reader of text.
- **Two loops whose end needs a word.** A tick has a
  fixed number of turns, however many tasks other threads add. The loop that picks a wheel's
  number (`lion-timer-wheel/src/timer.rs::TimerPlaces::new`) tries again only if another wheel
  took the number, so the next one is higher. When all 2^64 are used, `Reactor::new` gives an error.
- **SMT resource-limit (`rlimit`) debt**: the project policy is
  `#[verifier::rlimit(N)]` with N ≤ 50 for new proofs. A legacy corpus of ~68
  items exceeds 50, concentrated where quantifier density is inherent:
  lion-liveness's inhabitation/witness constructions (concrete multi-event logs
  evaluated under every env clause) and lion-reactor's safety/park preservation
  lemmas. rlimit only raises the solver's resource budget — it has no soundness
  impact; the cost is verification-time fragility across Verus/Z3 versions.
  These are inventoried by `tools/audit_scan.sh`.

**Where the utilities sit.** The liveness proof models two actors: user tasks
(via bounded behavioral assumptions) and the runtime kernel (via the ghost log).
Real user tasks, however, interact with the kernel almost entirely through the
runtime's primitives — TcpStream, sleep, Notify, mpsc — so we extend a
verification method to them in lion-utility. Note that this verification does
NOT mechanically connect to the liveness proof's user-code assumptions: the
utilities are themselves user code, sitting on the far side of that assumption
boundary, and the two sides share no vocabulary or statement (the informal
five-step chain is documented in §4). Because the utilities must present a
Tokio-shaped API, they unavoidably carry substantial trusted glue — the interop
semantics involved (std Waker identity, generic payload moves, Drop/Pin, the
async surface) lie outside Verus's supported subset. The runtime core fares far
better on this axis: its logic is much denser than a primitive like TcpStream,
so its trusted residue is a thin leaf boundary rather than a thick shell. The
strategies are therefore inverted: the core is a verified body with trusted
per-function leaves at the OS edge, while each utility is a verified
decision-kernel state machine invoked by a trusted whole-module shell that
executes its decisions (see the lion-utility section in §4).

---

## 3. Full inventory

For handwritten items, file:line is the
`#[verifier::external_body]` attribute line; for items marked "(macro-generated)",
file:line is the `reactor_log_action!` invocation site —
the single external_body attribute lives in the macro body (reactor ext.rs:27,
only lion-reactor has such a macro), whose ensures/frame clauses are shared verbatim by every
expansion, so auditing them all reduces to auditing the macro body once. Because
of this, `grep -rn "verifier::external_body"` is auxiliary only (109 attribute
lines stand for the 120 items); the AUTHORITATIVE inventory is these tables plus
the macro-invocation list. The "trusted postcondition" column summarizes
what the `ensures` clause claims — this is exactly what verification trusts
without checking. "no ensures" means the item is trusted only not to break
memory safety / type soundness.

Each item carries one of four categories:

- **semantic** — the ensures carries a nontrivial semantic claim (the trusted
  container models, the slot-mutation leaves' exact effects incl. `level_counts`
  increments, view-matching clones);
- **ghost-log** — the ensures says only "the ghost log gains one fixed-shape event;
  every other field unchanged" (the begin/end action and `log_*_action` families;
  rows that also perform a real mio/waker effect say so);
- **raw** — zero or near-zero ensures: a claim-free primitive effect;
- **view** — opaque type wrapper or uninterpreted spec-view declaration.

Tally: 120 items = 42 semantic + 17 ghost-log + 36 raw + 25 view.

**A trusted function must not promise the impossible.** If wrong code can call it at a moment when it does, Verus accepts anything after the call, even
`assert(false)`. Agents searched for such functions on purpose and found five, one line away from today's code, so they now require more. None promises more than before.

| trusted function | requires now | its callers |
|---|---|---|
| timer wheel: `slot_push` | `level_counts_wf()` and a count below `u64::MAX` | 2, both in `wheel.rs`, checked by Verus. `has_room` proves that no count is full: entries have distinct IDs, and none has 0 |
| `slot_swap_remove`, `slot_drain` | `level_counts_wf()` | 1 each, in `wheel.rs`, checked by Verus |
| lion-slab: `ensure_slot` | a slot below `usize::MAX` | 1, `Slab::insert`, checked by Verus |
| `grow_front` | no more than `usize::MAX` slots afterwards | 1, `Slab::insert`, checked by Verus |

`TimerWheel::insert` and `renew` ask for an ID that is not 0; their only caller, `Reactor::register_timer`, is checked. `Slab::insert` passes both of its
conditions on to its caller. **No crate uses lion-slab**, only its own test, which is plain Rust; a new user in plain Rust would not be checked.
`tests/model.rs` in both crates fails on the versions that the attack used.

We looked for this only where a number grows by one, and in these two crates. *Not repaired*: lion-executor's `park_raw` promises nothing impossible, but does not ask *whose*
`SleepToken` it gets. So a worker may sleep up to 100 ms with work waiting, on the look at another, empty queue.

### lion-reactor (52 items)

| file:line | fn name | category | trusted postcondition |
|---|---|---|---|
| src/reactor/ext.rs:44 | `Reactor::park_begin_action` | ghost-log | ghost log gains exactly one `Park{result:None}`; exec fields unchanged (macro-generated) |
| src/reactor/ext.rs:51 | `Reactor::park_end_action` | ghost-log | ghost log gains `Park{result:Some}`; exec fields unchanged (macro-generated) |
| src/reactor/ext.rs:58 | `Reactor::register_io_begin_action` | ghost-log | ghost log gains `RegisterIoResource{result:None}`; exec fields unchanged (macro-generated) |
| src/reactor/ext.rs:65 | `Reactor::register_io_end_action` | ghost-log | ghost log gains `RegisterIoResource{result:Some}`; exec fields unchanged (macro-generated) |
| src/reactor/ext.rs:72 | `Reactor::deregister_io_begin_action` | ghost-log | ghost log gains `DeregisterIoResource{result:None}`; exec fields unchanged (macro-generated) |
| src/reactor/ext.rs:79 | `Reactor::deregister_io_end_action` | ghost-log | ghost log gains `DeregisterIoResource{result:Some}`; exec fields unchanged (macro-generated) |
| src/reactor/ext.rs:86 | `Reactor::set_waker_begin_action` | ghost-log | ghost log gains `SetWaker{result:None}` recording rid/interest/waker; exec fields unchanged (macro-generated) |
| src/reactor/ext.rs:93 | `Reactor::set_waker_end_action` | ghost-log | ghost log gains `SetWaker{result:Ok(())}`; exec fields unchanged (macro-generated) |
| src/reactor/ext.rs:101 | `Reactor::register_timer_begin_action` | ghost-log | ghost log gains `RegisterTimer{result:None}`; exec fields unchanged (macro-generated) |
| src/reactor/ext.rs:109 | `Reactor::register_timer_end_action` | ghost-log | ghost log gains `RegisterTimer{result:Some}`; exec fields unchanged (macro-generated) |
| src/reactor/ext.rs:117 | `Reactor::deregister_timer_begin_action` | ghost-log | ghost log gains `DeregisterTimer{result}` with the given ghost `result`; exec fields unchanged (macro-generated) |
| src/reactor/ext.rs:128 | `Reactor::log_get_current_time_action` | ghost-log | ghost log gains `GetCurrentTime{t@}`; exec fields unchanged (macro-generated; clock monotonicity is PROVEN in the verified wrapper `get_current_time_action`, which clamps the raw reading to `wheel.elapsed`) |
| src/reactor/ext.rs:138 | `Reactor::register_io_source_action` | ghost-log | log gains matching `Outbound::RegisterIoResource{result}`; source/fields unchanged. On success `socket_poller` gains the record and its source under its ID (real effect: `IoDriver::register`, i.e. mio `registry.register` with the address of the record as the token; the table gets a reference to the record) |
| src/reactor/ext.rs:173 | `Reactor::deregister_io_source_action` | ghost-log | requires that this resource is registered with this source. Log gains matching `Outbound::DeregisterIoResource{result}`; source/fields unchanged; `socket_poller.sources` loses it (real effect: mio `registry.deregister`; if that succeeds, the reference goes to the list for `free_released`, else it stays) |
| src/reactor/ext.rs:199 | `Reactor::poll_events_action` | ghost-log | log gains `Outbound::PollEvents` whose logged count equals the returned event vec length; `socket_poller.polled` is that vec, and nothing else changes it; requires `has_freed`: `free_released` ran since the last poll; fields unchanged; each event is for a record that is not freed. Residual trust: the OS returns the tokens it was given, not after a successful deregister, and its flags match real readiness. The token is the address of the record, so this trust is also what keeps `get` from freed memory: the OS gives only addresses whose record the table still holds. A source can break that (`types/source.rs::OsSource` says what it must do; §2) |
| src/reactor/ext.rs:233 | `Reactor::io_event_ready_action` | ghost-log | requires an event of the last poll, a `Marked`: its readiness bits were set, and a `Called` for the waker found elsewhere, if any. Ghost log gains `IoEventReady{event@}`; exec fields unchanged |
| src/reactor/ext.rs:257 | `Reactor::publish_cached_now` | raw | no ensures — writes the park-cycle clock observation into the trusted handle layer's thread-local cache (`handle.rs CACHED_NOW`), entirely outside verified state; a stale value can only delay a completion decision |
| src/reactor/ext.rs:294 | `Reactor::wake_task_action` | ghost-log | log gains `WakeTask{waker@, source_rid@}`; fields unchanged (real effect: `wake`) |
| src/io_driver.rs:22 | `struct IoDriver` | view | opaque: the mio registry, the records of the sockets that the OS may know, the list of released ones, and that of timers that other threads gave back |
| src/io_driver.rs:29 | `struct EventSocketRecordRef` | view | opaque: the address of the `SocketRecord` that an event is for |
| src/io_driver.rs:38 | `struct SocketPoller` | view | opaque: the epoll instance, its events, and the shared `IoDriver`. Its two maps, `records` (not freed) and `sources` (to be deregistered), `polled` (the events of the last poll) and `has_freed` are uninterpreted, so only the leaves here say anything of them. |
| src/io_driver.rs:65 | `SocketPoller::get` | semantic | the record of an event, from its address (`unsafe`). Requires `has`: the record is not freed. The result borrows the `SocketPoller`, so nothing is freed while it is used |
| src/io_driver.rs:78 | `SocketPoller::free_released` | semantic | `records` keeps its entries or loses some, and nothing is said of which. The list is also filled by sockets dropped on other threads, which cannot reach the reactor's proofs, so the proofs cannot know what is on it. The claim is as weak as it can be: afterwards no record can be read unless a later poll reports it. Also gives `has_freed`, which the next poll requires |
| src/io_driver.rs:90 | `SocketPoller::new` | semantic | nothing is registered. Creates the OS handles (mio Poll / Events / Waker); all other empty-state invariants are PROVEN in verified `Reactor::new` |
| src/io_driver.rs:104 | `SocketPoller::driver` | raw | no ensures |
| src/lock.rs:19 | `struct Lock` | view | `std::sync::Mutex` with an invariant. vstd has no mutex; its `RwLock` spins and never drops what is in it, which would leak wakers. A `PCell` does not do: a socket may be used or dropped on another thread |
| src/lock.rs:23 | `struct Locked` | view | opaque guard |
| src/lock.rs:27 | `struct Taken` | view | opaque guard, while the contents are out |
| src/lock.rs:34 | `Lock::new` | semantic | requires the invariant |
| src/lock.rs:42 | `Lock::lock` | semantic | the contents satisfy the invariant |
| src/lock.rs:62 | `Locked::get` | semantic | a shared reference to the contents |
| src/lock.rs:69 | `Locked::take` | semantic | moves the contents out. If they are never put back, later uses panic |
| src/lock.rs:83 | `Taken::put` | semantic | requires the invariant; unlocks |
| src/types/waker.rs:30 | `Waker::clone` | semantic | clone views equal to original (`result@ == self@`) |
| src/types/waker.rs:100 | `call_waker_set_elsewhere` | semantic | returns a `Called` for the waker that it was given, which `io_event_ready_action` requires. Trusted: it really calls the waker. The log does not show the call. It does nothing else |
| src/types/waker.rs:110 | `resume_waker_panic` | raw | no ensures, requires `is_one_park` and that no registration was lost — at the end of a park, continues the first panic of a waker in it |
| src/types/source.rs:8 | `struct Source` | view | opaque: the number of a descriptor |
| src/types/source.rs:17 | `Source::view` | view | uninterpreted spec view onto `SourceView` |
| src/types/interrupt_handle.rs:57 | `struct InterruptHandle` | view | opaque wrapper (Arc + AtomicBool + mio::Waker) |
| src/types/interrupt_handle.rs:65 | `InterruptHandle::view` | view | uninterpreted spec view (`int`) |
| src/types/interrupt_handle.rs:72 | `InterruptHandle::clone` | raw | no ensures (opaque effect) |
| src/types/interrupt_handle.rs:81 | `InterruptHandle::wake` | raw | no ensures (opaque effect) — mio wake if the flag is up, which it lowers |
| src/types/interrupt_handle.rs:86 | `InterruptHandle::will_sleep` | raw | no ensures (opaque effect) — raises the flag: `wake` makes the system call from now on |
| src/types/interrupt_handle.rs:91 | `InterruptHandle::awake` | raw | no ensures (opaque effect) — lowers the flag |
| src/types/io_result.rs:6 | `struct IoError` | view | opaque wrapper of `std::io::Error` |
| src/types/io_result.rs:14 | `IoError::view` | view | uninterpreted spec view (`int`) |
| src/types/io_result.rs:48 | `IoError::resource_id_overflow` | raw | no ensures (opaque effect) |
| src/types/time.rs:71 | `Duration::from_std` | raw | no ensures (opaque effect) |
| src/types/time.rs:78 | `Instant::now` | raw | no ensures (opaque effect) — millis since process-start baseline |
| src/types/time.rs:83 | `Instant::elapsed` | raw | no ensures (opaque effect) — saturating sub against now() |
| src/types/time.rs:93 | `Instant::add` | raw | no ensures (opaque effect) — saturating add |
| src/types/time.rs:102 | `Instant::sub` | raw | no ensures (opaque effect) — saturating sub |

Plain Rust, not seen by Verus: `handle.rs`, `reactor/enter.rs`, and in `io_driver.rs` the bodies
behind the leaves above (`IoDriver::{register, deregister}`, `SocketPoller::{setup, poll, close}`).

**Requirements that `handle.rs` and `park_raw` must meet themselves.** Verus does not check their calls. Besides the
invariants, which every function of `Reactor` keeps:

| call | requirement | why it holds |
|---|---|---|
| `register_timer` → `register_timer` | the deadline is after `wheel.elapsed` | `register_timer` raises an earlier deadline to 1 ms after `wheel.elapsed` |
| `deregister_timer` → `deregister_timer` | this reactor registered the timer under this ID (`is_pair`) | `owns` was just checked; `register_timer` gave the `Sleep` both together. Also lion-executor's `flush_pending_deregister`, for the timers of `take_timers`: there `has_made` was checked before `give_back` |
| lion-executor's `park_raw` → `park` | no timer waits in `pending_deregister` | `flush_dropped_timers` ran before, until none was left; between the two, `Executor::park` runs no code of the user |
| `set_waker` → `set_waker` | this reactor registered the socket and has not deregistered it (`is_registered`) | the record's driver was just compared with the reactor's, and `seen` borrows from the socket, whose `deregister` needs it whole. Whoever uses lion-reactor alone can break it with a clone of the `Arc<SocketRecord>`: that waiter then waits forever. For all in the socket's list, `set_waker_elsewhere` is called instead, which requires nothing |
| `deregister_io_resource` → `deregister_io_resource` | `is_registered`, and with this source | the record's driver was just compared with the reactor's, and the source's number with that in the `SocketRecordRef`; once: `SocketRecordRef` cannot be copied, and `deregister` uses it up |
| `deregister_io_resource` → `IoDriver::deregister` | the socket was registered with this driver, and is deregistered once | the driver comes from the record; the same |

### lion-executor (44 items)

| file:line | fn name | category | trusted postcondition |
|---|---|---|---|
| src/types/instant.rs:15 | `Instant::view` | view | uninterpreted spec view (`nat`) |
| src/types/instant.rs:22 | `Instant::now` | raw | no ensures (opaque effect) |
| src/types/instant.rs:28 | `Instant::elapsed` | raw | no ensures (opaque effect) |
| src/types/instant.rs:34 | `Instant::less_than` | raw | no ensures (opaque effect) |
| src/types/instant.rs:40 | `Instant::duration_since` | raw | no ensures (opaque effect) — saturating subtraction |
| src/types/instant.rs:48 | `From<ReactorInstant>` | raw | no ensures (opaque effect) |
| src/collections/mutex.rs:15 | `struct Mutex<K, V, P>` | view | opaque wrapper of `std::sync::Mutex`; uninterpreted `constant`, the value that the invariant `P` is about |
| src/collections/mutex.rs:25 | `struct Held` | view | opaque wrapper of `MutexGuard`: the right to unlock, once. A guard that is lost, for example in a panic, leaves the mutex locked |
| src/collections/mutex.rs:37 | `Mutex::new` | semantic | has the constant given; requires that `P` holds for the proof value put in |
| src/collections/mutex.rs:45 | `Mutex::lock` | semantic | gives out a proof value for which `P` holds, so one thread at a time has it. Does not say that a thread that waits gets the lock at some time |
| src/collections/mutex.rs:61 | `Held::unlock` | raw | no ensures; requires a proof value for which `P` holds |
| src/types/reactor.rs:9 | `struct Reactor` | view | opaque wrapper of lion-reactor `Reactor` |
| src/types/reactor.rs:16 | `Reactor::new` | raw | no ensures (opaque effect) |
| src/types/duration.rs:14 | `Duration::view` | view | uninterpreted spec view (`nat`) |
| src/types/duration.rs:21 | `Duration::zero` | raw | no ensures (opaque effect) |
| src/types/duration.rs:27 | `Duration::from_millis` | raw | no ensures (opaque effect) |
| src/types/duration.rs:33 | `Duration::from_secs` | raw | no ensures (opaque effect) |
| src/types/duration.rs:39 | `Duration::as_millis` | raw | no ensures (opaque effect) |
| src/types/duration.rs:45 | `Duration::into_reactor` | raw | no ensures (opaque effect) |
| src/types/duration.rs:53 | `From<ReactorDuration>` | raw | no ensures (opaque effect) |
| src/types/duration.rs:61 | `From<Duration> for ReactorDuration` | raw | no ensures (opaque effect) |
| src/types/task_raw.rs:44 | `struct TaskVTable` | view | the three functions that know the type of the future |
| src/types/task_raw.rs:52 | `struct FuturePerm` | view | the right to use a task's future; uninterpreted `ptr`, `vtable` and `pollable` |
| src/types/task_raw.rs:75 | `allocate` | semantic | one allocation holding the given header fields and the future; hands out the only permissions to both |
| src/types/task_raw.rs:108 | `deallocate` | raw | no ensures; requires both permissions back |
| src/types/task_raw.rs:119 | `drop_future` | semantic | the permission is still for the same task; a panic of the destructor is returned |
| src/types/task_raw.rs:155 | `poll_future` | semantic | result is Ready or Pending; after Pending the future can be polled again, after Ready it is finished. A panic counts as Ready and is returned. Also returns `Polled`, a proof of the poll that names the task and its turn. The caller lends the owner's reference, which the count includes, so the memory stays during the call even if all wakers go. Before the poll, a worker that was woken to steal or has just stolen reads the lengths of all queues, and wakes the next one if a task waits (`crew.rs`, nothing proven) |
| src/types/task_raw.rs:193 | `struct PanicPayload` | view | opaque panic payload |
| src/types/task_raw.rs:198 | `PanicPayload::first` | raw | no ensures — picks one of two panics and leaks the other |
| src/types/task_raw.rs:219 | `count_new_ref` | semantic | the count grows by one, without overflow: aborts above `isize::MAX`, as `std::sync::Arc` does. The contract also allows a count near `usize::MAX`, where another thread could see it wrap just before the abort; reaching one takes more than `isize::MAX` threads inside this function |
| src/types/task_raw.rs:238 | `TaskRef::into_parts` | semantic | takes the fields out of a type that has a `Drop`; restates its type invariant |
| src/types/task_raw.rs:252 | `LiveTask::into_parts` | semantic | takes the fields out of a type that has a `Drop`; restates its type invariant |
| src/types/waker.rs:33 | `struct WakeCtx` | view | opaque, since Verus rejects the type cycle task -> table -> context -> queue -> task; uninterpreted `ids`: the worker's number, and which queue, log and sets are its own |
| src/types/waker.rs:51 | `WakeCtx::from_parts` | semantic | the context carries the IDs given |
| src/types/waker.rs:84 | `WakeCtx::queue` | semantic | returns the queue that the IDs name; does not unwind |
| src/types/waker.rs:95 | `WakeCtx::wake_block_on` | raw | no ensures: sets the flag for a wake of `block_on`'s own future, and ends the sleep if called on another thread |
| src/types/waker.rs:106 | `WakeCtx::take_block_on_woken` | raw | no ensures: takes that flag |
| src/types/waker.rs:113 | `WakeCtx::will_sleep` | semantic | notes the worker's thread, whose own wakes end no sleep, and raises the flag of the interrupt. The only way to the stage `AboutToSleep`, with nothing looked at yet |
| src/types/waker.rs:131 | `WakeCtx::block_on_woken_before_sleep` | semantic | `take_block_on_woken`; the sleep token gets what it returns. If the worker has nothing to do, it also enters the list of sleepers of its runtime (`crew.rs`), of which nothing is promised or proven. A mistake there costs up to 100 ms per task, or a CPU |
| src/types/waker.rs:152 | `WakeCtx::awake` | raw | no ensures: lowers the flag of the interrupt. Requires that the worker will not wait before it raises the flag again. Also takes the worker out of the list of sleepers (`crew.rs`, nothing proven; a mistake costs up to 100 ms per task, or a CPU) |
| src/types/waker.rs:166 | `WakeCtx::tell` | semantic | ends the sleep of the worker, unless this is its thread. Takes the proof that a task joined, and hands out one (`Told`) that the worker was told of it. After that, if the worker is busy, it also wakes a sleeping one, which may steal the task (`crew.rs`), if more tasks wait than `wake_limit`; only for this it takes their number. `Told` says nothing of this, and nothing of it is proven. A mistake costs up to 100 ms per task, or a CPU |
| src/executor/ext.rs:50 | `Executor::continue_panic` | semantic | does not return: continues a panic caught in a future. Requires `Executor::inv`, since whoever catches the panic may go on using the runtime |
| src/executor/ext.rs:62 | `Executor::flush_dropped_timers` | raw | ensures only that nothing but the reactor changes — takes the timers that other threads gave back, with a log entry for each, and the last dropped one, which is in the log already, out of the wheel, and drops their wakers, which may run any code. No proof covers that those given back are of this reactor (§2) |
| src/executor/ext.rs:73 | `Executor::park_raw` | semantic | the reactor's park, once: up to 100 ms if `wait`, else not at all. Requires the stage for that, and ensures that it needs a new look to wait again. Takes only the reactor and the sleep token, no executor access; wakers called there may add tasks to the queue. Verified code logs the park |

There is no axiom.

Plain Rust that Verus does not check (`src/types/{task_raw,waker}.rs`, `src/tls.rs`,
`src/lib.rs`):

- `Drop` for `TaskRef` and `LiveTask`: Verus lets no `drop` open an invariant, so each calls a
  verified function with the token of the value that is going away.
- `Drop` for `Runtime` calls `Executor::shut_down`, trusting that `Executor::inv` holds, as it
  does between any two steps and whenever a waker's panic leaves the executor. An executor
  dropped without it would leak its tasks.
- `unsafe impl Send` for `TaskRef` and `LiveTask`, and `Send` and `Sync` for `WokenQueue`. The
  future of a task belongs to the owner thread, and the plain cells of the queue to whoever has the lock;
  verified code reaches them only with a proof of that. Plain Rust would not be asked for the proof, so `WakeCtx` and the
  queue are private to the crate, and its unverified code must not call the queue's methods.
- The `RawWaker` vtable and `CURRENT_TASK`: a data pointer stands for one `TaskRef`.
- The vtable functions behind the leaves above, and `block_on`.
- `src/workers.rs`: which worker gets a new task or socket. Also that the worker with number i gets the interrupt of its own reactor: `Workers::start`, `StartingWorker` and, though Verus reads it, `Seat::for_all` in `src/types/table.rs`. With a wrong one, wakes wait for up to 100 ms. `lion/tests/wakes_end_sleeps.rs` tests it.
- A waker that outlives its runtime keeps the table of all workers, and with it one open file per worker: the interrupt of its reactor. They close when the last such waker is dropped.
- `src/crew.rs`: which workers sleep, and whom to wake for a task of a busy one. It has only numbers of workers, two numbers and interrupts: no queue, task or token.
- `src/local_set.rs`: `LocalSet`.
- `src/stand_in.rs`: `Handle::block_on`, and the further workers for it and for `Handle::spawn` in `block_in_place`.
- `src/lib.rs`: `block_on_beside`, the `block_on` of a runtime of several threads.
- `src/current.rs`: which runtime is the current one, also of `Handle::current`. It shares each reactor of the thread through an
  `Rc<RefCell<..>>`. A waker that is not Lion's own and uses a timer or socket inside a park panics.
- `src/handle.rs` and `src/blocking.rs`: spawning and blocking tasks.
- `src/types/join_handle.rs`: results of tasks. The future of each spawned task is wrapped in a `Joined`, which
  catches panics and gives output, panic or cancellation to the `JoinHandle`. For the proofs, an aborted or
  panicked task is one whose poll returned `Ready`. Trusted there: `AbortHandle` may go to any thread, since it
  cannot reach the output (`unsafe impl Send` and `Sync`). That an abort gets the task polled again rests on its
  wake, as for any other wake. Also trusted: `abort` wakes only a task that has started, as the queue must not get
  a wake for a new one. The tests are `lion-utility/tests/{join,panic_abort}.rs`.
- `waker_of` in `src/types/waker.rs`: makes the waker with which an abort wakes its task. The waker takes over the reference given.

### lion-timer-wheel (6 items)

| file:line | fn name | category | trusted postcondition |
|---|---|---|---|
| src/timer.rs:119 | `numbers_static` | semantic | a reference to the static counter that gives each wheel its number; its ghost constant is `numbers()`. Only because a spec cannot name a static. What the counter guarantees is proven with vstd's atomics |
| src/wheel.rs:31 | `struct ExWaker` | view | tells Verus that `std::task::Waker` exists; opaque |
| src/wheel.rs:3673 | `TimerWheel::slot_push` | semantic | requires `level_counts_wf()` and a count below `u64::MAX`; exactly slot `[level][slot]` gains the entry at the end; all other slots/fields unchanged; structural_wf preserved; `level_counts[level]` exactly +1, other levels unchanged |
| src/wheel.rs:3707 | `TimerWheel::slot_swap_remove` | semantic | requires `level_counts_wf()`; returns element at `idx`; slot shrinks by 1 with swap-remove semantics; all other state unchanged; `level_counts[level]` exactly −1 |
| src/wheel.rs:3754 | `TimerWheel::slot_drain` | semantic | requires `level_counts_wf()`; returns exactly the old slot contents; slot becomes empty; all other state unchanged; `level_counts[level]` exactly −len |
| src/helpers.rs:5 | `wrapping_sub_u64` | semantic | if `a >= b` then result equals `a - b` (wrapping case unconstrained) |

Everything about a timer's place, deadline and waker is verified (`timers_wf`): each entry has
the deadline, timer and waker that it was inserted with, and each timer's cell says where its
entry is. The cells are vstd's `PCell`s; the wheel holds their permissions. A timer carries the
number of its wheel, and vstd's ghost maps prove that a timer with this wheel's number has its
permission here.

### lion-slab (4 items)

| file:line | fn name | category | trusted postcondition |
|---|---|---|---|
| src/slab.rs:56 | `Slab::grow_front` | semantic | requires at most `usize::MAX` slots afterwards; offset becomes `key`; None slots prepended; existing slots shifted intact |
| src/slab.rs:78 | `Slab::ensure_slot` | semantic | requires `rel < usize::MAX`; index `rel` in bounds; existing slots preserved; appended slots None |
| src/slab.rs:98 | `Slab::set_slot` | semantic | `inner@` becomes `old.update(rel, Some(value))` |
| src/slab.rs:235 | `Slab::take_at` | semantic | returns old slot value; slot becomes None; all else unchanged |

Also note `Slab::get_mut` (`src/slab.rs:219`) — `#[verifier::external]`, but now
SAFE code: a bounds-checked body mirroring the verified `get` (no unsafe anywhere
in the crate). It stays external only because Verus cannot express `&mut` returns,
so its behavior is still invisible to verification.

### lion-utility (14 items)

| file:line | fn name | category | trusted postcondition |
|---|---|---|---|
| src/sync/guarded.rs:25 | `struct Lock` | view | `std::sync::Mutex` with an invariant; vstd has none |
| src/sync/guarded.rs:35 | `Lock::new` | semantic | requires the invariant |
| src/sync/guarded.rs:46 | `Lock::with` | semantic | runs a closure on the contents, which satisfy the invariant; Verus checks that the closure keeps it, and changes the contents only as `Invariant::may_become` allows. Also says that the contents have changed so at some time (`has_changed`, uninterpreted). Trusted: the closure runs none of the user's code (a waker's `clone`, `drop` and `wake` are), which may take the lock again or panic; and it does not take the same lock again itself, which Verus does not notice. `tests/waker_code.rs` tests it |
| src/sync/guarded.rs:69 | `struct Data` | view | a mutex's data. Not a `PCell`: then an `Arc<Mutex<[u8; 3]>>` would not turn into an `Arc<Mutex<[u8]>>` |
| src/sync/guarded.rs:74 | `Data::new` | semantic | belongs to the semaphore that it is told |
| src/sync/guarded.rs:90 | `Data::whole` | semantic | a pointer to the data, of the same semaphore |
| src/sync/guarded.rs:108 | `struct Part` | view | a raw pointer to a part of a `Data`. Trusted: whoever has it keeps the mutex alive and in its place |
| src/sync/guarded.rs:116 | `Part::get` | raw | no ensures; requires the only permit of the part's semaphore |
| src/sync/guarded.rs:125 | `Part::get_mut` | semantic | the same, borrowed exclusively; leaves the permit as it is |
| src/sync/guarded.rs:138 | `Part::narrow` | semantic | what the user's closure finds in the part belongs to the same semaphore. vstd has no permission for it |
| src/sync/queue.rs:235 | `clone_waker` | raw | no ensures |
| src/sync/queue.rs:242 | `will_wake` | raw | no ensures; compares pointers, runs none of the user's code |
| src/sync/queue.rs:737 | `Wakers::wake` | semantic | calls each of the wakers, and gives a `Called` that says so. If one panics, it calls the rest before the panic goes on, which `tests/waker_panics.rs` tests |
| src/sync/semaphore.rs:628 | `Semaphore::is_same` | semantic | references to one address are to the same semaphore |

Beyond these, `unsafe impl Send` and `Sync` for `Data` and `Part`. That does not make the rest
trust-free: most of the crate is whole-module trusted glue. See the
dedicated "lion-utility (glue layer)" section under §4 below.

### lion-user-program (12 items)

The trial, no part of Lion, so not in the tally above: 5 semantic, 2 raw, 5 view. There is no axiom.

| file:line | fn name | category | trusted postcondition |
|---|---|---|---|
| src/layer.rs:15 | `struct TaskLog` | view | the ghost log of one task; uninterpreted `entries`, `promise` and `id` |
| src/layer.rs:32 | `TaskLog::add` | semantic | the log gains this one event of the program. A proof function: it does nothing at run time |
| src/layer.rs:41 | `struct NotSpawned` | view | the right to spawn one task; uninterpreted `id` |
| src/layer.rs:48 | `new_task` | semantic | an empty log with the promise given, and the right with the same ID. That no other log has this ID is not said |
| src/layer.rs:56 | `struct Handle` | view | holds a `lion::JoinHandle` |
| src/layer.rs:62 | `spawn` | raw | no ensures. Requires that the future, once it ends, gives back the log of this right, with what it promised |
| src/layer.rs:71 | `struct Sender` | view | `oneshot::Sender`; uninterpreted `channel` |
| src/layer.rs:75 | `struct Receiver` | view | `oneshot::Receiver`; uninterpreted `channel` |
| src/layer.rs:83 | `Sender::send` | semantic | the log gains one entry: sent, or the receiver was gone |
| src/layer.rs:96 | `Receiver::receive` | semantic | the log gains "received" if a value came, else nothing. Requires that the task promised to wait only for channels such as this one |
| src/layer.rs:107 | `channel` | semantic | both ends have the same ID. That no other channel has it is not said |
| src/program.rs:86 | `show` | raw | no ensures; prints |

---

## 4. Per-crate trust summaries

**lion-reactor (52).** The OS boundary itself: mio epoll registration/polling
and handle creation (`mio_setup`), the raw clock read (`Instant::now` — the
monotonicity the timer proofs use is established by a verified clamp, not
trusted), `std::task::Waker` cloning/waking, plus the macro-generated ghost-log
action family (each trusted to append exactly one history event and touch
nothing else). `Reactor::new` is verified: only the mio handles are opaque. Where a socket is
shared with other threads, a mutex with an invariant is trusted; what it protects, and the
use of the freed-or-not memory of sockets, is verified (`src/io_resource.rs`).

**lion-executor (44).** The mutex of the queue, the single point where arbitrary user code runs
(`poll_future`, a free function with no executor access), the memory of
a task and its `Drop` and waker glue, and vstd's model of `VecDeque`, which the
order of the queue rides on. TID freshness, both logs and their
match with the real queue are verified, not trusted. So are the task's flags, the reference
count and the live task list (`src/types/{task,task_state,queue_state,queues}.rs`).

**lion-timer-wheel (6).** A trusted framing layer over `Vec` slot mutations —
each ensures pins the exact single-slot effect plus the exact `level_counts`
delta. The min-scan and emptiness checks on top are verified against these
leaves.

**lion-slab (4).** Four private leaf operations with exact effect-on-view specs; all
public Slab API on top is verified. Plus the `#[verifier::external]` `get_mut` noted
above.

### lion-utility (glue layer)

Except for the semaphore and the mutex, lion-utility's trust is
structured differently from the other crates. Each utility is a VERIFIED KERNEL (a
pure Verus state machine; ~2,700 verified lines total) plus WHOLE-MODULE TRUSTED
GLUE (~2,200 lines): every glue file carries
`#![cfg_attr(verus_keep_ghost, verus::trusted)]` and nothing in it is
checked, also not the `verus!{}` part of `sync/notify.rs`. Consequently the kernels' `requires`
clauses (e.g. `signal_step`'s `permit < u64::MAX`, `ChannelKernel::fill`'s
`reserved > 0`) are upheld by convention at glue call sites, not checked statically
or at runtime; regression tests (`tests/cancel.rs`, `tests/decisions.rs`, 24 tests
total) guard the conventions the verifier cannot.

| utility | verified kernel (lines) | trusted glue (lines) |
|---|---|---|
| waiter (shared) | 908 (kernel+coupling+proof+liveness) | — (only for `Single`, the one receiver or sender of a channel) |
| queue (shared) | ~600 | ~45 (`Single`) |
| oneshot | 119 | ~210 |
| mpsc | 169 | ~720 |
| broadcast | 97 | ~360 |
| watch | 69 | ~310 |
| semaphore | 381 + ~540 | ~190 (passes calls on) |
| mutex | ~190 | ~139 + 160 (`guarded.rs`, listed in §3) |
| notify | reuses queue (0 own) | ~170 |
| sleep | 505 | 86 |
| timeout | 34 | 60 |
| interval | 57 | 63 |
| tcp | 398 | ~200 and ~1000 shared by all sockets (`io.rs`, `hand_over.rs`, `waiters.rs`, `stream.rs`, `options.rs`) |
| udp | reuses tcp's IoKernel (0 own) | ~240 (`udp.rs`, `datagram.rs`) |
| fs + task + addr | none (unverified) | ~212 |

**What the kernels prove (machine-checked):** the waiter queue/permit coupling of `WaiterKernel`,
which only the channels' `Single` uses
(`queue_view(queue) == waiters(log)`, `permit == init + available_permits(log)` —
no phantom/lost waiters, a signal wakes the true FIFO head, exact permit
accounting, and a verified cancellation step `remove_step` +
`CancelWaker` event); channel FIFO with no holes / no loss / no duplication /
capacity bounds; a semaphore's permits, free and held, add up to its total; and decision correctness (tcp's `Arm ⟺ would-block`, timeout's
`Pending ⟺ both sub-futures pending`, broadcast's `Lagged ⟺ cursor < oldest`,
interval's `deadline == first + fires×period`).

**The semaphore and the mutex** are verified beyond a kernel. A permit is a token that code cannot
copy (`Grant`), also while it waits in the queue for a waiter to look. So each `Permit` and each
mutex guard has permits of its own semaphore, and who reaches a mutex's data has the only one.
Proven too: an `Acquire` never hands out another number of permits than the one it holds (`n`), also after waiting. After a wait that
is checked when it runs: if the number were wrong, the permits would go back and the waiter would be told
that the semaphore is closed. That this never happens is argued (the queue finds a waiter by its own ID), not proven. Proven is that an
`Acquire` keeps the ID that a poll gave it, and polls with it (`Acquire::step`).
Under the lock it is proven who is in the line after each step (`served`, `left`, `closed` and `polled` in
`sync/semaphore.rs`): a waiter that leaves takes nobody else along, a poll takes only the grant of the ID that it was
given, and all others stay until they are served or the semaphore is closed. **Each step under the lock is
proven to do with the permits what it says. The way from the lock to the caller is proven only in part, and the rest is at most tested**, see below. For the steps: the stock, which is the free permits and
those of waiters that were served but did not look yet, falls only by what a poll or `try_acquire` hands out and by what `forget_permits` takes away, and what a leaver got but did not
see goes back (`stocked`; not promised beyond 2^64 permits). Also checked: whoever is served there, or sent away, has
its waker called after the lock is released, also if another one panics. `Wakers::wake` gives a receipt
(`Called`), and `give_back`, `leave`, `send_away`, and `try_add` when it succeeds, must return one for the wakers of a step that this lock has seen.
Nothing makes a new function that serves ask for one.
Verus does not check that it is the step which served: code written to deceive could name any other step of this lock, also an
extra one of its own that does nothing. Not covered is the plain Rust that calls these functions: that a dropped `Acquire` leaves the line, and that `close`
sends all away.
Not proven: that a user ever gives a permit back, that nobody else has the ID of an `Acquire`,
and what plain Rust promises: `add_permits` needs a semaphore that may grow, so a mutex's semaphore
must not be reachable from outside (`sync/owner.rs`); `Notify` and `mpsc` call the queue unchecked.

**Everyone in the semaphore's line is handed its permits by a step under the lock**, or leaves, or the semaphore is closed (`everyone_is_served` in `sync/served.rs`). This is proven
for each endless run of moves, and Verus checks that whoever takes the semaphore's lock makes one of these moves (`State::may_become`). That
what the lock holds forms such a run is argued: it lets in one at a time. The theorem assumes four things of the program and the runtime:
- there are never 2^64 permits;
- from some time on nobody calls `forget_permits`. Permits that a user holds may be forgotten, if the next point still holds;
- as long as the waiter waits, some day at least one permit comes back or is added, or the first in line leaves. This fails if the first asks for more
  permits than there will ever be: then all behind it wait until it leaves;
- once the waiter was served, it polls again some day with its own ID, or leaves. This takes that its waker reaches its task, that the runtime
  runs it, and that a dropped `Acquire` leaves the line. An `Acquire` that is kept but never polled holds its permits for ever, so for those
  behind it the third point can fail.

Three points of it are argued, not proven:
- the lock lets in one at a time, so each finds what the last one left, and what the lock holds forms a run;
- no two waiters have the same ID. Under the lock it is proven that the IDs in the line are distinct, and that no two steps give the same ID, also
  after the one that had it is gone (`ids_are_given_once`). Not proven is that only one `Acquire` holds what a step gave;
- a dropped `Acquire` leaves the line: its `Drop` is plain Rust.

`Lock::with` asks two things of whoever calls it: that the closure keeps the invariant, and that it makes one of the moves. Verus checks
this for each caller there is: 10 calls, all in `sync/semaphore.rs` inside `verus!`, none in a function that Verus skips. The lock is
private to that file. Plain Rust in the same file could call `with` unchecked; none does. That the closure runs none of the user's code is asked too, but
not checked (§3).

**Not promised, and Verus accepts code that breaks it:**
- How a new semaphore starts. `Semaphore::new`, `const_new` and a mutex's semaphore say only what the most permits are (`limit`), not that the
  semaphore is open, that it has the `n` free permits asked for, that its line is empty, or that no ID is used yet. A mutex that is born closed would verify, and so would a semaphore with one ID left, where the
  second wait panics. The start is not a step, so
  nothing said here of steps covers it. To promise it, the trusted `Lock::new` would have to say what the lock first holds: one more trusted line.
  How a `Queue` from `Queue::new` starts is proven: empty, without a stored permit, and with the ID 0 next.
- That a closure in `Lock::with` does not take the same lock again. If it does, the call never returns, or panics, also if all it runs is Lion's own verified code. Today no closure
  does. To check it, `with` would have to ask for a key that the closure does not have, and who may make a key would be new trust.
- What a drop at the end of a scope runs. Verus does not see that call, so it accepts a `Permit::give_back` that makes a permit and drops it, which calls
  `give_back` again without end.

Which move a function makes is what its contract says. `may_become` alone allows any, so a new function could throw away free permits, as
`forget_permits` does; today's `is_closed`, `available_permits` and `forget` promise a step that does not (`has_looked`), though not that it was the only one.

**From the semaphore's lock to the caller**, only this list, and what is said above of `Permit`, `Acquire` and the mutex guard, is claimed as proven. Treat everything else on that way, also in `sync/mutex.rs`, as at most tested. In `sync/semaphore.rs`:
- `Semaphore::try_take`: a grant is of this semaphore and has the number asked for, and a step took so many. An error means that a step refused (`has_refused`).
- `Semaphore::poll`, `poll_waiting`: the answer is one that a poll for this number and ID came to, or `try_take`. The one other case: a poll got a
  wrong number, gave it back, and the answer is `Closed` (`may_say`).
- `Semaphore::give_back`, `leave`, `try_add`, `send_away`: such a step took place, and the wakers of one such step were called. If `try_add` fails, a step changed
  neither the line nor the free permits, and found that there would be more than `MAX_PERMITS` free ones (`has_refused_to_add`). So `try_add` fails only then.
  `add_permits`, plain Rust, panics if it fails, and also if a waker that it calls panics.
- `Semaphore::forget`, `available_permits`, `is_closed`: a step changed neither the line nor the free permits (`has_looked`).
- `Acquire::new`: it holds the number and the owner that it was given, and no ID.
- `Acquire::step`: it polls with its own number and ID. What it returns is an answer that `poll` may give: a permit is `Has`, with the
  number asked for; while it waits it keeps the ID; an error is `Closed`, or the `Acquire` was done before; `None` is `UsedUp`,
  which a poll says only if the queue has given all its IDs.
- `Permit::try_new`: a permit has the number asked for. An error is that of `try_take`.
- `Permit::give_back`, which its `Drop` calls: a step gave back as many as the permit had, if that was not 0.
- `Permit::forget`: a step of its semaphore changed neither the line nor the free permits.
- `Permit::split`: the two parts have as many as the whole had before. `None` means that it had too few, and still has them all.
- `Permit::try_merge`: the permit has the sum after success, and as many as before after an error. After an error a step gave back what the other
  had, unless the error is the one for another semaphore: then nothing is proven of the other.

A contract says that a step took place, not that there was no other. So Verus accepts an `available_permits` that also forgets a permit, and a first poll that
enters the line twice; `tests/cancel.rs` and `tests/sync_breadth.rs` catch both. More would need a stronger promise from the trusted `Lock`. Verus
also does not notice a grant that is dropped, except where a contract above rules it out.

**The queue** (`sync/queue.rs`) is verified, with its search: all waiters are in one line in order of their
IDs, which are distinct; the first that waits is served (by `notify_last` the last), with what was given for its number, and its
waker is handed out; who waits stays in the line until it is served, leaves or all are sent away. The invariant
under the semaphore's lock says that nobody waits for permits that are there. In a queue from `Queue::new` the first ID is 0, each that joins the line gets the next one,
and nothing else changes which is next, so none comes twice in one queue. After 2^64 - 1 waits in one
queue there are no more IDs, and only then `park` gives no ID, and the wait panics (580 years at one per ns).
All this holds for `Notify` and `mpsc` only if they keep what the queue asks for (`requires`), for example that nobody parks while a permit is stored, and
if they never put a new queue in the place of the old one. Verus does not check this, as they are plain Rust. By reading, none of the two replaces its queue.
Not proven: that `Notify` and `mpsc`, in plain Rust, wake each waker that is handed out (the semaphore must, see
above), that the call of a waker reaches its task, and that `poll` replaces an old waker, as `Waker::will_wake` has no
specification. `tests/waker_code.rs` tests this.

Also not stated or weak: `lemma_waiter_bounded_liveness_env` concludes that a parked waiter is woken from the
assumption that it is; `PermitKernel::give_back` promises the count only if it does not overflow.

**What the glue is trusted for:** the identity binding between the real
`std::task::Waker` and the kernel's `WakerView = int` id; the call protocol (right
kernel step, right order, `requires` upheld); and the delivery loops that map woken
ids to real wakers and move the real `T` values. Note explicitly: the
reactor-mediated kernels (sleep, tcp) discharge the waker-matching invariant with
FABRICATED ghost wakers (`let ghost w: WakerView = arbitrary();`) — that both the
tick waker and the registered waker denote the real `cx.waker()` is pure trust.
The WaiterKernel is stronger here: its ids are glue-supplied and coupled to the
verified queue. But since `Queue` does without it, only `Single`, the one receiver or sender of a channel, uses it, and
that is plain Rust: nothing verified connects the kernel's log to a real waker.

**Honest chain to the composed proof** (there is NO machine-checked link — the
two sides use different vocabularies, `WakerView`/`WakeWaker` vs UID/`Woken`, and
share no statement):

1. a peer task signals (send / unlock / notify) — environmental assumption;
2. `Queue` hands out the real `Waker` of the first that waits — MACHINE-CHECKED; for the one
   receiver or sender of a channel, plain Rust (`Single`) takes it;
3. the caller calls `wake()` on it — trusted, now
   regression-tested including the cancellation paths;
4. the wake puts the task into the executor's queue — proven in lion-executor, but
   lion-liveness has it as the ASSUMPTION `somebody_wakes_in_time` (see §2 above);
5. FIFO→poll — derived in lion-liveness.

**Why the seam carries regression tests:** the liveness hazards this layer must
guard against — a cancelled waiter silently swallowing a granted permit (a mutex
held forever), or phantom permit accumulation leaving a parked sender unwakeable
with a free slot — are invisible to the verifier, since they live in the glue's
conventions rather than in the kernels. Cancellation safety (`Drop` impls on all
waiting futures backed by the verified `Queue::leave`),
mechanical consumption of every kernel decision, interval re-arming from its
verified deadline ledger, and sleep failing loud on registration failure are
therefore each pinned by the regression suites (`tests/cancel.rs`,
`tests/decisions.rs`).
