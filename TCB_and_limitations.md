# Lion — Trusted Computing Base (TCB) & Known Limitations

Every verification claim in this repository is machine-checked **modulo** the trusted
base inventoried here. This file lists, per item, exactly what is trusted and not
verified. Regenerate the raw list with:

```
grep -rn "external_body" lion-reactor/src lion-executor/src lion-timer-wheel/src lion-slab/src lion-utility/src
```

**Count**: 134 trusted `external_body` items — lion-reactor 49, lion-executor 61,
lion-timer-wheel 6, lion-slab 4, lion-utility 14. By trust kind: 43 `semantic`,
25 `ghost-log`, 40 `raw`, 26 `view` (definitions in §3). The ghost-log families
are macro-generated, so a raw grep undercounts (117 attribute lines for 134
items); the §3 tables plus the two macro-invocation lists are the authoritative
inventory. Beyond these: one made-up permission, in lion-reactor's plain Rust
(`IoResource::set_waker_elsewhere`, listed under lion-reactor in §3), three axioms and the plain-Rust glue of
the task allocation (listed under lion-executor in §3), one `#[verifier::external]` item (`lion-slab
Slab::get_mut` — safe bounds-checked code, external only because Verus cannot
express `&mut` returns), and the pinned Verus toolchain (`setup.sh`,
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
   kept minimal: each action is an empty body appending exactly one fixed-shape
   event and touching nothing else, and the whole family expands from two
   macros (`reactor_log_action!` / `executor_log_action!`) — the definitions
   occupy a tiny fraction of the code, auditing them reduces to the two macro
   bodies, and shared expansion rules out per-function shape errors. What
   remains trusted is the call protocol (each action invoked once, in order,
   around its real effect); mechanized refinement is out of scope.
2. **mio / OS boundary** — `poll_events_action` (poll effects; tokens returned
   faithfully, and none of a resource that was deregistered before the poll; flags reflect
   real readiness), the memory of a registration (`Registrations`),
   `register/deregister_io_source_action`,
   `Instant::now`, `Reactor::mio_setup` (handle creation, no semantic ensures).
3. **Futures of hidden type and the waker vtable** — `poll_in_place` runs user code. It gets no
   access to the executor; wakes and yields come back through the task's own waker and
   thread-local storage. The memory of a task is verified on top of `vstd::raw_ptr`: how header
   and future lie in it, that the future is polled and dropped as the type it has, not moved,
   dropped once and before the memory is freed, and that this is freed once. Trusted are the
   axioms that hide a future's type from the proofs and bring it back, and that Verus checks
   trait objects correctly. A waker's data pointer is trusted to stand for one counted
   reference, as the `RawWaker` contract demands.
4. **What arrives from other threads** — `try_recv_raw` hands over spawned tasks with NO
   claims; a task lost there remains covered by the model-side injection schedule. The wake
   queues are verified, also the one for wakes from other threads, with lion-reactor's
   trusted lock. That such a wake ends the executor's park is trusted (`WakeCtx::interrupt`).
5. **Trusted data-structure models** — vstd-style ensures on `VecDeque`
   (FIFO-as-sequence semantics that the local-queue liveness derivation rides on),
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
- **What the ticket proof covers** (task wakes): a live task that is woken or being polled
  has exactly one ticket, and one of its executor's queues must be able to show it
  (`WordInv`, `WokenInv`, `LocalQueue::no_turn`). A wake from any thread, and a yield,
  returns a proof (`WakeNoted`) that the task was queued, due to be queued after the poll
  that is running, or finished; and a task that was woken or
  yielded during its poll cannot go idle. A turn that
  ends with the task unfinished takes a proof (`Polled`) that `poll_future` ran in this very
  turn, after the step that forgets earlier wakes. A task
  leaves the live set only after its future returned `Ready` or panicked. Not covered: a wake
  that is never sent; that a wake from another thread ends the park (next point); a spawned task in the injection channel, or
  one that `LiveTasks::insert` refuses; wakes of `block_on`'s own future (a flag); which of
  the executor's queues a wake goes to; the memory ordering of the atomic state word (all its
  accesses are SeqCst, the only kind vstd has), hence also that a poll sees what a thread wrote
  before its wake. For that, the wake must write the word even if the task is woken already,
  and the start of a poll must read it; without either the proofs still pass, and a Miri test
  tried for it did not fail; whether a queue is drained in time, or at all; and that shutdown
  and the last reference free everything (tests under Miri check that). The
  model-side arrival assumptions remain.
- **A wake from another thread must end the park, and no proof covers that.** The wake pushes
  the task, then interrupts. The executor resets the interrupt, and sleeps only if there was
  none since the last reset. After the park it drains the queue if there was an interrupt or it
  slept; otherwise the interrupt of any wake it left there is still set at the next reset. If
  the interrupt came before the push, or the result of the reset were ignored, the task would
  wait until the park times out, after 100 ms, or longer if other tasks keep the executor
  busy; such changes verify. If a waker panics inside a park, `park_action` sets
  the interrupt again. Only an interrupt that finds the executor asleep makes a system call:
  the poll says so just before `epoll_wait`, and does not sleep if there was an interrupt
  since the reset. `InterruptHandleShared` has the argument.
  `lion-utility/tests/cross_thread_wakes.rs` checks it under load. Spawned tasks, and wakes of
  `block_on`'s own future, which enter no queue, rely on the same order; for spawns,
  `spawn_wakes_park.rs` checks it.
- **What the reactor proves about its storage**: a timer that fires is one that was
  registered, not before its deadline, and the waker woken is the one it was registered with.
  An event wakes the waker that was set last for its socket, and a socket's memory is not used
  after the reactor may have freed it. Not covered: a socket used or dropped outside its own
  runtime. One that is dropped there is deregistered from the OS, but its reactor's proofs do
  not hear of it, and its wakers live until that reactor polls again. One that is polled there
  stores its waker with a made-up permission (`IoResource::set_waker_elsewhere`), so the log has no
  entry for it, and that an event wakes that waker is argued there and tested
  (`lion-utility/tests/socket_threads.rs`), not proven. Nor is it proven that a socket clears its
  readiness only if no event came since it looked (`Seen::clear`, plain Rust), nor that an event between
  that look and the storing of the waker wakes it (`Seen::wake_if_event_since`, plain Rust). Such an event comes
  on another thread, or in the same poll: a waker's clone or destructor may call `Handle::block_on`,
  which parks the reactor. `lion/tests/nested_block_on_review.rs` checks that. Also
  not covered: `reactor/enter.rs`, which holds the current reactor.
- **If the OS refuses to forget a socket**, `into_std` and the like give the error, as Tokio's. A drop can
  only ignore it: it returns nothing, and a second try would fail as the first. It means that somebody
  else closed the descriptor. If a copy of it is open, the OS goes on sending events, so the memory they
  name, less than 200 bytes, stays until the reactor ends; the events have no other effect. Plain Rust;
  `lion-reactor/src/io_resource.rs` has a test.
- **What nothing proves about a `park`**: that it handles every event it polled, waits no longer
  than asked, or frees what was released. A `park` that skips its events verifies. The proofs
  say what a handled event does.
- **If a waker panics inside `park`**, the panic waits until all timers and events of that park are
  handled, as the OS does not send events twice. Of several panics, the first goes on and the
  others are leaked. Plain Rust (`types/waker.rs`); `lion-utility/tests/waker_panics.rs` checks it. A
  waker's destructor that panics there is not caught.
- **If a waker panics in a channel or lock** (`lion-utility/src/sync`), the others are woken, and a value that is being received
  is not lost: `lion-utility/tests/waker_panics.rs`. Known limits, only with wakers that are not Lion's own:
  - If a task panics while it holds a guard or an end of a channel, and dropping that wakes a waker that panics too, the
    process aborts.
  - If the *destructor* of a waker panics, a value that `mpsc` was about to give can be lost (`poll_again` in `mpsc.rs`). By reading, so can
    a place that `reserve` got, and the result of a `JoinHandle`.
  - `watch::Sender::send_replace` loses the old value if a receiver's waker panics.
- **Code that runs while the reactor is borrowed**: `park` wakes tasks, frees released sockets
  with their wakers, and flushes the last timer. The current reactor is a counted `RefCell`, so
  a waker that is not Lion's own cannot get a second `&mut Reactor` there. If it registers a
  timer or socket, it panics; a timer that it drops stays until its time.
- **Tokio's code, not verified**: `lion` re-exports `select!`, `join!`, `try_join!`, `pin!`,
  `task_local!`, `task::LocalKey`, and of `sync` `RwLock`, `OnceCell`, `SetOnce` and `Barrier`.
  They use no part of Tokio's runtime; `lion/tests/{macros,tokio_sync}.rs` run each one on Lion,
  also with wakes from another thread.
- **Sockets** (`lion-utility/src/net/io.rs`, plain Rust): all of them wait in one function, which
  calls the verified `IoKernel` under a lock. What the kernel is told about the socket is trusted.
  Registrations go by descriptor number: a type that is `OsSource` must
  give the same number each time. A registration is a value that cannot be copied and that deregistering
  uses up (`Registration` in lion-reactor), so Rust checks that it happens at most once; that the source is
  the one that was registered is compared by its number. Memory does not depend on any of this: an
  event has a number that no other resource ever gets, looked up among the resources that are still held.
  `lion::io` is Tokio's module, not verified.
- **A socket can move to another reactor, and no proof covers that.** In a runtime of several threads,
  the reactor of `block_on` is polled only during `block_on`, a worker's always is. The reactors of one such
  runtime, with those of `Handle::block_on` on it, share a `Group` (`RuntimeBuilder::group`). A socket of
  one that is no worker's moves, at most once, to the first worker of the same group that waits for it:
  `Io::move_here`, plain Rust. Sockets of other runtimes never move, as their own may outlive this one. The
  new reactor and a fresh `IoKernel` start as for a new socket, and their proofs hold for it from there. The
  old reactor's log does not hear that it left, as for a socket dropped on another thread. Argued at
  `move_here`, not proven: that no waiter is left with the old reactor. Of a second registration that
  fails, nothing remains. `lion-utility/tests/socket_move_model.py` tries all orders of the steps for two
  waiters, but not weaker memory orders; `socket_moves.rs` there and the tests in `net/io.rs` check fixed
  orders, load, and Miri.
- **A moved socket loses no reactor that would have gone on, with two exceptions.** Argued, not proven:
  workers end only after `MultiRuntime::tell_workers`. In a `StealingRuntime` they
  end only when it is dropped. Dropping it, `shutdown_timeout` and
  `shutdown_background` need the runtime for themselves, so no `block_on` of it runs then or comes later. The
  main reactor is thus polled for the last time before the first worker ends. A worker that is late ends
  after its current turn. The exceptions: a `Handle::block_on` on another thread can go on after the
  workers, and a waker that panics in a worker's park ends that worker alone. Sockets that moved there then get no
  events.
- **The runtime whose workers take tasks from each other** (`StealingRuntime`, `lion-executor/src/stealing/`,
  plain Rust): nothing of it is proven, neither that no task is lost or polled twice at once, nor any order
  or liveness. It has its own task type, queues, locks and sleep protocol; the verified executor does not run there.
  - Its sockets and timers use the same verified kernels and reactor as the other runtimes. But a task often
    waits on another thread than its reactor's, so what is said above of `set_waker_elsewhere` is there the
    usual case.
  - On x86-64, one `unsafe` call reads the CPU's cycle counter (`ticks`, with `_rdtsc`). It only chooses when a
    busy worker looks at its reactor before 128 polls are over; no timer or deadline uses it.
  - `Driver` claims to be `Send`: its reactor goes to another thread only while nothing else has its `Rc`;
    `block_on` checks that, since safe code can keep a guard.
  - Miri and the tests in `lion/tests/stealing.rs` and `stealing_edges.rs`, `everything_review.rs` check it.
- **Timers that come back from other threads** (`ReturnedTimers` in `lion-reactor/src/handle.rs`, plain Rust): a sleep
  that ends on another thread puts its timer on a list of its reactor, which deregisters it before its next park.
  Only reactors of a `StealingRuntime` have the list. That the timer is the reactor's own is checked there.
  A reactor that sleeps is not woken for it, so an idle one keeps the timer's memory a while longer.
- **`AsyncFd`**: the user's descriptor must stay open while it is registered. If it is closed but
  a duplicate lives, and another registered file gets its number, then dropping the `AsyncFd`
  deregisters the wrong file, which then gets no more events, and a move to a worker registers it. Not prevented.
  No freed memory is used: an event of a freed resource is ignored.
- **Futures that are not `Send`**: `spawn_local` puts them into `OnOwnThread`, which claims to be
  `Send` because a task's type must be. Trusted: only the runtime's thread polls and drops them.
  `spawn_local` checks its thread, a `Runtime` cannot leave its thread, and it has the only
  receiver of new tasks. `lion-utility/tests/spawn_local.rs` checks where they are dropped.
- **The task budget** (`lion-executor/src/coop.rs`, plain Rust): a turn has 1024 units.
  An operation that was ready at once costs 1, or 8 for a read, write, or the like on a socket. With
  none left, sockets, timers and `sync` say `Pending` and have the task polled again after the
  others. The utility proofs are about one operation and do not cover this; tests do.
- **Clocks** (`lion-reactor/src/clock.rs`, plain Rust): each runtime has one, which `time::pause`
  stops. When the executor would sleep, `Reactor::park` in `lion-executor/src/types/reactor.rs` then
  sets it forward to the next timer, unless a source is ready or a blocking closure runs. The
  proofs hold for any clock; the clamp keeps the time from going back. Trusted: a runtime sees only
  its own clock, so that no timer ends early. `lion/tests/paused_time.rs` tests this.
- **Files and the standard streams** (`lion-utility/src/io/`, `fs/`, plain Rust): reads and writes
  run on the blocking pool (`lion-executor/src/blocking.rs`, plain Rust), one at a time for each
  file. A write says it is done before it is; the next write or `flush` gives its error.
- **The blocking pool** (`lion-executor/src/blocking.rs`, plain Rust): nothing of it is proven. On Linux, it
  measures how long some closures wait and compute, and how much CPU time the whole process gets, which tells
  whether other programs compete for the cores. For that it has two `unsafe` calls of `libc` (`clock_gettime`,
  `getrusage`), and it reads in `/proc` which threads sleep and how long they waited for a core. This only
  decides how many threads there are. If `/proc` cannot be read, they are more than useful, not too few.
- **Signals and child processes** (`lion-utility/src/{signal,process}.rs`, plain Rust): a signal
  handler, installed by the crate `signal-hook-registry`, writes to a socket, and one thread wakes
  the listeners. The handler stays for good, so the signal's default effect stays off. A child that
  is dropped before its end is waited for after a later `SIGCHLD`, so it stays a zombie if the
  program removes that handler.
- **Known problems, not fixed yet.** All are older than the task, timer and socket proofs, and
  outside what they cover. "Shown": a run or test showed it. "Only reasoned": found by reading.
  - *Only reasoned*: the wheel's `cached_min` is never set, so each `park` scans the wheel for
    the next deadline. `park` also looks for due timers with the time from before its poll, so a
    timer that became due during the poll needs one more `park`.
- **What was reviewed**: agents other than the author reviewed lion-executor's code at
  9d834d9: its trusted functions and axiom, `Send` and `Sync`, shutdown and panics, reference
  cycles, and what the ticket proof rules out. The commits after it up to 9c0c605 are the
  fixes; nobody has reviewed those.
- **The top theorem is a bounded, filtered (□env ⇒ ◇goal) statement** (theorem statement scope): it quantifies
  over runs that maintain the environment assumptions at every state, and does not
  itself assert such runs exist from every qualifying state. Non-vacuity is
  machine-checked by concrete witness executions on all four wake paths
  (`b/bio/d/t_domain_inhabited`), conditional on mild lower bounds for the model's
  uninterpreted environment constants: every witness requires
  `get_max_queue_length >= 1`, and the timer-path witness additionally
  `get_max_timer_deadline_gap >= 3`. Since the constants are uninterpreted
  (`arbitrary()` spec bodies), no caller can discharge these bounds inside the
  development — the non-vacuity claim holds for every environment whose
  parameters clear them. The response-filter witnesses instantiate the poll
  budget at `cap ∈ {1, 2}`; the theorem itself is proven for all `cap >= 1`.
- **Drain membership is modeled, not derived** (trusted data plumbing): drain *occurrence* per tick is proven
  from executor invariants, but the constraint that a drain takes every queued task
  (fair, complete draining) is a clause of the composed transition relation. The
  TaskWake path's external-arrival assumption (`taskwake_arrival_within`)
  is likewise membership-shaped rather than direct-to-FIFO: the cross-task wake's
  arrival is fused with membership in the FIRST post-window `Drain{TaskWake}` (a
  parked arrival has no observable event of its own, so this fusion is the
  irreducible residue of the unmodeled utility kernel); the drain's *existence* is
  proven (`single_progress_has_drain_task_wake`) and Drain→FIFO→poll is derived.
- **io resource-hold assumption is currency-guarded** (assumption on correct user-code behavior): the
  environment obliges an io registration to remain registered only while some task
  is CURRENTLY awaiting its rid (io-active + waker set in the current poll cycle +
  last poll Pending — `io_rid_current_poll_awaited`; the timer side carries the
  analogous guard). Once the waiter is polled the guard turns off, so normal
  wake→poll(Ready)→drop cleanup traces are in the theorem domain. One class of
  traces remains excluded: a task externally aborted/dropped mid-await whose rid
  is deregistered while the guard is still on — task abort is unmodeled.
- **io readiness obligation is cancellation-guarded and carries its own
  bound** (assumption on the external environment; user cancellation lifts it): `io_ready_forward_here` owes an `IoEventReady`
  only if no successful io deregistration of the rid follows the last SetWaker —
  a cancelled wait (rid deregistered after the waker was set) owes no readiness,
  matching mio, so cancellation traces are in the env domain. Its poll-event bound
  is the dedicated environment constant `get_io_ready_bound` (uninterpreted),
  decoupled from the task-completion bound `cap`; the proof budget is
  chunk = K + B + C + cap + 2 with B the io bound (io wake window B + 1 rounds).

- **The model's clock is idealized to strict monotonicity** (environment
  idealization; identified by audit): the env clause
  `timestamps_strictly_increasing` demands every pair of `GetCurrentTime`
  events observe strictly increasing timestamps, while the implementation
  clock (`get_current_time_action`) is millisecond-granularity and only
  non-strictly clamped (`result >= wheel.elapsed`). A run in which two clock
  reads land in the same millisecond therefore falls outside the theorem's
  □env-filtered domain — the theorem speaks to executions at the time scale
  where each observation sees a fresh timestamp. Strictness is load-bearing
  for the timer bound (the proof counts clock reads as progress toward the
  deadline); weakening it to non-decreasing would require a replacement
  progress source (e.g. a time-advances-across-park clause) and is left as
  future work.
- **Two exec loops are exempt from termination checking** (implicit assumptions):
  `Executor::pop_injection` (lion-executor `src/executor/tick.rs`) carries
  `#[verifier::exec_allows_no_decreases_clause]` — its drain loop over the
  injection channel is not proven terminating. Termination rests on the
  injection queue being finite at each tick (the same finite-arrival modeling
  the injection schedule makes explicit); a hostile unbounded producer could
  starve the tick.
  The other is in `lion-timer-wheel/src/timer.rs::TimerPlaces::new`, which runs once per
  runtime and takes the wheel's number from a static counter by compare-and-exchange. A try
  fails if another thread takes a number at that moment, and may fail for no reason, so no
  bound on the tries can be proven. `fetch_add` has no loop but wraps, and then two wheels
  could have one number. If all 2^64 numbers were used, the loop would never end.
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
file:line is the `reactor_log_action!` / `executor_log_action!` invocation site —
the single external_body attribute lives in the macro body (reactor ext.rs:26,
executor ext.rs:32), whose ensures/frame clauses are shared verbatim by every
expansion, so auditing them all reduces to auditing the macro body once. Because
of this, `grep -rn "verifier::external_body"` is auxiliary only (117 attribute
lines stand for the 134 items); the AUTHORITATIVE inventory is these tables plus
the two macro-invocation lists. The "trusted postcondition" column summarizes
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

Tally: 134 items = 43 semantic + 25 ghost-log + 40 raw + 26 view.

A pedantic satisfiability note on the exact-effect (`semantic`) rows: ensures of
the form `count == old(count) + 1` carry no overflow-side `requires`, so at the
`u64::MAX`/`usize::MAX` boundary the trusted postcondition is unsatisfiable while
the real body would wrap or panic. Reaching that state needs ~2^64 live
registrations, so it is physically unreachable; noted here for completeness.

### lion-reactor (49 items)

| file:line | fn name | category | trusted postcondition |
|---|---|---|---|
| src/reactor/ext.rs:42 | `Reactor::park_begin_action` | ghost-log | ghost log gains exactly one `Park{result:None}`; exec fields unchanged (macro-generated) |
| src/reactor/ext.rs:49 | `Reactor::park_end_action` | ghost-log | ghost log gains `Park{result:Some}`; exec fields unchanged (macro-generated) |
| src/reactor/ext.rs:56 | `Reactor::register_io_begin_action` | ghost-log | ghost log gains `RegisterIoResource{result:None}`; exec fields unchanged (macro-generated) |
| src/reactor/ext.rs:63 | `Reactor::register_io_end_action` | ghost-log | ghost log gains `RegisterIoResource{result:Some}`; exec fields unchanged (macro-generated) |
| src/reactor/ext.rs:70 | `Reactor::deregister_io_begin_action` | ghost-log | ghost log gains `DeregisterIoResource{result:None}`; exec fields unchanged (macro-generated) |
| src/reactor/ext.rs:77 | `Reactor::deregister_io_end_action` | ghost-log | ghost log gains `DeregisterIoResource{result:Some}`; exec fields unchanged (macro-generated) |
| src/reactor/ext.rs:84 | `Reactor::set_waker_begin_action` | ghost-log | ghost log gains `SetWaker{result:None}` recording rid/interest/waker; exec fields unchanged (macro-generated) |
| src/reactor/ext.rs:91 | `Reactor::set_waker_end_action` | ghost-log | ghost log gains `SetWaker{result:Ok(())}`; exec fields unchanged (macro-generated) |
| src/reactor/ext.rs:99 | `Reactor::register_timer_begin_action` | ghost-log | ghost log gains `RegisterTimer{result:None}`; exec fields unchanged (macro-generated) |
| src/reactor/ext.rs:107 | `Reactor::register_timer_end_action` | ghost-log | ghost log gains `RegisterTimer{result:Some}`; exec fields unchanged (macro-generated) |
| src/reactor/ext.rs:115 | `Reactor::deregister_timer_begin_action` | ghost-log | ghost log gains `DeregisterTimer{result:true}`; exec fields unchanged (macro-generated) |
| src/reactor/ext.rs:126 | `Reactor::log_get_current_time_action` | ghost-log | ghost log gains `GetCurrentTime{t@}`; exec fields unchanged (macro-generated; clock monotonicity is PROVEN in the verified wrapper `get_current_time_action`, which clamps the raw reading to `wheel.elapsed`) |
| src/reactor/ext.rs:136 | `Reactor::register_io_source_action` | ghost-log | log gains matching `Outbound::RegisterIoResource{result}`; source/fields unchanged. On success `registrations` gains the resource and its source under its ID (real effect: `IoDriver::register`, i.e. mio `registry.register` with a token that is used only once, by which the driver keeps an `Arc` of the resource) |
| src/reactor/ext.rs:170 | `Reactor::deregister_io_source_action` | ghost-log | requires that this resource is registered with this source. Log gains matching `Outbound::DeregisterIoResource{result}`; source/fields unchanged; `registrations.sources` loses it (real effect: mio `registry.deregister`; the reference goes to the list for `free_released`) |
| src/reactor/ext.rs:195 | `Reactor::poll_events_action` | ghost-log | log gains `Outbound::PollEvents` whose logged count equals the returned event vec length; fields unchanged; each event is for a resource that is not freed. Residual trust: the OS returns the tokens it was given, not after a successful deregister, and its flags match real readiness. `types/source.rs::OsSource` is a safe trait: a source with a wrong descriptor can lose events or give another resource's, but reaches no freed memory |
| src/reactor/ext.rs:224 | `Reactor::io_event_ready_action` | ghost-log | ghost log gains `IoEventReady{event@}`; exec fields unchanged |
| src/reactor/ext.rs:243 | `Reactor::publish_cached_now` | raw | no ensures — writes the park-cycle clock observation into the trusted handle layer's thread-local cache (`handle.rs CACHED_NOW`), entirely outside verified state; a stale value can only delay a completion decision |
| src/reactor/ext.rs:279 | `Reactor::wake_task_action` | ghost-log | log gains `WakeTask{waker@, source_rid@}`; fields unchanged (real effect: `wake`) |
| src/io_driver.rs:23 | `struct IoDriver` | view | opaque: the mio registry, and the resources that the OS knows or that were released. When the reactor goes, whoever waits for one of them is woken, and gets an error (trusted; `IoResource::abandon`) |
| src/io_driver.rs:33 | `struct IoResourcePtr` | view | the resource of an event, a counted reference: looked up by the number that the OS returned |
| src/io_driver.rs:42 | `struct Registrations` | view | opaque: the epoll instance, its events, and the shared `IoDriver`. Its two maps, `resources` (not freed) and `sources` (to be deregistered), are uninterpreted, so only the leaves here say anything of them |
| src/io_driver.rs:64 | `Registrations::get` | semantic | a reference to the resource of an event that is not freed. The event has a counted reference to it, so it is safe whatever the maps say |
| src/io_driver.rs:75 | `Registrations::free_released` | semantic | `resources` keeps its entries or loses some, and nothing is said of which. The list is also filled by sockets dropped on other threads, which cannot reach the reactor's proofs, so the proofs cannot know what is on it. The claim is as weak as it can be: afterwards no resource can be read unless a later poll reports it |
| src/io_driver.rs:86 | `Registrations::new` | semantic | nothing is registered. Creates the OS handles (mio Poll / Events / Waker); all other empty-state invariants are PROVEN in verified `Reactor::new` |
| src/io_driver.rs:100 | `Registrations::driver` | raw | no ensures |
| src/lock.rs:71 | `struct Lock` | view | `std::sync::Mutex` with an invariant. vstd has no mutex; its `RwLock` spins and never drops what is in it, which would leak wakers. A `PCell` does not do: a socket may be used or dropped on another thread |
| src/lock.rs:76 | `struct Locked` | view | opaque guard |
| src/lock.rs:83 | `Lock::new` | semantic | requires the invariant |
| src/lock.rs:92 | `Lock::lock` | semantic | the guard is for this lock. A panic with the lock held leaves the contents whole |
| src/lock.rs:104 | `Locked::contents` | semantic | what the mutex holds is what `Lock::new` put there: the cell and the permission for it, inside a vstd `LocalInvariant`. That the contents change only in place and are whole again afterwards is verified on top of this (`open`) |
| src/lock.rs:114 | `Locked::get` | semantic | a shared reference to the contents, which satisfy the invariant. A vstd invariant lends nothing beyond the block that opens it, and no panic may happen in the block, as it may when a waker is cloned |
| src/types/waker.rs:27 | `Waker::clone` | semantic | clone views equal to original (`result@ == self@`) |
| src/types/waker.rs:86 | `resume_waker_panic` | raw | no ensures — at the end of a park, continues the first panic of a waker in it |
| src/reactor/timer.rs:564 | `Reactor::next_deadline` | raw | no ensures (opaque effect) — reads wheel's next deadline |
| src/reactor/timer.rs:573 | `Reactor::flush_pending_deregister` | raw | no ensures (state havoced) — deregisters the timer that was deferred, if it is still in the wheel. A call site of `deregister_timer`, see below |
| src/types/source.rs:8 | `struct Source` | view | opaque wrapper of `&mut dyn mio::event::Source` |
| src/types/source.rs:17 | `Source::view` | view | uninterpreted spec view onto `SourceView` |
| src/types/interrupt_handle.rs:72 | `struct InterruptHandle` | view | opaque wrapper (Arc + AtomicU8 + mio::Waker) |
| src/types/interrupt_handle.rs:80 | `InterruptHandle::view` | view | uninterpreted spec view (`int`) |
| src/types/interrupt_handle.rs:87 | `InterruptHandle::clone` | raw | no ensures (opaque effect) |
| src/types/interrupt_handle.rs:96 | `InterruptHandle::wake` | raw | no ensures (opaque effect) — notes the interrupt, and writes to mio's eventfd if the poll sleeps or is about to |
| src/types/interrupt_handle.rs:101 | `InterruptHandle::reset` | raw | no ensures (opaque effect) — clears the interrupt, returns whether there was one |
| src/types/io_result.rs:6 | `struct IoError` | view | opaque wrapper of `std::io::Error` |
| src/types/io_result.rs:14 | `IoError::view` | view | uninterpreted spec view (`int`) |
| src/types/io_result.rs:48 | `IoError::resource_id_overflow` | raw | no ensures (opaque effect) |
| src/types/time.rs:69 | `Instant::now` | raw | no ensures (opaque effect) — millis since process-start baseline, on the runtime's clock (`clock.rs`) |
| src/types/time.rs:74 | `Instant::elapsed` | raw | no ensures (opaque effect) — saturating sub against now() |
| src/types/time.rs:84 | `Instant::add` | raw | no ensures (opaque effect) — saturating add |
| src/types/time.rs:93 | `Instant::sub` | raw | no ensures (opaque effect) — saturating sub |

Not an `external_body`, so not in the count: `IoResource::set_waker_elsewhere`
(src/io_resource.rs:327, plain Rust) calls `set_waker` with `Tracked::assume_new()`, a made-up
half of the ghost variable that ties the stored wakers to the reactor's log. It is for a socket that is
polled where its reactor is not at hand.

Plain Rust, not seen by Verus: `handle.rs`, `clock.rs`, `reactor/enter.rs`, `Instant::not_before` (rounds a
deadline up to the clock's next millisecond, so that no sleep ends early), and in `io_driver.rs` the bodies
behind the leaves above (`IoDriver::{register, deregister}`, `Registrations::{setup, poll, close}`).

**Requirements that `handle.rs` must meet itself.** Verus does not check its calls. Besides the
invariants, which every function of `Reactor` keeps:

| call | requirement | why it holds |
|---|---|---|
| `register_timer` → `renew_timer` | the timer is in the wheel under the old ID, with this deadline | `pending_deregister` only ever gets a timer that `owns` accepted, with the ID that its `Sleep` got for it; `get` just returned its entry and deadline |
| `register_timer` → `deregister_timer` | the timer is in the wheel under this ID | as above |
| `register_timer` → `register_timer` | the timer is this wheel's and not in it | it is new; or it is the pending one (`debug_assert` on `owns`), and has fired or was deregistered in the line before |
| `deregister_timer` → `deregister_timer` | the timer is in the wheel under this ID | the pending one, as above; `contains` was just checked |
| `flush_pending_deregister` → `deregister_timer` | the same | the same |
| `register_timer` → `renew_timer`, `register_timer` | the deadline is after `wheel.elapsed` | `register_timer` raises an earlier deadline to 1 ms after `wheel.elapsed` |
| `set_waker` → `set_waker` | this reactor registered the resource and has not deregistered it (`is_registered`) | the resource's driver was just compared with the reactor's; the socket owns the resource, and deregisters it through this reactor only when dropped; a move away from this reactor runs on another thread and does not change its log |
| `Registration::deregister` → `deregister_io_resource` | `is_registered`, and with this source | the resource's driver was just compared with the reactor's; once, as it uses up the `Registration`; the source's number was just compared |
| `Registration::deregister` → `IoDriver::deregister` | the resource was registered with this driver, and is deregistered once | the driver comes from the resource; the same |

### lion-executor (61 items)

| file:line | fn name | category | trusted postcondition |
|---|---|---|---|
| src/collections/vec_deque.rs:9 | `struct VecDeque<T>` | view | opaque wrapper of `std::collections::VecDeque` |
| src/collections/vec_deque.rs:18 | `VecDeque::view` | view | uninterpreted spec view as `Seq<T::V>` |
| src/collections/vec_deque.rs:25 | `VecDeque::new` | semantic | fresh deque views as the empty sequence |
| src/collections/vec_deque.rs:34 | `VecDeque::push_back` | semantic | view becomes `old@.push(value@)`; does not unwind: running out of memory aborts, and the capacity cannot overflow before that, as a compile-time check rules out types of size zero |
| src/collections/vec_deque.rs:44 | `VecDeque::push_front` | raw | no ensures (opaque effect) |
| src/collections/vec_deque.rs:50 | `VecDeque::pop_front` | semantic | FIFO pop: nonempty ⇒ returns head, view becomes tail; empty ⇒ None, unchanged; does not unwind |
| src/collections/vec_deque.rs:68 | `VecDeque::pop_back` | raw | no ensures (opaque effect) |
| src/collections/vec_deque.rs:74 | `VecDeque::is_empty` | semantic | returned bool equals `self@.len() == 0` |
| src/collections/vec_deque.rs:81 | `VecDeque::len` | semantic | returned usize equals `self@.len()`; does not unwind |
| src/collections/vec_deque.rs:90 | `VecDeque::clear` | semantic | view becomes the empty sequence |
| src/collections/vec_deque.rs:99 | `VecDeque::default` | semantic | default deque views as the empty sequence |
| src/collections/vec_deque.rs:99 | `From<VecDeque<T>> for Vec<T>` | raw | no ensures (opaque effect) |
| src/types/instant.rs:15 | `Instant::view` | view | uninterpreted spec view (`nat`) |
| src/types/instant.rs:22 | `Instant::now` | raw | no ensures (opaque effect) |
| src/types/instant.rs:28 | `Instant::elapsed` | raw | no ensures (opaque effect) |
| src/types/instant.rs:34 | `Instant::less_than` | raw | no ensures (opaque effect) |
| src/types/instant.rs:40 | `Instant::duration_since` | raw | no ensures (opaque effect) — saturating subtraction |
| src/types/instant.rs:48 | `From<ReactorInstant>` | raw | no ensures (opaque effect) |
| src/collections/mpsc_queue.rs:8 | `struct MpscSender<T>` | view | opaque wrapper of `std::sync::mpsc::Sender` |
| src/collections/mpsc_queue.rs:14 | `struct MpscReceiver<T>` | view | opaque wrapper of `std::sync::mpsc::Receiver` |
| src/types/reactor.rs:10 | `struct Reactor` | view | opaque wrapper of lion-reactor `Reactor` |
| src/types/reactor.rs:16 | `Reactor::new` | raw | no ensures (opaque effect) |
| src/types/duration.rs:14 | `Duration::view` | view | uninterpreted spec view (`nat`) |
| src/types/duration.rs:21 | `Duration::zero` | raw | no ensures (opaque effect) |
| src/types/duration.rs:27 | `Duration::from_millis` | raw | no ensures (opaque effect) |
| src/types/duration.rs:33 | `Duration::from_secs` | raw | no ensures (opaque effect) |
| src/types/duration.rs:39 | `Duration::as_millis` | raw | no ensures (opaque effect) |
| src/types/duration.rs:45 | `Duration::into_reactor` | raw | no ensures (opaque effect) |
| src/types/duration.rs:53 | `From<ReactorDuration>` | raw | no ensures (opaque effect) |
| src/types/duration.rs:61 | `From<Duration> for ReactorDuration` | raw | no ensures (opaque effect) |
| src/types/task_raw.rs:130 | `struct FuturePerm` | view | a task's memory without the header, with the type of the future hidden |
| src/types/task_raw.rs:84 | `poll_in_place` | semantic | polls a future of a known type; needs the permission that it is there, and leaves it. Result is Ready or Pending; a panic counts as Ready and is returned |
| src/types/task_raw.rs:103 | `drop_in_place` | semantic | the future is gone, also if its destructor panicked; the panic is returned |
| src/types/task_raw.rs:194 | `struct PanicPayload` | view | opaque panic payload |
| src/types/task_raw.rs:199 | `PanicPayload::first` | raw | no ensures — picks one of two panics and leaks the other |
| src/executor/ext.rs:158 | `Executor::continue_panic` | semantic | does not return: continues a panic caught in a future. Requires `Executor::inv`, since whoever catches the panic may go on using the runtime |
| src/types/task_raw.rs:220 | `count_new_ref` | semantic | the count grows by one, without overflow: aborts above `isize::MAX`, as `std::sync::Arc` does. The contract also allows a count near `usize::MAX`, where another thread could see it wrap just before the abort; reaching one takes more than `isize::MAX` threads inside this function |
| src/types/task_raw.rs:242 | `TaskRef::into_parts` | semantic | returns the value's own pointer and token, nothing more. Rust moves no field out of a type that has a `Drop`, not even in proofs |
| src/types/task_raw.rs:255 | `LiveTask::into_parts` | semantic | returns the value's own pointer and token, nothing more. Rust moves no field out of a type that has a `Drop`, not even in proofs |
| src/types/waker.rs:240 | `struct TaskContext` | view | the waker of the task being polled; its `Drop` restores the task that was current before |
| src/types/waker.rs:250 | `TaskContext::enter` | raw | no ensures; makes the task current |
| src/types/waker.rs:263 | `TaskContext::context` | raw | no ensures; the `Context` for the poll |
| src/types/waker.rs:81 | `struct WakeCtx` | view | opaque, since Verus rejects the type cycle task -> context -> queue -> task; uninterpreted `ids`: the executor's thread and which queues and sets are its own |
| src/types/waker.rs:176 | `WakeCtx::is_here` | semantic | true exactly on that thread, with vstd's `IsThread` token; like `vstd::thread::thread_id`, with the ID cached |
| src/types/waker.rs:99 | `WakeCtx::from_parts` | semantic | keeps the queues and IDs it is given; the caller must be on the thread that the IDs name |
| src/types/waker.rs:152 | `WakeCtx::queue` | semantic | returns the queue that the IDs name |
| src/types/waker.rs:163 | `WakeCtx::remote` | semantic | returns the queue for wakes from other threads that the IDs name |
| src/types/waker.rs:185 | `WakeCtx::is_same` | semantic | `Arc`s that point to the same context are equal |
| src/types/waker.rs:199 | `WakeCtx::interrupt` | raw | no ensures — ends the executor's park, or keeps the next one from sleeping |
| src/tls.rs:36 | `tls::set_block_on_woken` | raw | no ensures — sets the TLS flag for a wake of `block_on`'s own future |
| src/executor/ext.rs:39 | `Executor::tick_begin_action` | ghost-log | ghost log gains `Tick{result:None}`; local_queue and live tasks (`same_tasks`) unchanged (macro-generated) |
| src/executor/ext.rs:44 | `Executor::tick_end_action` | ghost-log | ghost log gains `Tick{result:Some(())}`; local_queue and live tasks (`same_tasks`) unchanged (macro-generated) |
| src/executor/ext.rs:51 | `Executor::log_poll_task_action` | ghost-log | ghost log gains `PollTask{task_id, task@, result}`; local_queue and live tasks (`same_tasks`) unchanged (macro-generated) |
| src/executor/ext.rs:63 | `Executor::log_pop_injection_action` | ghost-log | ghost log gains `PopInjection{task@}` recording exactly what the verified layer decided; state unchanged (macro-generated) |
| src/executor/ext.rs:72 | `Executor::log_drain_task_wake_action` | ghost-log | ghost log gains one `Drain{TaskWake, ids@}` recording exactly the ids the verified layer kept; state unchanged (macro-generated) |
| src/executor/ext.rs:80 | `Executor::log_drain_reactor_wake_action` | ghost-log | ghost log gains one `Drain{ReactorWake, ids@}`; state unchanged (macro-generated) |
| src/executor/ext.rs:88 | `Executor::log_drain_deferred_action` | ghost-log | ghost log gains one `Drain{Deferred, ids@}`; state unchanged (macro-generated) |
| src/executor/ext.rs:112 | `Executor::try_recv_raw` | raw | no ensures — plain mpsc `try_recv`, no executor access, no claims about what comes out; that an accepted task is not live already is proven |
| src/executor/ext.rs:168 | `Executor::park_action` | ghost-log | log gains `Park`; local_queue and live tasks (`same_tasks`) unchanged (real effect: reactor flush + park; a panic there sets the interrupt again) |
| src/executor/ext.rs:187 | `Executor::reset_interrupt_action` | raw | no ensures (opaque effect) — resets the park interrupt, returns whether there was one |
| src/executor/ext.rs:193 | `Executor::take_block_on_woken_action` | raw | no ensures (opaque effect) — takes the TLS flag for a wake of `block_on`'s own future |

Three axioms about `FuturePerm` (`src/types/task_raw.rs`), which holds the permissions for a future
of a type that its holder does not know. `erase` makes one from the `FutureMemory<F>` of a known
type `F`; `into_typed` and `typed` turn it back, wholly or for as long as it is borrowed, given
the proof that it is for `F`. They say what stage the future is in and where it is, but nothing of its
value: if they did, for every type, they would be contradictory. `F` must be `Send` and
`'static`, as the hidden permission may go to another thread and no longer shows a lifetime.

What Verus itself is now trusted for: the operations on a future are called through
`&'static dyn FutureOps`. That such a call reaches an implementation that was verified against the
trait's contract, for the very type that the proofs name, rests on Verus's support for trait
objects. It is newer and less used than the rest of Verus that Lion needs. Verus restricts it
to rule out known contradictions, such as a trait whose contract depends on its own trait
object. Before, the same claim rested on three function pointers that nothing checked.

Also `std::process::abort` is assumed not to return.

No axiom relates a task to its address. The proofs name a task by the ID of its state machine
(`TaskKey`). Plain code compares a waker's data pointer with the current task's, which is alive then,
and shows addresses as task IDs (`join_handle.rs`).

Plain Rust that Verus does not check (`src/types/{task_raw,waker}.rs`, `src/tls.rs`,
`src/lib.rs`):

- `Drop` for `TaskRef` and `LiveTask`: Verus lets no `drop` open an invariant, so each calls a
  verified function with the token of the value that is going away.
- `Drop` for `Runtime` calls `Executor::shut_down`, trusting that `Executor::inv` holds, as it
  does between any two steps and whenever a future's panic leaves the executor. An executor
  dropped without it would leak its tasks.
- `unsafe impl Send` for `TaskRef` and `LiveTask`, and `Send` and `Sync` for `WokenQueue`. The
  plain cells in them belong to the owner thread; verified code reaches them only with a
  proof of being on it. Plain Rust would not be asked for the proof, so `WakeCtx` and the
  queues are private to the crate, and its unverified code must not call the queues' methods.
  Also `Send` and `Sync` for `SharedQueue`. Of its two deques, other threads use one with the
  lock held, and the owner thread the other; that is verified, because the lock holds the
  permission of the first and `OwnerThreadOnly` that of the second.
- The `RawWaker` vtable and `CURRENT_TASK`: a data pointer stands for one `TaskRef`.
- `block_on`.

### lion-timer-wheel (6 items)

| file:line | fn name | category | trusted postcondition |
|---|---|---|---|
| src/timer.rs:104 | `numbers_static` | semantic | a reference to the static counter that gives each wheel its number; its ghost constant is `numbers()`. Only because a spec cannot name a static. What the counter guarantees is proven with vstd's atomics |
| src/wheel.rs:32 | `struct ExWaker` | view | tells Verus that `std::task::Waker` exists; opaque |
| src/wheel.rs:3530 | `TimerWheel::slot_push` | semantic | exactly slot `[level][slot]` gains the entry at the end; all other slots/fields unchanged; structural_wf preserved; `level_counts[level]` exactly +1, other levels unchanged |
| src/wheel.rs:3562 | `TimerWheel::slot_swap_remove` | semantic | returns element at `idx`; slot shrinks by 1 with swap-remove semantics; all other state unchanged; `level_counts[level]` exactly −1 |
| src/wheel.rs:3608 | `TimerWheel::slot_drain` | semantic | returns exactly the old slot contents; slot becomes empty; all other state unchanged; `level_counts[level]` exactly −len |
| src/helpers.rs:5 | `wrapping_sub_u64` | semantic | if `a >= b` then result equals `a - b` (wrapping case unconstrained) |

Everything about a timer's place, deadline and waker is verified (`timers_wf`): each entry has
the deadline, timer and waker that it was inserted with, and each timer's cell says where its
entry is. The cells are vstd's `PCell`s; the wheel holds their permissions. A timer carries the
number of its wheel, and vstd's ghost maps prove that a timer with this wheel's number has its
permission here.

### lion-slab (4 items)

| file:line | fn name | category | trusted postcondition |
|---|---|---|---|
| src/slab.rs:56 | `Slab::grow_front` | semantic | offset becomes `key`; None slots prepended; existing slots shifted intact |
| src/slab.rs:76 | `Slab::ensure_slot` | semantic | index `rel` in bounds; existing slots preserved; appended slots None |
| src/slab.rs:95 | `Slab::set_slot` | semantic | `inner@` becomes `old.update(rel, Some(value))` |
| src/slab.rs:229 | `Slab::take_at` | semantic | returns old slot value; slot becomes None; all else unchanged |

Also note `Slab::get_mut` (`src/slab.rs:213`) — `#[verifier::external]`, but now
SAFE code: a bounds-checked body mirroring the verified `get` (no unsafe anywhere
in the crate). It stays external only because Verus cannot express `&mut` returns,
so its behavior is still invisible to verification.

### lion-utility (14 items)

| file:line | fn name | category | trusted postcondition |
|---|---|---|---|
| src/sync/guarded.rs:22 | `struct Lock` | view | `std::sync::Mutex` with an invariant; vstd has none |
| src/sync/guarded.rs:32 | `Lock::new` | semantic | requires the invariant |
| src/sync/guarded.rs:42 | `Lock::with` | semantic | runs a closure on the contents, which satisfy the invariant; Verus checks that the closure keeps it. Also says that the contents have changed so at some time (`has_changed`, uninterpreted). Trusted: the closure runs none of the user's code (a waker's `clone`, `drop` and `wake` are), which may take the lock again or panic. `tests/waker_code.rs` tests it |
| src/sync/guarded.rs:65 | `struct Data` | view | a mutex's data. Not a `PCell`: then an `Arc<Mutex<[u8; 3]>>` would not turn into an `Arc<Mutex<[u8]>>` |
| src/sync/guarded.rs:70 | `Data::new` | semantic | belongs to the semaphore that it is told |
| src/sync/guarded.rs:86 | `Data::whole` | semantic | a pointer to the data, of the same semaphore |
| src/sync/guarded.rs:104 | `struct Part` | view | a raw pointer to a part of a `Data`. Trusted: whoever has it keeps the mutex alive and in its place |
| src/sync/guarded.rs:112 | `Part::get` | raw | no ensures; requires the only permit of the part's semaphore |
| src/sync/guarded.rs:121 | `Part::get_mut` | semantic | the same, borrowed exclusively; leaves the permit as it is |
| src/sync/guarded.rs:134 | `Part::narrow` | semantic | what the user's closure finds in the part belongs to the same semaphore. vstd has no permission for it |
| src/sync/queue.rs:163 | `clone_waker` | raw | no ensures |
| src/sync/queue.rs:170 | `will_wake` | raw | no ensures; compares pointers, runs none of the user's code |
| src/sync/queue.rs:603 | `Wakers::wake` | semantic | calls each of the wakers, and gives a `Called` that says so. If one panics, it calls the rest before the panic goes on, which `tests/waker_panics.rs` tests |
| src/sync/semaphore.rs:497 | `Semaphore::is_same` | semantic | references to one address are to the same semaphore |

Beyond these, `unsafe impl Send` and `Sync` for `Data` and `Part`. That does not make the rest
trust-free: most of the crate is whole-module trusted glue. See the
dedicated "lion-utility (glue layer)" section under §4 below.

---

## 4. Per-crate trust summaries

**lion-reactor (50).** The OS boundary itself: mio epoll registration/polling
and handle creation (`mio_setup`), the raw clock read (`Instant::now` — the
monotonicity the timer proofs use is established by a verified clamp, not
trusted), `std::task::Waker` cloning/waking, plus the macro-generated ghost-log
action family (each trusted to append exactly one history event and touch
nothing else). `Reactor::new` is verified: only the mio handles are opaque. Where a socket is
shared with other threads, a mutex with an invariant is trusted (also its `Drop`, plain Rust
that takes the contents out once); what it protects, and the
use of the freed-or-not memory of sockets, is verified (`src/io_resource.rs`).

**lion-executor (61).** Scheduling plumbing: claim-free raw access to the
injection channel (`try_recv_raw`), the single point where arbitrary user code runs
(`poll_future`, a free function with no executor access), the memory of
a task and its `Drop` and waker glue, the
macro-generated log-action family, and a semantic `VecDeque` FIFO model the
local-queue liveness derivation rides on. TID freshness and drain
append/injected facts are verified in the wrapping layer (ghost IDs + filters),
not trusted. So are the reference count, the ticket rule and the live set
(`src/types/{task,task_state,queues}.rs`).

Plain Rust, not seen by Verus: `src/types/join_handle.rs`. The future of each spawned task is
wrapped in a `Joined`, which catches panics and gives output, panic or cancellation to the
`JoinHandle`. For the proofs, an aborted or panicked task is one whose poll returned `Ready`.
Trusted there: the future is not moved once polled (one `unsafe` block), and `AbortHandle` may go
to any thread, since it cannot reach the output (`unsafe impl Send` and `Sync`). That an abort
gets the task polled again rests on its wake, as for any other wake.
`Executor::continue_panic` stays for `NewTask`s without a `Joined`; `spawn` makes none.
`lion-utility/src/task/join_set.rs` has no `unsafe`; both are covered by tests only
(`lion-utility/tests/{join,panic_abort}.rs`).
Also `ExecutorHandle::block_on` (`src/handle.rs`). On a thread of the runtime it polls its future in a loop of
its own, `block_on_inside`, and parks the thread's reactor, also in the middle of a task's poll. Not proven:
- That no wake is lost. The loop has the order of `Executor::park`, and `SetFlagsAgain` sets the two
  flags that it takes again however it ends; `lion/tests/nested_block_on.rs` fails without either.
- What the reactor requires. `flush_pending_deregister` and `park` need only the invariants that
  each function of `Reactor` keeps. The loop calls them only if nothing borrows the reactor (`host`, and the
  `RefCell` again), so no other call is under way: an earlier `park` has returned, with its events handled,
  or has unwound with a waker's panic, as before. A future that is polled can only call `ReactorHandle`,
  whose own requirements are in the table for lion-reactor; they do not mention who parks. A park can come
  in the middle of a socket's or timer's poll, but not of a call of `ReactorHandle` that borrows the reactor. What was dropped
  inside is freed by the next park, inside or after. The timers of an outer task and of
  the inner future are in one wheel, and both see one clock, or clocks that cannot pause. A paused clock goes to
  an outer task's timer if that is next.
- That it finds the right reactor: `CURRENT` has, beside the current handle, whose reactor the thread uses.
- What the executor requires: nothing new. The loop does not touch it. Its tasks may be woken during a
  poll anyway, and stay in its queues.
The executor's log has no entry for these parks. The composed theorem does not cover a poll that blocks.

Also `src/handle.rs`: which runtime is the current one. A handle may go to any thread
and does not have the runtime's reactor. That is in a list of the runtime's own thread, which finds it by the
runtime's wake context, and `Runtime::drop` takes it out (`tests/runtime_context.rs`).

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
`#![cfg_attr(verus_keep_ghost, verus::trusted)]` and contains no `verus!{}` code at
all — it is plain Rust that Verus never sees. Consequently the kernels' `requires`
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
| tcp | 398 | ~512 |
| udp | reuses tcp's IoKernel (0 own) | 163 |
| fs + io + signal + process + task + addr | none (unverified) | ~1550 |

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
Proven too: whoever asks for `n` permits never gets another number, also after waiting. After a wait that
is checked when it runs: if the number were wrong, the permits would go back and the waiter would be told
that the semaphore is closed. That this never happens is argued (the queue finds a waiter by its own ID, and
an `Acquire` keeps the ID that it got), not proven.
Under the lock it is proven who is in the line after each step (`served`, `left`, `closed` and `polled` in
`sync/semaphore.rs`): a waiter that leaves takes nobody else along, a poll takes only the grant of the ID that it was
given, and all others stay until they are served or the semaphore is closed. Also checked: whoever is served there, or sent away, has
its waker called after the lock is released, also if another one panics. `Wakers::wake` gives a receipt
(`Called`), and the functions of `Semaphore` that serve must return one for the wakers of a step that this lock has seen.
Verus does not check that it is the step which served: code written to deceive could name any other step of this lock, also an
extra one of its own that does nothing. Not covered is the plain Rust that calls these functions: that a dropped `Acquire` leaves the line, and that `close`
sends all away.
Not proven: that a permit is ever given back, that an `Acquire` polls with its own ID and not that of another
who asked for as many,
and what plain Rust promises: `add_permits` needs a semaphore that may grow, so a mutex's semaphore
must not be reachable from outside (`sync/owner.rs`); `Notify` and `mpsc` call the queue unchecked.

**The queue** (`sync/queue.rs`) is verified, with its search: all waiters are in one line in order of their
IDs, which are distinct; the first that waits is served (by `notify_last` the last), with what was given for its number, and its
waker is handed out; who waits stays in the line until it is served, leaves or all are sent away. The invariant
under the semaphore's lock says that nobody waits for permits that are there. After 2^64 waits in one
queue there are no more IDs, and the next wait panics (580 years at one per ns).
Not proven: that `Notify` and `mpsc`, in plain Rust, wake each waker that is handed out (the semaphore must, see
above), that the call of a waker reaches its task, and that `poll` replaces an old waker, as `Waker::will_wake` has no
specification. `tests/waker_code.rs` tests this.

Also not stated or weak: `lemma_waiter_bounded_liveness_env` concludes that a parked waiter is woken from the
assumption that it is; `PermitKernel::give_back` promises the count only if it does not overflow;
`State::give_back`, `leave` and `add` do not say how many permits are free after, as some go to waiters.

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
4. the wake arrives in the executor's TaskWake drain within a bound —
   lion-liveness's `taskwake_arrival_within` ASSUMPTION (see §2 above);
5. Drain→FIFO→poll — derived in lion-liveness.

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
