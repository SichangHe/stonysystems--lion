# Lion — Trusted Computing Base (TCB) & Known Limitations

**No end-to-end theorem on this branch.** The one of the branch `woken_tasks_straight_into_the_queue` is about an executor with several queues for one worker, so its
files are removed. The branch `plain_task_flags_and_theorem_for_many_workers` brings one back, for any number of workers. Here lion-liveness proves only parts, see §2.

**Not safe to use in a program.** Safe code can cause memory errors here. No proof covers this code. The branches named below repair them.
- Two threads can share a mutex guard though its data may not be shared between threads: a data race. Repaired in `repairs_and_tests_not_for_review`.
- Two threads that give closures to the blocking pool at once: a data race on its counter. Repaired there too.
- Two threads that use one listener or UDP socket, or the two halves of one stream, at once: a data race, or two exclusive references to one value. Repaired there too.
- A `lock()` that had to wait, gave its guard and is polled again gives a second guard to the same data. So data can be read after it was freed. Plain `.await` never does this. Repaired there too.
- *Shown* (Miri, Stacked Borrows; Tree Borrows accepts it): the two halves of one stream on one thread. If a waker that is not Lion's own uses one half when it is cloned or dropped during a poll of the other, there are two exclusive references to the stream. Repaired in `repairs_and_tests_not_for_review`.
- A program that uses `lion-reactor` or `lion-timer-wheel` directly can give a timer to the wheel of another thread: a data race. Programs that use only `lion` cannot. Repaired in `repairs_and_tests_not_for_review`.

Every verification claim in this repository is machine-checked **modulo** the trusted
base inventoried here. This file lists, per item, exactly what is trusted and not
verified. Regenerate the raw list with:

```
grep -rn "external_body" lion-reactor/src lion-executor/src lion-timer-wheel/src lion-slab/src lion-utility/src
```

**Count**: 115 trusted `external_body` items — lion-reactor 52, lion-executor 53,
lion-timer-wheel 6, lion-slab 4, lion-utility 0. By trust kind: 37 `semantic`,
17 `ghost-log`, 37 `raw`, 24 `view` (definitions in §3). The ghost-log family of
lion-reactor is macro-generated, so a raw grep undercounts (104 attribute lines for 115
items); the §3 tables plus the macro-invocation list are the authoritative
inventory. lion-executor writes its log in verified code. Beyond these: one axiom and the plain-Rust glue of
the task allocation (listed under lion-executor in §3), the `#[verifier::external]` item (`lion-slab
Slab::get_mut` — safe bounds-checked code, external only because Verus cannot
express `&mut` returns),
one short function of safe Rust that Verus skips (`PanicPayload::resume` in `lion-executor/src/types/task_raw.rs`, which goes on
with a panic), and the pinned Verus toolchain (`setup.sh`,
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
   kept minimal: lion-executor has none, since `executor_log_action!` expands to verified
   functions. In lion-reactor each action is an empty body appending exactly one fixed-shape
   event and touching nothing else, and the family expands from one macro
   (`reactor_log_action!`), so auditing it reduces to the macro body. What
   remains trusted in both is the call protocol (each action invoked once, in order,
   around its real effect); mechanized refinement is out of scope.
2. **mio / OS boundary** — `poll_events_action` (poll effects; tokens returned
   faithfully, and none of a resource that was deregistered before the poll; flags reflect
   real readiness), the memory of a registration (`Registrations`),
   `register/deregister_io_source_action`,
   `Instant::now`, `Reactor::mio_setup` (handle creation, no semantic ensures).
3. **The task allocation and the waker vtable** — `poll_future` runs user code. It gets no
   access to the executor; wakes and yields come back through the task's own waker and
   thread-local storage. The memory of a task is trusted at its leaves only (allocate, poll,
   drop, free); that they are called on live memory, by one owner, and free it once is
   proven. A waker's data pointer is trusted to stand for one counted reference, as the
   `RawWaker` contract demands.
4. **Channels between threads** — `try_recv_raw` hands over tasks and wakes with NO claims; wakes lost there remain covered by the model-side arrival
   assumptions (`task_wake_queued_within`, injection schedule). The executor's queues are
   verified.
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
  (`LocalInv`, `WokenInv`, `TaskSet`). A wake or yield on the executor's thread
  returns a proof (`WakeNoted`) that the task was queued, due to be queued after the poll
  that is running, or finished; and a task woken during its poll cannot go idle. A turn that
  ends with the task unfinished takes a proof (`Polled`) that `poll_future` ran in this very
  turn, after the step that forgets earlier wakes. A task
  leaves the live set only after its future returned `Ready` or panicked. Not covered: a wake
  that is never sent; a wake from another thread before `take_cross_thread_wakes` takes it (a trusted
  channel, for which `WakeCtx::send` vouches); a spawned task in the injection channel, or
  one that `LiveTasks::insert` refuses; wakes of `block_on`'s own future (a flag); and
  that shutdown and the last reference free everything (tests under Miri check that). The
  model-side arrival assumptions remain.
- **Several runtimes on one thread**: inside `block_on`, `lion::spawn`, timers and sockets use the runtime
  that runs. Outside of any `block_on` they use the latest one that was built on the thread and still
  lives. If nobody drives that one, what is spawned there does not run. `src/current.rs` does this in plain
  Rust. `lion-utility/tests/runtime_context.rs` tests it.
- **A socket gets events only while its own runtime runs**, the one in which it was made. If a task of
  another runtime on the thread waits for it, it waits until somebody calls `block_on` of the socket's
  runtime. If nobody does, it waits forever.
- **What the reactor proves about its storage**: a timer that fires is one that was
  registered, not before its deadline, and the waker woken is the one it was registered with.
  An event wakes the waker that was set last for its socket, and a socket's memory is not used
  after the reactor may have freed it. Not covered: a socket used or dropped outside its own
  runtime. One that is dropped there is deregistered from the OS, but its reactor's proofs do
  not hear of it, and its wakers live until that reactor polls again. One that is polled there
  stores its waker, but the log entry goes to the wrong reactor. Between threads, its wake
  can be lost. A sleep that is polled in another runtime moves there; the old timer stays in the
  first until its time. Also not covered: `reactor/enter.rs`, which holds the current reactor.
- **What nothing proves about a `park`**: that it handles every event it polled, waits no longer
  than asked, or frees what was released. A `park` that skips its events verifies. The proofs
  say what a handled event does.
- **If a waker panics inside `park`**, the panic waits until all timers and events of that park are
  handled, as the OS does not send events twice. Of several panics, the first goes on and the
  others are leaked. Plain Rust (`types/waker.rs`); `lion-utility/tests/waker_panics.rs` checks it. A
  waker's `clone` or destructor that panics there is not caught, so later events are lost.
- **Code that runs while the reactor is borrowed**: `park` wakes tasks, frees released sockets
  with their wakers, and flushes the last timer. The current reactor is a counted `RefCell`, so
  a waker that is not Lion's own cannot get a second `&mut Reactor` there. If it registers a
  timer or socket, or sets a waker, it panics. A timer that it drops stays until its time, and
  of a socket that it drops, the reactor's proofs do not hear.
- **Known faults of this code**, outside of what the proofs cover. The list is not complete. "Shown": a run or test showed it.
  "Only reasoned": found by reading. Memory errors are at the top of this file.
  - *Shown*: a `JoinHandle` never finishes if its task panicked or its runtime was dropped
    first. Nothing ever produces `JoinError`. Repaired in `repairs_and_tests_not_for_review`.
  - *Shown*: `JoinHandle::abort` does nothing: the task goes on. Repaired there too.
  - *Only reasoned*: `yield_now` ignores the waker that it is given and defers the whole task. So inside a combinator that polls only
    the parts whose own waker was called, such as `FuturesUnordered`, it may never go on. Repaired there too.
  - *Shown* (with the reactor's calls, not with a `TcpStream`): a socket used on another thread
    than its reactor's can miss an event between the failed read and `set_waker`, and then
    sleeps forever. Repaired in `repairs_and_tests_not_for_review`.
  - *Shown*: a sleep can end up to 1 ms early, because the clock is rounded down to 1 ms. One of
    more than about 584 million years ends at once, because the milliseconds overflow. Both are repaired in
    `one_queue_per_worker_for_all_threads`, but the second one for programs that use `lion-reactor` alone in `repairs_and_tests_not_for_review`.
  - *Only reasoned*: a socket holds one waker per direction, so of two tasks in `recv_from` or
    `accept` on one socket, the first is never woken. Repaired in `repairs_and_tests_not_for_review`.
  - *Only reasoned*: sockets ignore a failed deregistration when they are dropped. Their memory
    then stays as long as the reactor. Repaired in `repairs_and_tests_not_for_review`.
  - *Only reasoned*: the wheel's `cached_min` is never set, so each `park` scans the wheel for
    the next deadline. `park` also looks for due timers with the time from before its poll, so a
    timer that became due during the poll needs one more `park`. This series repairs neither.
- **A `lion_executor::Runtime` stays on the thread that made it**: it is not `Send`. A program that moves one does not compile.
- **What was reviewed**: agents other than the author reviewed lion-executor's code when
  each task had just got an allocation of its own: its trusted functions and axiom, `Send` and `Sync`, shutdown and panics, reference
  cycles, and what the ticket proof rules out. What changed right after that are mostly
  the repairs of what they found; nobody has reviewed those.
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
- **That a wake reaches the run queue is assumed in the model** (lion-liveness does not see the
  waker's code). In lion-executor a wake puts its task into the local queue at once. The queue
  can only grow at the back, and only the executor takes tasks out (`QueueSm` in
  `src/types/queues.rs`); the tasks that joined are in the `joined` list of a later log
  entry, so the logged queue equals the real one, as the executor last saw it. All that is
  proven there. Also proven: `Executor::park` sleeps once and its `Park` is the next entry in the
  log. It names every task that joined the queue since the entry before, until a look after that
  sleep (`Sleep` in `queues.rs`). So a wake by the reactor in the sleep is named there. For wakes
  that other threads send, it is proven that between the sleep and the look the channel is read
  until it gives nothing. Not proven is that every wake sent is read from it, as `try_recv_raw`
  claims nothing, nor that each one read is passed on, which the loop in `take_cross_thread_wakes`
  shows to a reader. `Executor::inv` has as many `Park` entries as sleeps. Trusted: `park_raw` sleeps once,
  and nobody but `park_action` calls it. The entry does not tell wakes in the sleep from those just before it.
  The two crates share only the log. lion-liveness assumes:
  - `fired_wake_queued_step` (every step): if a timer or io that a pending task waits for has
    fired, the task is in the run queue or joins it in that step. If two tasks wait for one
    socket, one to read and one to write, the wake of one counts for both, so such runs are
    outside of the theorem.
  - `task_wake_queued_within` (every state, with `cap + 1` ticks): a task that waits only for
    another task or thread is in the run queue once that many ticks have ended since its last
    poll. This includes that somebody wakes it at all. A run in which nobody does is outside
    of the theorem.
  - `deferred_drain_step` (every step): `Drain{Deferred}` lists every task that yielded in its
    last poll and has not joined the run queue since that poll. That the drain happens in each
    tick is proven.

  From the run queue to the poll everything is derived.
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
- **Three exec loops are exempt from termination checking** (implicit assumptions):
  `Executor::pop_injection` (lion-executor `src/executor/tick.rs`) carries
  `#[verifier::exec_allows_no_decreases_clause]` — its drain loop over the
  injection channel is not proven terminating. Termination rests on the
  injection queue being finite at each tick (the same finite-arrival modeling
  the injection schedule makes explicit); a hostile unbounded producer could
  starve the tick. The second is the same for wakes from other threads, `take_cross_thread_wakes`
  (`ext.rs`), which was trusted as a whole before.
  The third is in `lion-timer-wheel/src/timer.rs::TimerPlaces::new`, which runs once per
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
of this, `grep -rn "verifier::external_body"` is auxiliary only (104 attribute
lines stand for the 115 items); the AUTHORITATIVE inventory is these tables plus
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

Tally: 115 items = 37 semantic + 17 ghost-log + 37 raw + 24 view.

A pedantic satisfiability note on the exact-effect (`semantic`) rows: ensures of
the form `count == old(count) + 1` carry no overflow-side `requires`, so at the
`u64::MAX`/`usize::MAX` boundary the trusted postcondition is unsatisfiable while
the real body would wrap or panic. Reaching that state needs ~2^64 live
registrations, so it is physically unreachable; noted here for completeness.

### lion-reactor (52 items)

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
| src/reactor/ext.rs:136 | `Reactor::register_io_source_action` | ghost-log | log gains matching `Outbound::RegisterIoResource{result}`; source/fields unchanged. On success `registrations` gains the resource and its source under its ID (real effect: `IoDriver::register`, i.e. mio `registry.register` with a number as the token that no other registration gets, and an entry for it in a map) |
| src/reactor/ext.rs:170 | `Reactor::deregister_io_source_action` | ghost-log | requires that this resource is registered with this source. Log gains matching `Outbound::DeregisterIoResource{result}`; source/fields unchanged; `registrations.sources` loses it (real effect: mio `registry.deregister`; the reference goes to the list for `free_released`) |
| src/reactor/ext.rs:195 | `Reactor::poll_events_action` | ghost-log | log gains `Outbound::PollEvents` whose logged count equals the returned event vec length; fields unchanged; each event is for a resource that is not freed. Residual trust: the OS returns the tokens it was given, not after a successful deregister, and its flags match real readiness. If a source breaks that (`types/source.rs::OsSource` names the four that may be used), events get lost, but an event only reaches a resource that is found by its number, and no number is used twice |
| src/reactor/ext.rs:224 | `Reactor::io_event_ready_action` | ghost-log | ghost log gains `IoEventReady{event@}`; exec fields unchanged |
| src/reactor/ext.rs:243 | `Reactor::publish_cached_now` | raw | no ensures — writes the park-cycle clock observation into the trusted handle layer's thread-local cache (`handle.rs CACHED_NOW`), entirely outside verified state; a stale value can only delay a completion decision |
| src/reactor/ext.rs:279 | `Reactor::wake_task_action` | ghost-log | log gains `WakeTask{waker@, source_rid@}`; fields unchanged (real effect: `wake`) |
| src/io_driver.rs:24 | `struct IoDriver` | view | opaque: the mio registry, the resources by their number, and the list of released ones |
| src/io_driver.rs:31 | `struct IoResourcePtr` | view | opaque: a counted reference to the `IoResource` that an event is for |
| src/io_driver.rs:40 | `struct Registrations` | view | opaque: the epoll instance, its events, and the shared `IoDriver`. Its two maps, `resources` (not freed) and `sources` (to be deregistered), are uninterpreted, so only the leaves here say anything of them. |
| src/io_driver.rs:61 | `Registrations::get` | semantic | the resource of an event. The event holds a reference to it, so it cannot be freed meanwhile |
| src/io_driver.rs:72 | `Registrations::free_released` | semantic | `resources` keeps its entries or loses some, and nothing is said of which. The list is also filled by sockets dropped on other threads, which cannot reach the reactor's proofs, so the proofs cannot know what is on it. The claim is as weak as it can be: afterwards no resource can be read unless a later poll reports it |
| src/io_driver.rs:83 | `Registrations::new` | semantic | nothing is registered. Creates the OS handles (mio Poll / Events / Waker); all other empty-state invariants are PROVEN in verified `Reactor::new` |
| src/io_driver.rs:97 | `Registrations::driver` | raw | no ensures |
| src/lock.rs:19 | `struct Lock` | view | `std::sync::Mutex` with an invariant. vstd has no mutex; its `RwLock` spins and never drops what is in it, which would leak wakers. A `PCell` does not do: a socket may be used or dropped on another thread |
| src/lock.rs:23 | `struct Locked` | view | opaque guard |
| src/lock.rs:27 | `struct Taken` | view | opaque guard, while the contents are out |
| src/lock.rs:34 | `Lock::new` | semantic | requires the invariant |
| src/lock.rs:42 | `Lock::lock` | semantic | the contents satisfy the invariant |
| src/lock.rs:62 | `Locked::get` | semantic | a shared reference to the contents |
| src/lock.rs:69 | `Locked::take` | semantic | moves the contents out. If they are never put back, later uses panic |
| src/lock.rs:83 | `Taken::put` | semantic | requires the invariant; unlocks |
| src/types/waker.rs:27 | `Waker::clone` | semantic | clone views equal to original (`result@ == self@`) |
| src/types/waker.rs:83 | `resume_waker_panic` | raw | no ensures — at the end of a park, continues the first panic of a waker in it |
| src/reactor/timer.rs:564 | `Reactor::next_deadline` | raw | no ensures (opaque effect) — reads wheel's next deadline |
| src/reactor/timer.rs:573 | `Reactor::flush_pending_deregister` | raw | no ensures (state havoced) — deregisters the timer that was deferred, if it is still in the wheel. A call site of `deregister_timer`, see below |
| src/types/source.rs:6 | `struct Source` | view | opaque wrapper of `&mut dyn mio::event::Source` |
| src/types/source.rs:14 | `Source::view` | view | uninterpreted spec view onto `SourceView` |
| src/types/interrupt_handle.rs:36 | `struct InterruptHandle` | view | opaque wrapper (Arc + AtomicBool + mio::Waker) |
| src/types/interrupt_handle.rs:44 | `InterruptHandle::view` | view | uninterpreted spec view (`int`) |
| src/types/interrupt_handle.rs:51 | `InterruptHandle::clone` | raw | no ensures (opaque effect) |
| src/types/interrupt_handle.rs:60 | `InterruptHandle::wake` | raw | no ensures (opaque effect) — cross-thread mio wake, dedup via AtomicBool |
| src/types/interrupt_handle.rs:65 | `InterruptHandle::reset` | raw | no ensures (opaque effect) — clears the notified flag, returns what it was |
| src/types/io_result.rs:6 | `struct IoError` | view | opaque wrapper of `std::io::Error` |
| src/types/io_result.rs:14 | `IoError::view` | view | uninterpreted spec view (`int`) |
| src/types/io_result.rs:48 | `IoError::resource_id_overflow` | raw | no ensures (opaque effect) |
| src/types/time.rs:67 | `Duration::from_std` | raw | no ensures (opaque effect) |
| src/types/time.rs:74 | `Instant::now` | raw | no ensures (opaque effect) — millis since process-start baseline |
| src/types/time.rs:82 | `Instant::elapsed` | raw | no ensures (opaque effect) — saturating sub against now() |
| src/types/time.rs:92 | `Instant::add` | raw | no ensures (opaque effect) — saturating add |
| src/types/time.rs:101 | `Instant::sub` | raw | no ensures (opaque effect) — saturating sub |

Plain Rust, not seen by Verus: `handle.rs`, `reactor/enter.rs`, and in `io_driver.rs` the bodies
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
| `set_waker` → `set_waker` | this reactor registered the resource and has not deregistered it (`is_registered`) | the socket owns the resource and deregisters it only when dropped. **Does not hold** for a socket that is polled inside another runtime than its own (§2) |
| `deregister_io_resource` → `deregister_io_resource` | `is_registered`, and with this source | the resource's driver was just compared with the reactor's; once: only the sockets' `Drop` calls it |
| `deregister_io_resource` → `IoDriver::deregister` | the resource was registered with this driver, and is deregistered once | the driver comes from the resource; the same |

### lion-executor (53 items)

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
| src/collections/vec_deque.rs:108 | `From<VecDeque<T>> for Vec<T>` | raw | no ensures (opaque effect) |
| src/types/instant.rs:15 | `Instant::view` | view | uninterpreted spec view (`nat`) |
| src/types/instant.rs:22 | `Instant::now` | raw | no ensures (opaque effect) |
| src/types/instant.rs:28 | `Instant::elapsed` | raw | no ensures (opaque effect) |
| src/types/instant.rs:34 | `Instant::less_than` | raw | no ensures (opaque effect) |
| src/types/instant.rs:40 | `Instant::duration_since` | raw | no ensures (opaque effect) — saturating subtraction |
| src/types/instant.rs:48 | `From<ReactorInstant>` | raw | no ensures (opaque effect) |
| src/collections/mpsc_queue.rs:8 | `struct MpscSender<T>` | view | opaque wrapper of `std::sync::mpsc::Sender` |
| src/collections/mpsc_queue.rs:14 | `struct MpscReceiver<T>` | view | opaque wrapper of `std::sync::mpsc::Receiver` |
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
| src/types/task_raw.rs:36 | `struct TaskVTable` | view | the three functions that know the type of the future |
| src/types/task_raw.rs:44 | `struct FuturePerm` | view | the right to use a task's future; uninterpreted `ptr`, `vtable` and `pollable` |
| src/types/task_raw.rs:78 | `allocate` | semantic | one allocation holding the given header fields and the future; hands out the only permissions to both |
| src/types/task_raw.rs:107 | `deallocate` | raw | no ensures; requires both permissions back |
| src/types/task_raw.rs:118 | `drop_future` | semantic | the permission is still for the same task; a panic of the destructor is returned |
| src/types/task_raw.rs:150 | `poll_future` | semantic | result is Ready or Pending; after Pending the future can be polled again, after Ready it is finished. A panic counts as Ready and is returned. Also returns `Polled`, a proof of the poll that names the task and its turn |
| src/types/task_raw.rs:174 | `struct PanicPayload` | view | opaque panic payload |
| src/types/task_raw.rs:179 | `PanicPayload::first` | raw | no ensures — picks one of two panics and leaks the other |
| src/executor/ext.rs:171 | `Executor::continue_panic` | semantic | does not return: continues a panic caught in a future. Requires `Executor::inv`, since whoever catches the panic may go on using the runtime |
| src/types/task_raw.rs:200 | `count_new_ref` | semantic | the count grows by one, without overflow: aborts above `isize::MAX`, as `std::sync::Arc` does. The contract also allows a count near `usize::MAX`, where another thread could see it wrap just before the abort; reaching one takes more than `isize::MAX` threads inside this function |
| src/types/task_raw.rs:219 | `TaskRef::into_parts` | semantic | takes the fields out of a type that has a `Drop`; restates its type invariant |
| src/types/task_raw.rs:233 | `LiveTask::into_parts` | semantic | takes the fields out of a type that has a `Drop`; restates its type invariant |
| src/types/waker.rs:59 | `struct WakeCtx` | view | opaque, since Verus rejects the type cycle task -> context -> queue -> task; uninterpreted `ids`: the executor's thread and which queues and sets are its own |
| src/types/waker.rs:133 | `WakeCtx::is_here` | semantic | true exactly on that thread, with vstd's `IsThread` token; like `vstd::thread::thread_id`, with the ID cached |
| src/types/waker.rs:77 | `WakeCtx::from_parts` | semantic | keeps the queues and IDs it is given; the caller must be on the thread that the IDs name |
| src/types/waker.rs:122 | `WakeCtx::queue` | semantic | returns the queue that the IDs name |
| src/types/waker.rs:142 | `WakeCtx::is_same` | semantic | `Arc`s that point to the same context are equal |
| src/types/waker.rs:151 | `WakeCtx::send` | semantic | the wake will take effect: sends it to the executor's thread and interrupts its park |
| src/tls.rs:27 | `tls::set_block_on_woken` | raw | no ensures — sets the TLS flag for a wake of `block_on`'s own future |
| src/executor/ext.rs:83 | `Executor::try_recv_raw` | raw | no ensures — plain mpsc `try_recv`, no executor access, no claims about what comes out; that an accepted task's address is not in use is proven |
| src/executor/ext.rs:183 | `Executor::park_raw` | raw | no ensures — reactor flush + park. Takes only the reactor and the sleep token, no executor access; wakers called there may add tasks to the local queue. Verified code logs the park |
| src/executor/ext.rs:210 | `Executor::reset_interrupt_action` | raw | no ensures (opaque effect) — resets the park interrupt, returns whether there was one |
| src/executor/ext.rs:243 | `Executor::take_block_on_woken_action` | raw | no ensures (opaque effect) — takes the TLS flag for a wake of `block_on`'s own future |

One axiom, `same_address_same_task` (`src/types/task_raw.rs`): two permissions to task headers
that coexist and have the same address are equal, because the allocator hands out no address
that is in use. This is what makes an address a sound task ID while a reference is held.
Equality includes provenance, which is right only for permissions that came from `allocate`,
as all callers' do, not for ones derived through `vstd::raw_ptr::ptr_ref2`.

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
- The `RawWaker` vtable and `CURRENT_TASK`: a data pointer stands for one `TaskRef`.
- The vtable functions behind the leaves above, and `block_on`.
- `src/current.rs`: which runtime is the current one. It shares each reactor of the thread through an
  `Rc<RefCell<..>>`. A waker that is not Lion's own and uses a timer or socket inside a park panics.

### lion-timer-wheel (6 items)

| file:line | fn name | category | trusted postcondition |
|---|---|---|---|
| src/timer.rs:101 | `numbers_static` | semantic | a reference to the static counter that gives each wheel its number; its ghost constant is `numbers()`. Only because a spec cannot name a static. What the counter guarantees is proven with vstd's atomics |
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

### lion-utility (0 items)

No `external_body` attributes — but NOT trust-free: its trust is structured
differently (whole-module trusted glue rather than per-function edges). See the
dedicated "lion-utility (glue layer)" section under §4 below.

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

**lion-executor (53).** Scheduling plumbing: claim-free raw access to the
channels from other threads (`try_recv_raw`), the single point where arbitrary user code runs
(`poll_future`, a free function with no executor access), the memory of
a task and its `Drop` and waker glue, and a semantic `VecDeque` FIFO model the
local-queue liveness derivation rides on. TID freshness, the log and
its match with the real queue are verified, not trusted. So are the reference count, the ticket rule and the live set
(`src/types/{task,task_state,queues}.rs`).

**lion-timer-wheel (6).** A trusted framing layer over `Vec` slot mutations —
each ensures pins the exact single-slot effect plus the exact `level_counts`
delta. The min-scan and emptiness checks on top are verified against these
leaves.

**lion-slab (4).** Four private leaf operations with exact effect-on-view specs; all
public Slab API on top is verified. Plus the `#[verifier::external]` `get_mut` noted
above.

### lion-utility (glue layer)

lion-utility has ZERO `external_body` attributes — that is the point: its trust is
structured differently from the other crates. Each utility is a VERIFIED KERNEL (a
pure Verus state machine; ~2,400 verified lines total) plus WHOLE-MODULE TRUSTED
GLUE (~2,700 lines): every glue file carries
`#![cfg_attr(verus_keep_ghost, verus::trusted)]` and contains no `verus!{}` code at
all — it is plain Rust that Verus never sees. Consequently the kernels' `requires`
clauses (e.g. `signal_step`'s `permit < u64::MAX`, `ChannelKernel::fill`'s
`reserved > 0`) are upheld by convention at glue call sites, not checked statically
or at runtime; regression tests (`tests/cancel.rs`, `tests/decisions.rs`, 24 tests
total) guard the conventions the verifier cannot.

| utility | verified kernel (lines) | trusted glue (lines) |
|---|---|---|
| waiter (shared) | 902 (kernel+coupling+proof+liveness) | — (backs the wakeup side of everything below) |
| oneshot | 129 | 120 |
| mpsc | 186 | ~500 |
| broadcast | 94 | ~250 |
| watch | 77 | ~240 |
| mutex / notify / semaphore | reuse waiter (0 own) | 152 / 135 / 204 |
| sleep | 505 | 86 |
| timeout | 34 | 60 |
| interval | 57 | 63 |
| tcp | 398 | ~512 |
| udp | reuses tcp's IoKernel (0 own) | 163 |
| fs + task + addr | none (unverified) | ~212 |

**What the kernels prove (machine-checked):** the waiter queue/permit coupling
(`queue_view(queue) == waiters(log)`, `permit == init + available_permits(log)` —
no phantom/lost waiters, a signal wakes the true FIFO head, exact permit
accounting, and a verified cancellation step `remove_step` +
`CancelWaker` event); channel FIFO with no holes / no loss / no duplication /
capacity bounds; and decision correctness (tcp's `Arm ⟺ would-block`, timeout's
`Pending ⟺ both sub-futures pending`, broadcast's `Lagged ⟺ cursor < oldest`,
interval's `deadline == first + fires×period`).

**What the glue is trusted for:** the identity binding between the real
`std::task::Waker` and the kernel's `WakerView = int` id; the call protocol (right
kernel step, right order, `requires` upheld); and the delivery loops that map woken
ids to real wakers and move the real `T` values. Note explicitly: the
reactor-mediated kernels (sleep, tcp) discharge the waker-matching invariant with
FABRICATED ghost wakers (`let ghost w: WakerView = arbitrary();`) — that both the
tick waker and the registered waker denote the real `cx.waker()` is pure trust.
The WaiterKernel is stronger here: its ids are glue-supplied and coupled to the
verified queue.

**Honest chain to the composed proof** (there is NO machine-checked link — the
two sides use different vocabularies, `WakerView`/`WakeWaker` vs UID/`Woken`, and
share no statement):

1. a peer task signals (send / unlock / notify) — environmental assumption;
2. the kernel emits `WakeWaker` for the true FIFO-head waiter — MACHINE-CHECKED
   (the crate's real per-primitive content);
3. the glue maps the id to the real `Waker` and calls `wake()` — trusted, now
   regression-tested including the cancellation paths;
4. the wake puts the task into the executor's local queue — proven in lion-executor, but
   lion-liveness has it as the ASSUMPTION `task_wake_queued_within` (see §2 above);
5. FIFO→poll — derived in lion-liveness.

**Why the seam carries regression tests:** the liveness hazards this layer must
guard against — a cancelled waiter silently swallowing a granted permit (a mutex
held forever), or phantom permit accumulation leaving a parked sender unwakeable
with a free slot — are invisible to the verifier, since they live in the glue's
conventions rather than in the kernels. Cancellation safety (`Drop` impls on all
waiting futures backed by the verified `CancelWaker`/`remove_step` kernel step),
mechanical consumption of every kernel decision, interval re-arming from its
verified deadline ledger, and sleep failing loud on registration failure are
therefore each pinned by the regression suites (`tests/cancel.rs`,
`tests/decisions.rs`).
