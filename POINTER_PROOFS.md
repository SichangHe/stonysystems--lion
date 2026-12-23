# Raw pointers: what is trusted, and how to prove it
(authored by agents unless marked 🧑)

🧑 "Have safety proofs of all the raw pointer stuff using the latest various mechanisms. Regarding pointers, using the ghost. Stuff, to attract them."

## Every place that trusts a raw pointer or makes up a token

| where | what is trusted |
|---|---|
| executor `task_raw.rs`: `allocate`, `deallocate`, `TaskCell` | header and future are one allocation, header first; it is freed once, by the function for its type |
| `task_raw.rs`: `poll_future`, `drop_future`, `TaskVTable` | the function pointers in the header are for the type of this future; the future is there, is not moved, and nobody else uses it |
| `task_raw.rs`: axiom `same_address_same_task` | two live headers with one address are the same task. Gone since B |
| `task_raw.rs`: `into_parts` (2), `Drop` for `TaskRef` and `LiveTask` | the token made up is the one in the value that goes away |
| `waker.rs`, `tls.rs`: `from_waker_data`, `CURRENT_TASK` | a waker's data pointer stands for one counted reference |
| `waker.rs`: `WakeCtx` (6 leaves) | no pointers; opaque because of a type cycle. `is_here` makes up `IsThread` |
| `task_raw.rs`: `Send`/`Sync` for `TaskRef`, `LiveTask`, `WokenQueue`, `SharedQueue`; `handle.rs`: `Send` and `Sync` for `OwnReactor` | plain cells are used on the owner thread or under the lock |
| reactor `io_driver.rs`, `handle.rs`, `ext.rs`: `register`, `get`, `deregister` | the address given to epoll is a counted `Arc<IoResource>`; it is given back once |
| executor `handle.rs`: `OwnReactor` | the address of the runtime's reactor is used on the runtime's thread only, and cleared before the reactor goes. From `tokio-parity` |
| reactor `lock.rs`: `get`, `open`, `Drop` | holding the mutex is holding the cell's permission. `open` is proven since D |
| reactor `reactor/enter.rs`: `CURRENT_REACTOR` | the reactor is alive, not moved, and not borrowed elsewhere. **Was false**, Miri showed it; C fixes it |
| utility `mutex.rs` (3 `unsafe`, `Send` and `Sync` of the mutex and of its guard) | a guard exists only while the semaphore's one permit is held. Proven now, see below |
| utility `net/`: `UnsafeCell`, `Send` and `Sync` of sockets | gone. It was false for sockets shared between threads. `net/io.rs` has a lock around the kernel and calls the OS through `&`, so Rust itself decides who may share a socket |
| utility `tcp/socket.rs`, `stream.rs`: file descriptors, `assume_init` | ownership of a descriptor; the kernel filled `n` bytes |
| utility `notify.rs`, executor `coop.rs`, `join_handle.rs`: pinned futures | the future is not moved out of its pin |
| executor `join_handle.rs`: `Send` for `OnOwnThread`, `Send` and `Sync` for `AbortHandle` | a future that is not `Send` stays on its runtime's thread; an `AbortHandle` reaches no output |
| timer wheel | no raw pointers; its leaves are about `Vec` and a static |

## What the pinned Verus gives (read in its source, not from memory)

- `vstd::raw_ptr::{allocate, deallocate}`: memory comes with `PointsToRaw`, which can be split and
  typed, and `Dealloc`. Freeing takes all of it back. So one allocation can hold a header and a future.
- `PointsTo::is_disjoint` needs one of the two permissions exclusively, so it does not give
  `same_address_same_task`, which has only shared ones.
- Trait objects are supported and checked. **Function pointer types are not.** So the vtable can be
  `&'static dyn` a verified trait, with one verified impl per future type. Tried: it verifies.
- `Drop` must not open an invariant or unwind, so the `Drop` glue of a counted pointer stays trusted.
- `Pin::new_unchecked` is only allowed on locals, and there is no `catch_unwind`, `drop_in_place`,
  thread-local or `RawWaker`.
- `ManuallyDrop` has specs, but its `Deref` gives no way to move single fields out.

## State

A, B and C are done, C by a commit of the `tokio-parity` branch. Only proofs changed in B.
D is done except for `utility/mutex.rs`.

How many places, each function, axiom, `unsafe impl` or `unsafe` access counted once:

| | n | which |
|---|---|---|
| proven, was trusted | 9 | allocating, freeing, and in the first the layout of header and future (3); that poll, drop and free are for the type of this future (3); that no address names two tasks (1); the lock's `open`, and taking the value out of the lock's cell (2) |
| trusted, with the reason beside the code or in `TCB_and_limitations.md` | 36 | task memory: poll and drop in place, three axioms that hide the future's type (5); `into_parts` and `Drop` of the two task pointers (4); waker data (8); `is_here` (1); `Send` and `Sync` in the executor (7); the lock's `get` and `Drop` (2); what epoll is given: `get`, `free_released`, `deregister` (3); file descriptors behind mio's sockets, `OsSource` (4); passing on `deregister`'s contract (2) |
| only tested, never seen by Verus | 35 | the current reactor's counted pointer (1); lion-utility: pinned futures (7), `mutex.rs` (7), access to sockets (7), their `Send` and `Sync` (6), file descriptors (2), buffers (2), `deregister` (3) |

The three axioms are new: they came with the proofs of the task memory. The task and current reactor
tests also run under Miri; those of lion-utility's sockets do not. `into_parts` now claims only that
it returns its own fields.

Cost of A (824c062 against cc33534): spawn and memory per task the same, yield up to 0.5 ns more,
about 4% more CPU per sleep. It is not extra work: with 50 sleeping tasks on a simulated clock,
a sleep takes 948 instructions before and 955 after, as much more as a yield does. The rest is
then how code or data lie in memory; nobody has looked further.

These counts are from before the merge with `tokio-parity`, on branch `pointer-proofs`.

Sockets shared between threads: one can still sleep forever there if an event comes between its
failed read and `set_waker` (`TCB_and_limitations.md`, known problems). That is no longer a
question of memory.

## The mutex and semaphore, on branch `parity-pointers`

Proven from the verified `PermitKernel`: who reaches a mutex's data has the only permit of that
mutex's semaphore, and no two have it at once.

- `PermitKernel::take` gives a `Grant`, a token for `n` permits that cannot be copied, and
  `give_back` takes it. `Grant::lemma_only_one`: with a limit of one permit, two cannot exist.
- A waiter that was served has its `Grant` in the queue until it looks. The verified `Queue` gives
  out only what was put into it. It finds a waiter by its ID, IDs are distinct, and nobody waits
  for permits that are there.
- The type invariants of `Permit` and `Guard` say that the grant is of this semaphore.
- `guarded.rs` has the trusted leaves; `TCB_and_limitations.md` lists them.

The mutex had 7 unsafe places before, and has 7 now: `Send` and `Sync` of the data and of a pointer to
a part of it, two accesses, and `map`. What changed is that Verus checks the condition for the
accesses, which before was a comment.

What Verus cannot express, so stays trusted:

- `std::sync::Mutex` around the semaphore's state. But a closure on its contents is checked to
  keep the invariant, so no token is made up as in the reactor's `lock.rs`.
- vstd's `PCell` for the data: its permission names the type of the data, and then Rust does
  not turn an `Arc<Mutex<[u8; 3]>>` into an `Arc<Mutex<[u8]>>`, which works and is tested.
- `map`: vstd gives no permission for a part of a value that a closure picks out of a `&mut`.
- That a guard's pointer stays valid: the guard borrows or counts the mutex, but Verus does not
  know that the data lies in it.
- `Send` and `Sync`: Verus takes them from Rust.
- `Drop` and the `Future`: plain Rust that calls one verified function each.
- The macro's `count` tokens do not compile in a build without Verus, so `permit_kernel.rs` has only
  their names there.

The proof found a hole: safe code could add a permit to a mutex (`lion/FIXED_BUGS.md`).

Time of an uncontended lock and unlock, or acquire and release, in a task, in ns; in brackets the build
with aligned code. exxact_lion_bench.md measured f0deb1d, which has these proofs: mutex 14.9 (15.0)
before, 20.4 (22.6) with them; semaphore 11.1 (11.0) and 17.9 (20.5). An earlier version of this page
said the mutex got faster: that test polled the lock directly, outside a runtime, in a build without
link-time optimization.

It was not the proofs, which are gone at run time, but the code around them:

- the path without waiting was not inlined and returned its result through memory;
- dropping a guard was too big to inline, so the guard went through memory, where a 16-byte load
  right after an 8- and a 4-byte store makes the CPU wait.

Both are fixed since. The same program on a shared, noisier core, medians of 15: mutex 19.8 (18.6)
before the proofs, 16.8 (18.0) now; semaphore 13.2 (12.1) and 12.3 (13.2).

Planted, each rejected: a permit given back twice, or to another semaphore; permits given without
taking them, or more than are free; a mutex with 2 permits, or on a semaphore that can grow; a
guard without looking at the number of permits; data reached after the lock was given up; two
guards from one permit; a semaphore's count replaced under its lock.

Check with every change: proofs of lion-executor (they build lion-reactor's too), tests of `lion`,
lion-utility and lion-reactor, and Miri on `task_alloc`. Build the crate `lion`: only it needs a
task to be `Send` as a whole, and 50f4195 to 98d62f8 did not build it.

Bugs planted in A, each rejected by Verus where it was planted: freed twice; freed while others
refer to it; freed with the future still in it; freed with a wrong size; the future dropped twice,
polled after it was dropped, or written over the header; the header read after it was moved out;
the operations of another type in the header.

Planted in B, each rejected too: another task than the finished one leaves the list; a task moved
in the list keeps its old index; a woken task is queued twice.

Planted in D, in `lock.rs` and `io_resource.rs`, each rejected: wakers changed without their ghost
copy; a lock made with a wrong constant or a value that is not whole; the permission of another cell;
the cell used after the guard is gone; `get` while the lock is open; a clone, which may panic, while it is open.

What A does not show: that memory is freed at all (Verus lets proof values be dropped), nor what
the axioms and the two leaves claim. The task tests count freed memory, and run under Miri.

## Plan, one commit per line

A. Task memory
1. The vtable becomes `&'static dyn FutureOps`, implemented by a verified generic type. Costs 8 bytes
   per task; not storing `Option` around the future gives some back.
2. `allocate` and `deallocate` are verified on top of vstd's.
3. `poll` and `drop` in place become two small generic leaves for one future of a known type. The
   permission for a pinned future is a type of its own, so verified code cannot move or free it
   before it is dropped.
4. One new trusted step hides the type of the future from its permission and brings it back. It must
   say nothing about the future's *value*: "hiding keeps the value" for every type is
   contradictory, by Cantor's argument.

B. `same_address_same_task` goes away: the proofs name a task by the ID of its state machine
instead of its address. (The first plan was memory that the owner holds exclusively, for vstd's
`is_disjoint`. It would have changed the header, and would not have helped where nobody is the owner.)

C. The current reactor: shared ownership with a checked borrow instead of a raw pointer. Leaving a
runtime restores the previous reactor.

D. `into_parts`, waker data, `lock.rs`, `utility/mutex.rs`, as far as Verus lets us.
