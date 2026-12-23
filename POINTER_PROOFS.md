# Raw pointers: what is trusted, and how to prove it
(authored by agents unless marked 🧑)

🧑 "Have safety proofs of all the raw pointer stuff using the latest various mechanisms. Regarding pointers, using the ghost. Stuff, to attract them."

## How many places, Dec 23 2026

Counted once each: a function, axiom, `unsafe impl` or `unsafe` access that relies on a raw pointer, on
memory, or on a proof token that is made up. Tests are left out.

| | n |
|---|---|
| proven by Verus | 10 |
| trusted: Verus cannot check it, reason below | 52 |
| only tested, all in the runtime whose workers take each other's tasks | 15 |

Before, it was 9, 36 and 35. Of those 35: 25 have no `unsafe` any more (next section), 7 are the mutex, whose
condition Verus checks now, and 3 have a reason below. The new places are mostly from what was merged since.

To list them: `git grep -nE "\bunsafe\b|assume_new|axiom fn" -- '*/src/*.rs'`.

### No raw pointer any more: Rust itself checks these

| where | instead |
|---|---|
| sockets: `UnsafeCell`, `Send`, `Sync` (13) | a lock, and calls to the OS through `&` |
| pinned futures in `coop.rs`, `join_handle.rs` (7) | `pin_project_lite`. Its macro has the `unsafe` code and refuses what would move the future. Most async crates use it, Tokio too, and Lion had it already |
| `Notified` (2) | it may be moved, as nothing relies on its place |
| `TcpSocket`: file descriptors (2) | conversions of `socket2` |
| `enter.rs`: the current reactor (1) | the thread-local has a counted reference, not an address |
| `handle.rs`: `OwnReactor`, with `Send` and `Sync` (3) | a list per thread of the runtimes that live there |
| `net/io.rs`: `deregister` (2) | a `Registration` that cannot be copied and that `deregister` uses up: so at most once, and for the right resource. That the source has the number that was registered is compared at run time |

### Proven by Verus

| where | what |
|---|---|
| `task_memory.rs`, `task_raw.rs` | allocating, freeing, and where header and future lie in the allocation (3); poll, drop and free are those for the type of this future (3); no address names two tasks (1) |
| `lock.rs` | `open`, and taking the value out of the cell (2) |
| `mutex.rs`, `semaphore.rs` | whoever reaches the data has the only permit (1) |

### Trusted, and why Verus cannot check it

"Not supported" is what Verus 2026-12-20 answered when it was given such code on Dec 23.

| where | n | what is trusted | why not proven |
|---|---|---|---|
| `task_raw.rs`: `poll_in_place`, `drop_in_place` | 2 | Rust's own poll and drop do what they say. Verified callers show that the future is there and not used elsewhere | using a raw pointer as `&mut` and `catch_unwind` are not supported |
| `task_raw.rs`: `erase`, `into_typed`, `typed` | 3 | hiding the type of a future in its permission, and bringing it back | a permission names its type, and a task list has futures of many types |
| `task_raw.rs`: `into_parts`, `Drop` of `TaskRef` and `LiveTask` | 4 | the token is that of the value that goes away | Rust moves nothing out of a type with a `Drop`; in a `Drop`, Verus lets nobody open an invariant or panic |
| `waker.rs`, `task_raw.rs`, `tls.rs`: waker data | 9 | a waker's pointer stands for one counted reference | `RawWaker`, function pointers and thread-locals are not supported, and anyone may call a waker's functions |
| `waker.rs`: `is_here` | 1 | the caller is on the owner thread | Verus has a thread's identity only from its own, slower call; this one compares a cached ID |
| executor: `Send`, `Sync` | 9 | the type may go to another thread | "Verus does not currently support `unsafe impl` for `Send`" |
| `guarded.rs`: `Send`, `Sync` | 4 | the same, for a mutex's data | the same |
| `guarded.rs`: `get`, `get_mut`, `narrow` | 3 | the pointer is valid while the guard lives. Verus checks that the caller has the only permit | no permission in vstd for unsized data, nor for a part that a closure picks |
| `lock.rs`: `get`, `Drop` | 2 | who holds the mutex has the cell's permission | vstd's invariants lend nothing past a block; `ManuallyDrop::take` is not supported |
| `io_driver.rs`: `get`, `free_released`, `deregister` | 3 | an address that the OS gives back is that of a resource not yet freed | the OS keeps the address, not a token |
| `ext.rs`, `handle.rs`: calls of `deregister` | 2 | once, and with the same source | in `ext.rs` Verus checks it at the caller. In `Registration::deregister` Rust does, see above, but not that the source was open all the time |
| `io_resource.rs`: `set_waker_elsewhere` | 1 | made-up half of a token | the other half is the reactor's, which is on another thread. The memory is safe without it, as a lock guards the wakers |
| `source.rs`: `OsSource` | 2 | a source gives the same open descriptor each time | a promise of mio's types and of the user's |
| `async_fd.rs`: `as_fd` | 1 | the user's descriptor stays open | the same; `BorrowedFd` is not supported |
| `net/io.rs`: `read_into` | 2 | the OS only writes to the buffer, and filled `n` bytes | what a system call does is outside the program; `bytes::BufMut` takes the caller's word |
| `unix.rs`: `getsockopt`, `pipe.rs`: `fcntl` | 2 | the OS writes at most `size` bytes to a local value; reads flags | C functions |
| `signal.rs`: `register` | 1 | what the handler does is allowed in a handler | a rule of the OS: an atomic store and one `write` |
| `process.rs`: `pre_exec` | 1 | nothing here: the caller's promise goes on to `std` | the caller's code |

### Only tested

`lion-executor/src/stealing/`, 15 places: its own task type with waker functions (12), the reactor that moves
to a worker (1), a reference to the shared state (1), the CPU's cycle counter (1). 🧑 "don't. Hurry and write the
proofs yet, because we may throw all that away." Miri runs its tests.

## What the pinned Verus gives (read in its source, not from memory)

- `vstd::raw_ptr::{allocate, deallocate}`: memory comes with `PointsToRaw`, which can be split and
  typed, and `Dealloc`. Freeing takes all of it back. So one allocation can hold a header and a future.
- `Pin`: "The `!Unpin` operations are not specified: their correctness depends on the aliasing
  discipline, which this model does not capture" (`vstd/std_specs/pin.rs`).
- `PointsTo::is_disjoint` needs one of the two permissions exclusively, so it does not give
  `same_address_same_task`, which has only shared ones.
- Trait objects are supported and checked. **Function pointer types are not.** So the vtable can be
  `&'static dyn` a verified trait, with one verified impl per future type. Tried: it verifies.
- `Drop` must not open an invariant or unwind, so the `Drop` glue of a counted pointer stays trusted.
- `Pin::new_unchecked` is only allowed on locals, and there is no `catch_unwind`, `drop_in_place`,
  thread-local or `RawWaker`.
- `ManuallyDrop` has specs, but its `Deref` gives no way to move single fields out.

## State

A to D are done; what is left is trusted for the reasons above. The three axioms came with the proofs of the
task memory. `into_parts` claims only that it returns its own fields.

Cost of A (824c062 against cc33534): spawn and memory per task the same, yield up to 0.5 ns more,
about 4% more CPU per sleep. It is not extra work: with 50 sleeping tasks on a simulated clock,
a sleep takes 948 instructions before and 955 after, as much more as a yield does. The rest is
then how code or data lie in memory; nobody has looked further.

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
