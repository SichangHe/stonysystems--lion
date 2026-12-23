# Raw pointers: what is trusted, and how to prove it
(authored by agents unless marked 🧑)

🧑 "Have safety proofs of all the raw pointer stuff using the latest various mechanisms. Regarding pointers, using the ghost. Stuff, to attract them."

## Every place that trusts a raw pointer or makes up a token

| where | what is trusted |
|---|---|
| executor `task_raw.rs`: `allocate`, `deallocate`, `TaskCell` | header and future are one allocation, header first; it is freed once, by the function for its type |
| `task_raw.rs`: `poll_future`, `drop_future`, `TaskVTable` | the function pointers in the header are for the type of this future; the future is there, is not moved, and nobody else uses it |
| `task_raw.rs`: axiom `same_address_same_task` | two live headers with one address are the same task |
| `task_raw.rs`: `into_parts` (2), `Drop` for `TaskRef` and `LiveTask` | the token made up is the one in the value that goes away |
| `waker.rs`, `tls.rs`: `from_waker_data`, `CURRENT_TASK` | a waker's data pointer stands for one counted reference |
| `waker.rs`: `WakeCtx` (6 leaves) | no pointers; opaque because of a type cycle. `is_here` makes up `IsThread` |
| `task_raw.rs`: `Send`/`Sync` for `TaskRef`, `LiveTask`, `WokenQueue`, `SharedQueue`; `join_handle.rs`: `Send` for `JoinSender` | plain cells are used on the owner thread or under the lock |
| reactor `io_driver.rs`, `handle.rs`, `ext.rs`: `register`, `get`, `deregister` | the address given to epoll is a counted `Arc<IoResource>`; it is given back once |
| reactor `lock.rs`: `get`, `open`, `Drop` | holding the mutex is holding the cell's permission |
| reactor `reactor/enter.rs`: `CURRENT_REACTOR` | the reactor is alive, not moved, and not borrowed elsewhere. **Was false**, Miri showed it; C fixes it |
| utility `mutex.rs` (6 `unsafe`, `Send`, `Sync`) | a guard exists only while the semaphore's one permit is held |
| utility `tcp/stream.rs`, `tcp/listener.rs`, `udp.rs`: `UnsafeCell`, `Send`, `Sync` | one thread at a time uses a socket. **False today** for sockets shared between threads |
| utility `tcp/socket.rs`, `tcp/stream.rs`: file descriptors, `assume_init` | ownership of a descriptor; the kernel filled `n` bytes |
| utility `mpsc.rs`, `notify.rs`, `oneshot.rs`, `semaphore.rs`, `mutex.rs`: `get_unchecked_mut` | the future is not moved out of its pin |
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

Paused on Dec 22 for quota. A is done. C is done, by a commit of the `tokio-parity` branch.

Next steps:

1. Read the benchmark: 824c062 (branch `pointer-proofs-task-only`) against cc33534 is the trait
   object alone, 176a527 against 824c062 the current reactor alone. If the trait object costs
   time, look first at the two checks that abort in `cell_layout` and `allocate`: they should be
   constant, but nobody looked at the machine code.
2. B: take `live_idx` out of `TaskHeader` into a slot of its own between header and future, whose
   `PointsTo` the owner holds exclusively. Then `is_disjoint` on two owners' slots proves that
   their addresses differ. The hard part is the use in `Woken::list`, where neither side is an
   owner; the task's invariant holds its membership in the live set, which must also name the
   task's state machine, not only its address.
3. D, in this order: `utility/mutex.rs`, `into_parts`, waker data, `lock.rs`.

Check with every change: proofs of lion-executor (they build lion-reactor's too), tests of `lion`,
lion-utility and lion-reactor, and Miri on `task_alloc`. Build the crate `lion`: only it needs a
task to be `Send` as a whole, and 50f4195 to 98d62f8 did not build it.

Bugs planted in A, each rejected by Verus where it was planted: freed twice; freed while others
refer to it; freed with the future still in it; freed with a wrong size; the future dropped twice,
polled after it was dropped, or written over the header; the header read after it was moved out;
the operations of another type in the header.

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

B. `same_address_same_task` goes away. The owner of a task gets exclusive memory next to the header
(the slot for its index in the live set), so vstd's `is_disjoint` shows that two owners differ. For
a mere reference, the live set's ghost state says which task has the address.

C. The current reactor: shared ownership with a checked borrow instead of a raw pointer. Leaving a
runtime restores the previous reactor.

D. `into_parts`, waker data, `lock.rs`, `utility/mutex.rs`, as far as Verus lets us.
