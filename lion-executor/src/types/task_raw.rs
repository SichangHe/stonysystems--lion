#![cfg_attr(verus_keep_ghost, verus::trusted)]
//! The trusted leaves under `task`: the memory of one task, whose future's type only its
//! vtable knows, and the glue for things Verus cannot express (`Drop`, raw wakers).

use std::cell::UnsafeCell;
use std::future::Future;
use std::mem::ManuallyDrop;
use std::panic::{catch_unwind, resume_unwind, AssertUnwindSafe};
use std::pin::Pin;
use std::sync::Arc;
use std::task::{Context, Poll};
use vstd::atomic::{PAtomicU64, PAtomicUsize, PermissionUsize};
use vstd::cell::pcell::PCell;
use vstd::prelude::*;
use vstd::raw_ptr::PointsTo;
use vstd::tokens::InstanceId;
use super::task::{drop_owner, drop_ref, LiveTask, OwnerToken, RefToken, TaskRef};
use super::queues::WokenQueue;
use super::task_state::{Flags, HeaderPerm, TaskShared, TaskSm};
use crate::crew::before_poll;
#[cfg(feature = "steal-stats")]
use super::task_state::owner_in;
use super::waker::with_task_context;
use super::table::Table;
use super::{PollResult, TID};

verus! {

pub struct TaskHeader {
  pub n_refs: PAtomicUsize,
  pub vtable: &'static TaskVTable,
  /// All workers of the runtime. The word says which of them has the task.
  pub ctx: Arc<Table>,
  /// Whose queue a wake must go to, if it has anything to do: see `task_state::Word`.
  pub word: PAtomicU64,
  /// The lock of the queue in `ctx` guards this and the next.
  pub flags: PCell<Flags>,
  /// The task's index in the live task list.
  pub live_idx: PCell<usize>,
  /// The ID of the task's ghost state, `TaskSm`, which issues the tokens about the task.
  pub ticket_issuer: Ghost<InstanceId>,
  /// How the logs name the task. No other task of its executor has this ID.
  pub id: Ghost<TID>,
}

#[verifier::external_body]
pub struct TaskVTable {
  poll: unsafe fn(*mut TaskHeader, &mut Context<'_>) -> Poll<()>,
  drop_future: unsafe fn(*mut TaskHeader),
  dealloc: unsafe fn(*mut TaskHeader),
}

/// The right to use the future stored behind the header at `ptr()`.
#[verifier::external_body]
pub tracked struct FuturePerm {
  no_copy: vstd::prelude::NoCopy,
}

impl FuturePerm {
  pub uninterp spec fn ptr(&self) -> *mut TaskHeader;

  /// The only vtable that knows this future's type.
  pub uninterp spec fn vtable(&self) -> &'static TaskVTable;

  pub open spec fn fits(&self, header: HeaderPerm) -> bool {
    self.ptr() == header.ptr() && self.vtable() == header.value().vtable
  }

  /// The future is there and has not finished.
  pub uninterp spec fn pollable(&self) -> bool;

  /// The future returned `Ready` or panicked.
  pub uninterp spec fn finished(&self) -> bool;
}

/// Allocates header and future together.
#[verifier::external_body]
pub fn allocate<F: Future<Output = ()> + Send + 'static>(
  future: F,
  ctx: Arc<Table>,
  n_refs: PAtomicUsize,
  word: PAtomicU64,
  flags: PCell<Flags>,
  live_idx: PCell<usize>,
  ticket_issuer: Ghost<InstanceId>,
  id: Ghost<TID>,
) -> (r: (*mut TaskHeader, Tracked<HeaderPerm>, Tracked<FuturePerm>))
  ensures
    r.1@.ptr() == r.0,
    r.1@.is_init(),
    r.1@.value().n_refs == n_refs,
    r.1@.value().ctx == ctx,
    r.1@.value().word == word,
    r.1@.value().flags == flags,
    r.1@.value().live_idx == live_idx,
    r.1@.value().ticket_issuer == ticket_issuer,
    r.1@.value().id == id,
    r.2@.fits(r.1@),
    r.2@.pollable(),
{
  let vtable = &TaskCell::<F>::VTABLE;
  #[cfg(feature = "steal-stats")]
  let born = owner_in(word.load(Tracked::assume_new()));
  #[cfg(feature = "steal-stats")]
  crate::steal_stats::spawned(crate::current::with_current(|entry| entry.is_some_and(|e| e.is_worker())));
  let cell = Box::new(TaskCell {
    header: TaskHeader { n_refs, vtable, ctx, word, flags, live_idx, ticket_issuer, id },
    #[cfg(feature = "steal-stats")]
    born,
    future: UnsafeCell::new(Some(future)),
  });
  (Box::into_raw(cell).cast(), Tracked::assume_new(), Tracked::assume_new())
}

/// Frees header and future together, dropping the future if it is still there.
#[verifier::external_body]
pub fn deallocate(ptr: *mut TaskHeader, header: Tracked<HeaderPerm>, future: Tracked<FuturePerm>)
  requires
    header@.ptr() == ptr,
    header@.is_init(),
    future@.fits(header@),
{
  unsafe { ((*ptr).vtable.dealloc)(ptr) }
}

/// Drops the future in place. Returns the panic if its destructor panicked.
#[verifier::external_body]
pub fn drop_future(ptr: *mut TaskHeader, header: Tracked<&HeaderPerm>, future: Tracked<&mut FuturePerm>)
  -> (r: Option<PanicPayload>)
  requires
    header@.ptr() == ptr,
    header@.is_init(),
    old(future@).fits(*header@),
  ensures
    final(future@).fits(*header@),
{
  catch_unwind(AssertUnwindSafe(|| unsafe { ((*ptr).vtable.drop_future)(ptr) })).err().map(PanicPayload)
}

/// Shows that a task's future was polled during the task's turn number `turn()`. Only
/// `poll_future` makes one.
pub tracked struct Polled {
  ghost ticket_issuer: InstanceId,
  ghost turn: nat,
}

impl Polled {
  pub closed spec fn ticket_issuer(self) -> InstanceId {
    self.ticket_issuer
  }

  pub closed spec fn turn(self) -> nat {
    self.turn
  }
}

/// Polls the future in place. Wakes and yields during the poll arrive through the task's own
/// waker and thread-local storage. A panicking poll counts as finished.
///
/// The memory stays during the whole call, even if all wakers go meanwhile: `owner` is a reference of its own, which the count
/// includes (`TaskSm::count_equals_references`). Only `TaskSm::retire` gives it up, and needs the token
/// itself, which the caller lends to this call.
#[verifier::external_body]
pub fn poll_future(
  ptr: *mut TaskHeader,
  shared: Tracked<&TaskShared>,
  owner: Tracked<&TaskSm::owner>,
  accepted: Tracked<&TaskSm::accepted>,
  future: Tracked<&mut FuturePerm>,
  turn: Tracked<&TaskSm::turn>,
)
  -> (r: (PollResult<()>, Option<PanicPayload>, Tracked<Polled>))
  requires
    owner@.value().ptr() == ptr,
    shared@.wf(owner@.value()),
    owner@.instance_id() == shared@.sm.id(),
    old(future@).fits(owner@.value()),
    old(future@).pollable(),
    turn@.instance_id() == owner@.instance_id(),
    // Its wakers may be used from now on: see `TaskRef::wake`.
    accepted@.instance_id() == owner@.instance_id(),
  ensures
    final(future@).fits(owner@.value()),
    r.0 == PollResult::<()>::Ready(()) && final(future@).finished()
      || r.0 == PollResult::<()>::Pending && final(future@).pollable(),
    r.2@.ticket_issuer() == owner@.instance_id(),
    r.2@.turn() == turn@.value(),
{
  // Not counted, and never dropped: `owner` keeps the task.
  let task = ManuallyDrop::new(TaskRef::from_raw(ptr, Tracked::assume_new()));
  // Not for `block_on`'s future: that is polled after each tick, also if the worker found no task.
  // This thread holds no lock of a queue here: `next_task` and `put_loot` let go of it before they give the task.
  before_poll(|limit| {
    #[cfg(feature = "steal-stats")]
    let start = std::time::Instant::now();
    let r = task.header().ctx.has_waiting(limit);
    #[cfg(feature = "steal-stats")]
    crate::steal_stats::looked_before_poll(start);
    r
  });
  #[cfg(feature = "steal-stats")]
  crate::steal_stats::polled(owner_in(task.header().word.load(Tracked::assume_new())), unsafe { (*ptr.cast::<TaskCell<()>>()).born });
  let poll = || with_task_context(&task, |cx| unsafe { ((*ptr).vtable.poll)(ptr, cx) });
  match catch_unwind(AssertUnwindSafe(poll)) {
    Ok(result) => (result.into(), None, Tracked::assume_new()),
    Err(payload) => (PollResult::Ready(()), Some(PanicPayload(payload)), Tracked::assume_new()),
  }
}

#[verifier::external_body]
pub struct PanicPayload(Box<dyn std::any::Any + Send>);

impl PanicPayload {
  /// The panic to continue if there may be two. Leaks the other one: dropping it could panic.
  #[verifier::external_body]
  pub fn first(first: Option<Self>, second: Option<Self>) -> Option<Self>
  {
    if first.is_some() {
      std::mem::forget(second);
      first
    } else {
      second
    }
  }

  /// Continues a panic caught in a future. Verified code uses `Executor::continue_panic`.
  #[verifier::external]
  pub(crate) fn resume(self) -> ! {
    resume_unwind(self.0)
  }
}

/// Adds one reference. As in `Arc`: leaked references must not overflow the count into a use
/// after free, so abort long before that. The gap up to `usize::MAX` cannot fill up, since
/// that would take more than `isize::MAX` threads inside this function.
#[verifier::external_body]
#[verifier::atomic]
#[inline(always)]
pub fn count_new_ref(n_refs: &PAtomicUsize, perm: Tracked<&mut PermissionUsize>)
  requires
    old(perm@).id() == n_refs.id(),
  ensures
    final(perm@).id() == n_refs.id(),
    final(perm@).value() == old(perm@).value() + 1,
  opens_invariants none
  no_unwind
{
  if n_refs.fetch_add_wrapping(perm, 1) > isize::MAX as usize {
    std::process::abort();
  }
}

impl TaskRef {
  /// Takes the reference out without dropping it.
  #[verifier::external_body]
  #[inline(always)]
  pub(super) fn into_parts(self) -> (r: (*mut TaskHeader, Tracked<RefToken>))
    ensures
      r.1@.wf(r.0),
      r.0 == self.ptr(),
      r.1@ == self.ref_token(),
  {
    (ManuallyDrop::new(self).raw(), Tracked::assume_new())
  }
}

impl LiveTask {
  /// Takes the owner's reference out without dropping it.
  #[verifier::external_body]
  pub(super) fn into_parts(self) -> (r: (*mut TaskHeader, Tracked<OwnerToken>))
    ensures
      r.0 == self.ptr,
      r.1@ == self.token@,
  {
    (ManuallyDrop::new(self).ptr, Tracked::assume_new())
  }
}

}

/// Every field access goes through the atomics' own methods, immutable fields, or
/// a `PCell`, which asks for a permission that only the holder of the queue's lock has. The future is
/// `Send` and has one owner. A waker makes `&TaskRef` available to other threads too.
unsafe impl Send for TaskRef {}
unsafe impl Send for LiveTask {}
/// Likewise: its lock guards its cells, and the pointers in them stand for references and futures as in `LiveTask`.
unsafe impl Send for WokenQueue {}
unsafe impl Sync for WokenQueue {}

// Verus does not let a `drop` open invariants, so these hand over to verified functions,
// each with the token of the value that is going away.
impl Drop for TaskRef {
  fn drop(&mut self) {
    drop_ref(self.raw(), Tracked::assume_new())
  }
}

impl Drop for LiveTask {
  fn drop(&mut self) {
    if let Some(payload) = drop_owner(self.ptr, Tracked::assume_new()) {
      payload.resume();
    }
  }
}

/// A waker's data pointer stands for one `TaskRef`.
impl TaskRef {
  /// Safety: `data` is a waker's, whose reference this takes over. To only borrow the
  /// reference, wrap the result in `ManuallyDrop`.
  pub(crate) unsafe fn from_waker_data(data: *const ()) -> Self {
    TaskRef::from_raw(data as *mut TaskHeader, Tracked::assume_new())
  }
}

/// `header` must stay first: a `TaskHeader` pointer is also the `TaskCell` pointer.
#[repr(C)]
struct TaskCell<F> {
  header: TaskHeader,
  /// The worker whose queue the task joined first.
  #[cfg(feature = "steal-stats")]
  born: u16,
  /// `None` once finished.
  future: UnsafeCell<Option<F>>,
}

impl<F: Future<Output = ()>> TaskCell<F> {
  const VTABLE: TaskVTable = TaskVTable {
    poll: Self::poll,
    drop_future: Self::drop_future,
    dealloc: Self::dealloc,
  };

  /// Safety: `ptr` is a live `TaskCell<F>`, and nothing else accesses its future
  /// during the call. The future is never moved: it is only dropped in place.
  unsafe fn poll(ptr: *mut TaskHeader, cx: &mut Context<'_>) -> Poll<()> {
    let future = unsafe { &mut *(*ptr.cast::<Self>()).future.get() };
    unsafe { Pin::new_unchecked(future.as_mut().expect("polled a finished task")) }.poll(cx)
  }

  /// Safety: as for `poll`.
  unsafe fn drop_future(ptr: *mut TaskHeader) {
    unsafe { *(*ptr.cast::<Self>()).future.get() = None }
  }

  /// Safety: `ptr` came from `allocate::<F>` and no reference is left.
  unsafe fn dealloc(ptr: *mut TaskHeader) {
    drop(unsafe { Box::from_raw(ptr.cast::<Self>()) })
  }
}
