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
use vstd::atomic::{PAtomicU8, PAtomicUsize, PermissionUsize};
use vstd::cell::pcell::PCell;
use vstd::prelude::*;
use vstd::raw_ptr::PointsTo;
use vstd::tokens::InstanceId;
use super::task::{drop_owner, drop_ref, LiveTask, OwnerToken, RefToken, TaskRef};
use super::queues::{SharedQueue, WokenQueue};
use super::task_state::{HeaderPerm, TaskSm};
use super::waker::{with_task_context, WakeQueue};
use super::{PollResult, WakeCtx};

verus! {

pub struct TaskHeader {
  pub n_refs: PAtomicUsize,
  pub vtable: &'static TaskVTable,
  pub ctx: Arc<WakeCtx>,
  /// `TaskState::of` says what it means.
  pub state: PAtomicU8,
  /// Where to queue the task after its poll, if it yielded or was woken here since the poll
  /// started. This and `live_idx` belong to the owner thread, `ctx.thread()`.
  pub again: PCell<Option<WakeQueue>>,
  /// The task's index in `LiveTasks`; meaningless outside it.
  pub live_idx: PCell<usize>,
  pub sm_id: Ghost<InstanceId>,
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

/// Two permissions that coexist and have the same address are for the same allocation: the
/// allocator hands out no address that is in use. (A header is not zero-sized.) Equality
/// includes the pointer's provenance. That is right for a permission that a `TaskSm` stores,
/// which came from `allocate`, but not for one derived through `vstd::raw_ptr::ptr_ref2`.
pub axiom fn same_address_same_task(tracked a: &HeaderPerm, tracked b: &HeaderPerm)
  requires
    a.ptr()@.addr == b.ptr()@.addr,
  ensures
    a == b,
;

/// Allocates header and future together.
#[verifier::external_body]
pub fn allocate<F: Future<Output = ()> + Send + 'static>(
  future: F,
  ctx: Arc<WakeCtx>,
  n_refs: PAtomicUsize,
  state: PAtomicU8,
  again: PCell<Option<WakeQueue>>,
  live_idx: PCell<usize>,
  sm_id: Ghost<InstanceId>,
) -> (r: (*mut TaskHeader, Tracked<HeaderPerm>, Tracked<FuturePerm>))
  ensures
    r.1@.ptr() == r.0,
    r.1@.is_init(),
    r.1@.value().n_refs == n_refs,
    r.1@.value().ctx == ctx,
    r.1@.value().state == state,
    r.1@.value().again == again,
    r.1@.value().live_idx == live_idx,
    r.1@.value().sm_id == sm_id,
    r.2@.fits(r.1@),
    r.2@.pollable(),
{
  let vtable = &TaskCell::<F>::VTABLE;
  let cell = Box::new(TaskCell {
    header: TaskHeader { n_refs, vtable, ctx, state, again, live_idx, sm_id },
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
  ghost sm_id: InstanceId,
  ghost turn: nat,
}

impl Polled {
  pub closed spec fn sm_id(self) -> InstanceId {
    self.sm_id
  }

  pub closed spec fn turn(self) -> nat {
    self.turn
  }
}

/// Polls the future in place. Wakes and yields during the poll arrive through `task`'s own
/// waker and thread-local storage. A panicking poll counts as finished.
#[verifier::external_body]
pub fn poll_future(task: &TaskRef, future: Tracked<&mut FuturePerm>, turn: Tracked<&TaskSm::turn>)
  -> (r: (PollResult<()>, Option<PanicPayload>, Tracked<Polled>))
  requires
    old(future@).ptr() == task.ptr(),
    old(future@).vtable() == task.vtable(),
    old(future@).pollable(),
    turn@.instance_id() == task.sm_id(),
  ensures
    final(future@).ptr() == task.ptr(),
    final(future@).vtable() == task.vtable(),
    r.0 == PollResult::<()>::Ready(()) && final(future@).finished()
      || r.0 == PollResult::<()>::Pending && final(future@).pollable(),
    r.2@.sm_id() == task.sm_id(),
    r.2@.turn() == turn@.value(),
{
  let ptr = task.raw();
  let poll = || with_task_context(task, |cx| unsafe { ((*ptr).vtable.poll)(ptr, cx) });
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
      r.1@.wf(r.0),
      r.0@.addr == self@,
      r.1@.sm_id() == self.sm_id(),
      r.1@.future.pollable(),
  {
    (ManuallyDrop::new(self).ptr, Tracked::assume_new())
  }
}

}

/// Every field access goes through the atomics' own methods, immutable fields, or
/// `TaskShared::local`, which asks for a proof of being on the owner thread. The future is
/// `Send` and has one owner. A waker makes `&TaskRef` available to other threads too.
unsafe impl Send for TaskRef {}
unsafe impl Send for LiveTask {}
/// Likewise: `OwnerThreadOnly` guards its cell, and the pointers in it are `TaskRef`s.
unsafe impl Send for WokenQueue {}
unsafe impl Sync for WokenQueue {}
/// Its lock says which cell the wakers may use, with the lock held. The other cell and `spare`
/// are for the owner thread, see `OwnerThreadOnly`. The pointers in the cells are `TaskRef`s.
unsafe impl Send for SharedQueue {}
unsafe impl Sync for SharedQueue {}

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
