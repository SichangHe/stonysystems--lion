#![cfg_attr(verus_keep_ghost, verus::trusted)]
//! The trusted leaves under `task` and `task_memory`: polling and dropping one future of a known
//! type, hiding that type from the proofs and bringing it back, and the glue for things Verus
//! cannot express (`Drop`, raw wakers).

use std::future::Future;
use std::mem::ManuallyDrop;
use std::panic::{catch_unwind, resume_unwind, AssertUnwindSafe};
use std::pin::Pin;
use std::sync::Arc;
use std::task::{Context, Poll};
use vstd::atomic::{PAtomicU8, PAtomicUsize, PermissionUsize};
use vstd::cell::pcell::PCell;
use vstd::prelude::*;
use vstd::raw_ptr::{Dealloc, PointsTo, PointsToRaw};
use vstd::tokens::InstanceId;
use super::task::{drop_owner, drop_ref, LiveTask, OwnerToken, RefToken, TaskRef};
use super::queues::{SharedQueue, WokenQueue};
use super::task_memory::FutureOps;
use super::task_state::HeaderPerm;
use super::waker::WakeQueue;
use super::{PollResult, WakeCtx};

verus! {

pub struct TaskHeader {
  pub n_refs: PAtomicUsize,
  /// For the type of the future behind this header.
  pub ops: &'static dyn FutureOps,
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

pub assume_specification[ std::process::abort ]() -> !;

/// Stands for a type in the proofs. Nothing says that two types differ here, so code that mixes
/// them up does not verify.
pub ghost struct FutureType(int);

pub uninterp spec fn future_type<F>() -> FutureType;

/// Permission for a future that must not move until it is dropped. Gives nobody the
/// `PointsTo` while the future is there.
pub tracked struct Pinned<F> {
  tracked perm: PointsTo<F>,
}

impl<F> Pinned<F> {
  pub closed spec fn ptr(self) -> *mut F {
    self.perm.ptr()
  }

  /// The future is not dropped.
  pub closed spec fn is_init(self) -> bool {
    self.perm.is_init()
  }

  pub proof fn new(tracked perm: PointsTo<F>) -> (tracked r: Self)
    ensures
      r.ptr() == perm.ptr(),
      r.is_init() == perm.is_init(),
  {
    Pinned { perm }
  }

  pub proof fn unpin(tracked self) -> (tracked r: PointsTo<F>)
    requires !self.is_init(),
    ensures
      r.ptr() == self.ptr(),
      r.is_uninit(),
  {
    self.perm
  }
}

/// Polls the future in place. A panic counts as `Ready` and is returned.
#[verifier::external_body]
#[inline(always)]
pub fn poll_in_place<F: Future<Output = ()>>(ptr: *mut F, future: Tracked<&mut Pinned<F>>, cx: &mut Context<'_>)
  -> (r: (PollResult<()>, Option<PanicPayload>))
  requires
    old(future@).ptr() == ptr,
    old(future@).is_init(),
  ensures
    *final(future@) == *old(future@),
    !(r.0 is Invalid),
{
  // SAFETY: the permission is for a future that is there, and that only drops in place.
  match catch_unwind(AssertUnwindSafe(|| unsafe { Pin::new_unchecked(&mut *ptr) }.poll(cx))) {
    Ok(result) => (result.into(), None),
    Err(payload) => (PollResult::Ready(()), Some(PanicPayload(payload))),
  }
}

/// Drops the future in place. Returns the panic if its destructor panicked.
#[verifier::external_body]
#[inline(always)]
pub fn drop_in_place<F>(ptr: *mut F, future: Tracked<&mut Pinned<F>>) -> (r: Option<PanicPayload>)
  requires
    old(future@).ptr() == ptr,
    old(future@).is_init(),
  ensures
    final(future@).ptr() == ptr,
    !final(future@).is_init(),
{
  // SAFETY: as for `poll_in_place`.
  catch_unwind(AssertUnwindSafe(|| unsafe { std::ptr::drop_in_place(ptr) })).err().map(PanicPayload)
}

/// All of a task's allocation but the header, when the type of the future is known.
pub tracked struct FutureMemory<F> {
  /// Where the header is.
  pub ghost base: *mut u8,
  pub tracked future: Pinned<F>,
  /// Padding.
  pub tracked rest: PointsToRaw,
  pub tracked dealloc: Dealloc,
  /// The future returned `Ready` or panicked.
  pub ghost returned: bool,
}

/// A `FutureMemory` whose type is hidden.
#[verifier::external_body]
pub tracked struct FuturePerm {
  no_copy: vstd::prelude::NoCopy,
}

impl FuturePerm {
  pub uninterp spec fn base(&self) -> *mut u8;

  pub uninterp spec fn future_type(&self) -> FutureType;

  /// The future is dropped, but its memory not yet freed.
  pub uninterp spec fn dropped(&self) -> bool;

  /// The future returned `Ready` or panicked.
  pub uninterp spec fn returned(&self) -> bool;

  /// The same, and it is still to be dropped.
  pub open spec fn finished(&self) -> bool {
    self.returned() && !self.dropped()
  }

  /// The future is there and has not finished.
  pub open spec fn pollable(&self) -> bool {
    !self.returned() && !self.dropped()
  }

  pub open spec fn is_at(&self, base: *mut u8, future_type: FutureType) -> bool {
    self.base() == base && self.future_type() == future_type
  }

  pub open spec fn fits(&self, header: HeaderPerm) -> bool {
    &&& self.is_at(header.ptr() as *mut u8, header.value().ops.future_type())
    &&& header.value().ops.header_size() == vstd::layout::size_of::<TaskHeader>()
  }

  /// Says nothing of the future's value. That it is kept, for every type, would be a
  /// contradiction: a "future" could hold a ghost predicate over all `FuturePerm`s, of which
  /// there are more than `FuturePerm`s.
  pub open spec fn hides<F>(&self, memory: FutureMemory<F>) -> bool {
    &&& self.is_at(memory.base, future_type::<F>())
    &&& self.dropped() == !memory.future.is_init()
    &&& self.returned() == memory.returned
    &&& memory.wf()
  }

  /// `Send`, since `FuturePerm` is, and `'static`, since `FutureType` does not name lifetimes.
  pub axiom fn erase<F: Send + 'static>(tracked memory: FutureMemory<F>) -> (tracked r: Self)
    requires memory.wf(),
    ensures r.hides(memory),
  ;

  pub axiom fn into_typed<F: Send + 'static>(tracked self) -> (tracked r: FutureMemory<F>)
    requires self.future_type() == future_type::<F>(),
    ensures self.hides(r),
  ;

  pub axiom fn typed<F: Send + 'static>(tracked &mut self) -> (tracked r: &mut FutureMemory<F>)
    requires old(self).future_type() == future_type::<F>(),
    ensures
      old(self).hides(*r),
      final(r).wf() ==> final(self).hides(*final(r)),
  ;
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

// Trusted, though each only returns the value's own fields: Rust moves no field, not even a proof,
// out of a type with a `Drop`, and the `Drop`s below are what makes the count right. That the
// token fits the pointer is not claimed here; it is what the types' invariants say.
impl TaskRef {
  /// Takes the reference out without dropping it.
  #[verifier::external_body]
  #[inline(always)]
  pub(super) fn into_parts(self) -> (r: (*mut TaskHeader, Tracked<RefToken>))
    ensures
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

// Verus does not let a `drop` open invariants or panic, so these hand over to verified functions,
// each with the token of the value that is going away. The type's invariant is what they require.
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
/// Trusted, since a token cannot travel with it: `RawWaker` holds a bare pointer and a table of
/// function pointers. Verus has no function pointers and no specs for `RawWaker`, and anyone may
/// call a waker's functions, so nothing could check at the call that the token is right.
impl TaskRef {
  /// Safety: `data` is a waker's, whose reference this takes over. To only borrow the
  /// reference, wrap the result in `ManuallyDrop`.
  pub(crate) unsafe fn from_waker_data(data: *const ()) -> Self {
    TaskRef::from_raw(data as *mut TaskHeader, Tracked::assume_new())
  }
}
