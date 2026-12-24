//! A trial, without proofs. The memory of one task, whose future's type only its vtable knows.

use std::cell::UnsafeCell;
use std::future::Future;
use std::panic::{catch_unwind, resume_unwind, AssertUnwindSafe};
use std::pin::Pin;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::task::{Context, Poll};
use super::task::TaskRef;
use super::waker::with_task_context;
use super::WakeCtx;
use crate::tls;

pub const IDLE: u8 = 0;
/// In the queue.
pub const QUEUED: u8 = 1;
/// In a poll, or this poll is not ended yet.
pub const RUNNING: u8 = 2;
/// Woken by another thread, or after the poll: goes into the queue when the poll is ended.
pub const RUNNING_WOKEN: u8 = 3;
/// In the queue for the first time, and not in the live task list.
pub const NEW: u8 = 4;

pub struct TaskHeader {
  /// The owner: see `task`.
  pub word: AtomicU64,
  pub n_refs: AtomicUsize,
  pub vtable: &'static TaskVTable,
  /// Would be the table of all workers.
  pub ctx: Arc<WakeCtx>,
  /// The task's index in `LiveTasks`. The owner's lock guards this and `flags`.
  pub live_idx: UnsafeCell<usize>,
  pub flags: UnsafeCell<u8>,
  /// Whether a wake came that no poll has started after.
  pub woken: AtomicBool,
}

pub struct TaskVTable {
  poll: unsafe fn(*mut TaskHeader, &mut Context<'_>) -> Poll<()>,
  drop_future: unsafe fn(*mut TaskHeader),
  dealloc: unsafe fn(*mut TaskHeader),
}

/// Allocates header and future together.
pub fn allocate<F: Future<Output = ()> + Send + 'static>(
  future: F,
  ctx: Arc<WakeCtx>,
  word: AtomicU64,
  n_refs: usize,
) -> *mut TaskHeader {
  Box::into_raw(Box::new(TaskCell {
    header: TaskHeader {
      word,
      n_refs: AtomicUsize::new(n_refs),
      vtable: &TaskCell::<F>::VTABLE,
      ctx,
      live_idx: UnsafeCell::new(0),
      flags: UnsafeCell::new(NEW),
      woken: AtomicBool::new(false),
    },
    future: UnsafeCell::new(Some(future)),
  }))
  .cast()
}

/// Safety: no reference is left.
pub unsafe fn deallocate(ptr: *mut TaskHeader) {
  unsafe { ((*ptr).vtable.dealloc)(ptr) }
}

/// Drops the future in place. Returns the panic if its destructor panicked.
/// Safety: the caller has a reference, and nobody else uses the future.
pub unsafe fn drop_future(ptr: *mut TaskHeader) -> Option<PanicPayload> {
  catch_unwind(AssertUnwindSafe(|| unsafe { ((*ptr).vtable.drop_future)(ptr) })).err().map(PanicPayload)
}

/// Polls with the task's own waker. Whether it finished, and whether it woke itself meanwhile. A panicking poll
/// counts as finished.
/// Safety: nobody else uses the future.
#[inline(always)]
pub unsafe fn poll_future(task: &TaskRef) -> (bool, bool, Option<PanicPayload>) {
  let ptr = task.raw();
  let poll = || {
    with_task_context(task, |cx| {
      let result = unsafe { ((*ptr).vtable.poll)(ptr, cx) };
      (result.is_ready(), tls::woke_itself())
    })
  };
  match catch_unwind(AssertUnwindSafe(poll)) {
    Ok((is_finished, woke_itself)) => (is_finished, woke_itself, None),
    Err(payload) => (true, false, Some(PanicPayload(payload))),
  }
}

pub struct PanicPayload(Box<dyn std::any::Any + Send>);

impl PanicPayload {
  /// The panic to continue if there may be two. Leaks the other one: dropping it could panic.
  pub fn first(first: Option<Self>, second: Option<Self>) -> Option<Self> {
    if first.is_some() {
      std::mem::forget(second);
      first
    } else {
      second
    }
  }

  pub(crate) fn resume(self) -> ! {
    resume_unwind(self.0)
  }
}

/// Adds one reference. As in `Arc`: leaked references must not overflow the count.
#[inline(always)]
pub fn count_new_ref(n_refs: &AtomicUsize) {
  if n_refs.fetch_add(1, Ordering::SeqCst) > isize::MAX as usize {
    std::process::abort();
  }
}

// SAFETY: a lock guards `flags` and `live_idx`, only the worker uses the future, which is `Send`, and
// the rest is atomic or does not change.
unsafe impl Send for TaskRef {}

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
