#![cfg_attr(verus_keep_ghost, verus::trusted)]
//! 🧑 "we should put the task and the future in the same allocation"
//! One system allocation per task, shared through a hand-written reference count.
//!
//! `TaskCell<F>` holds the count, the flags the executor needs, and the future.
//! `TaskRef` is a thin counted pointer to it; queues, wakers, and the executor's
//! live set all hold `TaskRef`s.
//!
//! Which thread may touch what:
//! - `n_refs`: any thread, atomically.
//! - `ctx`, `vtable`: immutable after construction.
//! - `notified`, `live_idx`, `future`: only the owner thread (`ctx.thread_id`),
//!   from injection until the future is dropped. A task that was never injected
//!   has no waker, so its single `TaskRef` is the only access path.
//! - deallocation: whichever thread drops the last `TaskRef`. The live set keeps one
//!   until the future is dropped, so another thread never drops an injected future.

use std::cell::{Cell, UnsafeCell};
use std::future::Future;
use std::ops::Deref;
use std::pin::Pin;
use std::ptr::NonNull;
use std::sync::atomic::{fence, AtomicUsize, Ordering};
use std::sync::Arc;
use std::task::{Context, Poll};
use super::waker::{with_task_context, WakeCtx};
use super::PollResult;
use vstd::prelude::*;

verus! {

#[verifier::external_body]
pub struct TaskRef {
  pub(crate) ptr: NonNull<TaskHeader>,
}

// The allocation's address. Unique among tasks some `TaskRef` still points to;
// the allocator may reuse it afterwards.
impl View for TaskRef {
  type V = nat;

  uninterp spec fn view(&self) -> nat;
}

} // end verus!

/// `live_idx` of a task outside every live set: not injected yet, finished, or
/// the stand-in for `block_on`'s future.
pub(crate) const NOT_LIVE: usize = usize::MAX;

pub struct TaskHeader {
  n_refs: AtomicUsize,
  vtable: &'static TaskVTable,
  pub(crate) ctx: Arc<WakeCtx>,
  /// Set while a wake is queued, so that further wakes do not queue it again.
  pub(crate) notified: Cell<bool>,
  pub(crate) live_idx: Cell<usize>,
}

/// `header` must stay first: a `TaskHeader` pointer is also the `TaskCell` pointer.
#[repr(C)]
struct TaskCell<F> {
  header: TaskHeader,
  /// `None` once finished.
  future: UnsafeCell<Option<F>>,
}

struct TaskVTable {
  poll: unsafe fn(NonNull<TaskHeader>, &mut Context<'_>) -> Poll<()>,
  drop_future: unsafe fn(NonNull<TaskHeader>),
  dealloc: unsafe fn(NonNull<TaskHeader>),
}

impl<F: Future<Output = ()>> TaskCell<F> {
  const VTABLE: TaskVTable = TaskVTable {
    poll: Self::poll,
    drop_future: Self::drop_future,
    dealloc: Self::dealloc,
  };

  /// Safety: `ptr` is a live `TaskCell<F>`, and nothing else accesses its future
  /// during the call. The future is never moved: it is only dropped in place.
  unsafe fn poll(ptr: NonNull<TaskHeader>, cx: &mut Context<'_>) -> Poll<()> {
    let future = unsafe { &mut *ptr.cast::<Self>().as_ref().future.get() };
    unsafe { Pin::new_unchecked(future.as_mut().expect("polled a finished task")) }.poll(cx)
  }

  /// Safety: as for `poll`.
  unsafe fn drop_future(ptr: NonNull<TaskHeader>) {
    unsafe { *ptr.cast::<Self>().as_ref().future.get() = None }
  }

  /// Safety: `ptr` came from `TaskRef::new::<F>` and no `TaskRef` is left.
  unsafe fn dealloc(ptr: NonNull<TaskHeader>) {
    drop(unsafe { Box::from_raw(ptr.cast::<Self>().as_ptr()) })
  }
}

/// Safety: see the access rules at the top; `TaskRef::new` requires the future to be `Send`.
unsafe impl Send for TaskRef {}

impl TaskRef {
  pub(crate) fn new<F: Future<Output = ()> + Send + 'static>(future: F, ctx: Arc<WakeCtx>) -> Self {
    let cell = Box::new(TaskCell {
      header: TaskHeader {
        n_refs: AtomicUsize::new(1),
        vtable: &TaskCell::<F>::VTABLE,
        ctx,
        notified: Cell::new(false),
        live_idx: Cell::new(NOT_LIVE),
      },
      future: UnsafeCell::new(Some(future)),
    });
    TaskRef { ptr: NonNull::from(Box::leak(cell)).cast() }
  }
}

impl Deref for TaskRef {
  type Target = TaskHeader;

  fn deref(&self) -> &TaskHeader {
    unsafe { self.ptr.as_ref() }
  }
}

impl Clone for TaskRef {
  fn clone(&self) -> Self {
    let n_refs = self.n_refs.fetch_add(1, Ordering::Relaxed);
    // As in `Arc`: leaked references must not overflow the count into a use after free.
    if n_refs > isize::MAX as usize {
      std::process::abort();
    }
    TaskRef { ptr: self.ptr }
  }
}

impl Drop for TaskRef {
  fn drop(&mut self) {
    let n_refs = self.n_refs.fetch_sub(1, Ordering::Release);
    if n_refs == 1 {
      fence(Ordering::Acquire);
      unsafe { (self.vtable.dealloc)(self.ptr) }
    }
  }
}

/// The live set's reference to a task. Dropping it drops the task's future at once, even if
/// other references remain: a future that stores its own waker would otherwise keep itself
/// alive.
struct LiveTask(TaskRef);

impl Drop for LiveTask {
  fn drop(&mut self) {
    self.0.live_idx.set(NOT_LIVE);
    // Safety: `LiveTasks` stays on the owner thread, and `&mut self` is needed both to
    // poll and to drop its tasks.
    unsafe { (self.0.vtable.drop_future)(self.0.ptr) }
  }
}

/// The injected, unfinished tasks of one executor. Dropping it drops their futures.
pub struct LiveTasks {
  pub(crate) ctx: Arc<WakeCtx>,
  /// The task at index `i` has `live_idx == i`.
  tasks: Vec<LiveTask>,
  /// Tasks may only be polled on the owner thread, so the executor must stay there.
  _not_send: std::marker::PhantomData<*const ()>,
}

impl LiveTasks {
  pub(crate) fn new(ctx: Arc<WakeCtx>) -> Self {
    LiveTasks { ctx, tasks: Vec::new(), _not_send: std::marker::PhantomData }
  }

  /// False also for a live task of another executor on this thread, which can show up
  /// here because the wake queues are per thread.
  pub(crate) fn contains(&self, task: &TaskRef) -> bool {
    Arc::ptr_eq(&self.ctx, &task.ctx) && task.live_idx.get() != NOT_LIVE
  }

  pub(crate) fn insert(&mut self, task: TaskRef) {
    debug_assert!(task.live_idx.get() == NOT_LIVE);
    task.live_idx.set(self.tasks.len());
    self.tasks.push(LiveTask(task));
  }

  /// Polls a contained task in place. `&mut self` keeps a poll from nesting inside another.
  pub(crate) fn poll(&mut self, task: &TaskRef) -> PollResult<()> {
    /// Finishes the task if its poll panics, so that it is never polled again.
    struct FinishOnUnwind<'a>(&'a mut LiveTasks, &'a TaskRef);
    impl Drop for FinishOnUnwind<'_> {
      fn drop(&mut self) {
        self.0.finish(self.1);
      }
    }
    assert!(self.contains(task));
    let guard = FinishOnUnwind(self, task);
    let result = with_task_context(task, |cx| unsafe { (task.vtable.poll)(task.ptr, cx) });
    std::mem::forget(guard);
    result.into()
  }

  /// Takes out a contained task and drops its future.
  pub(crate) fn finish(&mut self, task: &TaskRef) {
    assert!(self.contains(task));
    let idx = task.live_idx.get();
    let _finished = self.tasks.swap_remove(idx);
    if let Some(moved) = self.tasks.get(idx) {
      moved.0.live_idx.set(idx);
    }
  }
}
