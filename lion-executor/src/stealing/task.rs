//! One task of a stealing runtime. Its state word works as in `types/task_state.rs`: whoever
//! makes it `WOKEN` from idle has the task's only ticket and must queue it, and only the ticket's
//! holder may poll. A queue entry is a reference and the ticket. Nothing here is proven.

use super::Shared;
use std::any::Any;
use std::cell::{Cell, UnsafeCell};
use std::future::Future;
use std::mem::ManuallyDrop;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::pin::Pin;
use std::sync::atomic::{AtomicU8, AtomicUsize, Ordering::SeqCst};
use std::sync::Arc;
use std::task::{Context, Poll, RawWaker, RawWakerVTable, Waker};

/// 0 is idle. `RUNNING | WOKEN`: woken since the poll started, so it is to be queued again.
const WOKEN: u8 = 1;
const RUNNING: u8 = 2;
/// For good; `WOKEN` may be set as well.
const FINISHED: u8 = 4;

pub(super) type TaskRef = Arc<Task<dyn Future<Output = ()> + Send>>;

pub(super) struct Task<F: ?Sized> {
  state: AtomicU8,
  /// The index in `Shared::live`. Small, to fit beside `state`: with 8 more bytes per task, glibc
  /// was much slower at freeing tasks that another thread had spawned.
  pub(super) live_part: u32,
  /// The index in that part's `tasks`. Used only with its lock held.
  pub(super) live_idx: AtomicUsize,
  pub(super) shared: Arc<Shared>,
  waker_vtable: &'static RawWakerVTable,
  /// Dropped when the task finishes, which every task does before its last reference is gone:
  /// `Live` holds one until then.
  future: UnsafeCell<ManuallyDrop<F>>,
}

/// The ticket's holder alone uses `future`, which may move between threads.
unsafe impl<F: ?Sized + Send> Send for Task<F> {}
unsafe impl<F: ?Sized + Send> Sync for Task<F> {}

/// What a poll that did not finish the task means for its ticket.
pub(super) enum AfterPoll {
  /// The ticket is gone.
  Idle,
  /// The task yielded or was woken: the ticket is still there, so queue it.
  Queue(TaskRef),
  /// The future is gone.
  Finished(TaskRef),
}

/// A woken task: the caller has its ticket.
pub(super) fn new<F: Future<Output = ()> + Send + 'static>(
  future: F,
  shared: Arc<Shared>,
  live_part: usize,
) -> TaskRef {
  Arc::new(Task {
    state: AtomicU8::new(WOKEN),
    live_part: live_part as u32,
    live_idx: AtomicUsize::new(usize::MAX),
    shared,
    waker_vtable: Task::<F>::WAKER,
    future: UnsafeCell::new(ManuallyDrop::new(future)),
  })
}

impl Task<dyn Future<Output = ()> + Send> {
  /// Polls the task. The caller has the ticket.
  pub(super) fn poll(self: Arc<Self>) -> AfterPoll {
    // Reads as well, so as to see what those wrote who set `WOKEN`, and who polled it last.
    let old = self.state.swap(RUNNING, SeqCst);
    debug_assert_eq!(old, WOKEN);
    // Borrows this reference, so that a task that stores no waker leaves the count alone.
    let raw = RawWaker::new(Arc::as_ptr(&self).cast(), self.waker_vtable);
    let waker = ManuallyDrop::new(unsafe { Waker::from_raw(raw) });
    let mut has_yielded = false;
    let result = catch_unwind(AssertUnwindSafe(|| {
      let (result, y) = with_context(&waker, |cx| {
        unsafe { Pin::new_unchecked(&mut **self.future.get()) }.poll(cx)
      });
      has_yielded = y;
      result
    }));
    match result {
      Ok(Poll::Pending) => {
        if !has_yielded && self.state.compare_exchange(RUNNING, 0, SeqCst, SeqCst).is_ok() {
          return AfterPoll::Idle;
        }
        // Reads as well, as above.
        self.state.swap(WOKEN, SeqCst);
        AfterPoll::Queue(self)
      }
      Ok(Poll::Ready(())) => {
        self.finish();
        AfterPoll::Finished(self)
      }
      Err(panic) => {
        self.finish();
        drop_quietly(panic);
        AfterPoll::Finished(self)
      }
    }
  }

  /// Ends the task: no wake queues it any more. The caller has the ticket, or knows that no
  /// thread polls any more.
  pub(super) fn finish(&self) {
    if self.state.swap(FINISHED, SeqCst) & FINISHED == 0 {
      let dropped =
        catch_unwind(AssertUnwindSafe(|| unsafe { ManuallyDrop::drop(&mut *self.future.get()) }));
      if let Err(panic) = dropped {
        drop_quietly(panic);
      }
    }
  }

  /// Notes a wake. Returns whether the task was idle: then the caller has its ticket now.
  /// This writes even if the task is woken already: only then does its next poll see what the
  /// caller wrote before.
  pub(super) fn note_wake(&self) -> bool {
    self.state.fetch_or(WOKEN, SeqCst) == 0
  }
}

/// A panic's payload may panic when dropped.
pub(super) fn drop_quietly(panic: Box<dyn Any + Send>) {
  if let Err(another) = catch_unwind(AssertUnwindSafe(|| drop(panic))) {
    std::mem::forget(another);
  }
}

/// A waker's data pointer is from `Arc::into_raw` or, for the one in `poll`, `Arc::as_ptr`.
impl<F: Future<Output = ()> + Send + 'static> Task<F> {
  const WAKER: &'static RawWakerVTable =
    &RawWakerVTable::new(Self::clone, Self::wake, Self::wake_by_ref, Self::drop);

  unsafe fn clone(data: *const ()) -> RawWaker {
    unsafe { Arc::increment_strong_count(data.cast::<Self>()) };
    RawWaker::new(data, Self::WAKER)
  }

  unsafe fn wake(data: *const ()) {
    let task: TaskRef = unsafe { Arc::from_raw(data.cast::<Self>()) };
    if task.note_wake() {
      Shared::queue(task);
    }
  }

  unsafe fn wake_by_ref(data: *const ()) {
    let task: ManuallyDrop<TaskRef> = ManuallyDrop::new(unsafe { Arc::from_raw(data.cast::<Self>()) });
    if task.note_wake() {
      Shared::queue(TaskRef::clone(&task));
    }
  }

  unsafe fn drop(data: *const ()) {
    drop(unsafe { Arc::from_raw(data.cast::<Self>()) });
  }
}

/// The poll that is running on this thread.
struct Polling {
  /// Of its waker.
  data: *const (),
  has_yielded: Cell<bool>,
}

thread_local! {
  static POLLING: Cell<*const Polling> = const { Cell::new(std::ptr::null()) };
}

/// Restores the outer poll, also after a panic.
struct Restore(*const Polling);

impl Drop for Restore {
  fn drop(&mut self) {
    POLLING.set(self.0);
  }
}

/// Polls with `f`. Returns also whether it called `yield_current`.
pub(super) fn with_context<R>(waker: &Waker, f: impl FnOnce(&mut Context<'_>) -> R) -> (R, bool) {
  let polling = Polling { data: waker.data(), has_yielded: Cell::new(false) };
  let _restore = Restore(POLLING.replace(&polling));
  let result = f(&mut Context::from_waker(waker));
  (result, polling.has_yielded.get())
}

/// Whether this thread is inside a poll of a stealing runtime, and may not block.
pub(crate) fn is_polling() -> bool {
  !POLLING.get().is_null()
}

/// Runs `f` as if this thread were not in a poll.
pub(crate) fn outside_of_polls<R>(f: impl FnOnce() -> R) -> R {
  let _restore = Restore(POLLING.replace(std::ptr::null()));
  f()
}

/// Has the current task queued again behind the others, if `cx` is its own. Else returns false.
pub(crate) fn yield_current(cx: &Context<'_>) -> bool {
  let polling = POLLING.get();
  if polling.is_null() {
    return false;
  }
  // SAFETY: `with_context` keeps it alive for as long as the pointer is set.
  let polling = unsafe { &*polling };
  let is_own = polling.data == cx.waker().data();
  if is_own {
    polling.has_yielded.set(true);
  }
  is_own
}
