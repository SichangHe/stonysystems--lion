//! One task of a stealing runtime. Its state word works as in `types/task_state.rs`: whoever
//! makes it `WOKEN` from idle has the task's only ticket and must queue it, and only the ticket's
//! holder may poll. A queue entry is a reference and the ticket. Nothing here is proven.
//!
//! The futures are `Joined`s, which panic neither when polled nor when dropped.

use super::Shared;
use crate::coop;
use std::cell::{Cell, UnsafeCell};
use std::future::Future;
use std::mem::ManuallyDrop;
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
  /// As `Queue`, but in the shared queue.
  Share(TaskRef),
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
    let (result, yielded) =
      with_context(&waker, |cx| unsafe { Pin::new_unchecked(&mut **self.future.get()) }.poll(cx));
    match result {
      Poll::Pending => {
        if yielded == Yielded::No && self.state.compare_exchange(RUNNING, 0, SeqCst, SeqCst).is_ok() {
          return AfterPoll::Idle;
        }
        // Reads as well, as above.
        self.state.swap(WOKEN, SeqCst);
        if yielded == Yielded::ToAll { AfterPoll::Share(self) } else { AfterPoll::Queue(self) }
      }
      Poll::Ready(()) => {
        self.finish();
        AfterPoll::Finished(self)
      }
    }
  }

  /// Ends the task: no wake queues it any more. The caller has the ticket, or knows that no
  /// thread polls any more.
  pub(super) fn finish(&self) {
    if self.state.swap(FINISHED, SeqCst) & FINISHED == 0 {
      unsafe { ManuallyDrop::drop(&mut *self.future.get()) };
    }
  }

  pub(super) fn waker(self: &Arc<Self>) -> Waker {
    let raw = RawWaker::new(Arc::into_raw(self.clone()).cast(), self.waker_vtable);
    unsafe { Waker::from_raw(raw) }
  }

  /// Notes a wake. Returns whether the task was idle: then the caller has its ticket now.
  /// This writes even if the task is woken already: only then does its next poll see what the
  /// caller wrote before.
  pub(super) fn note_wake(&self) -> bool {
    self.state.fetch_or(WOKEN, SeqCst) == 0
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

/// Whether a poll asked for another one, however it was woken.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Yielded {
  No,
  /// On this worker, if no other steals the task.
  Here,
  /// On whichever worker takes it from the shared queue.
  ToAll,
}

/// The poll that is running on this thread.
struct Polling {
  /// Of its waker.
  data: *const (),
  yielded: Cell<Yielded>,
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

/// Polls with `f`, as one turn of a task. Returns also whether it called `yield_current` or `yield_to_all`.
pub(super) fn with_context<R>(waker: &Waker, f: impl FnOnce(&mut Context<'_>) -> R) -> (R, Yielded) {
  let polling = Polling { data: waker.data(), yielded: Cell::new(Yielded::No) };
  let _restore = Restore(POLLING.replace(&polling));
  let _budget = coop::start_turn();
  let result = f(&mut Context::from_waker(waker));
  (result, polling.yielded.get())
}

/// Names the poll of a stealing runtime that this thread is in, or null.
pub(crate) fn current_poll() -> *const () {
  POLLING.get().cast()
}

/// The address of the task that is polled here, which its waker has too.
pub(crate) fn current_task_id() -> Option<usize> {
  // SAFETY: as in `yield_current`.
  unsafe { POLLING.get().as_ref() }.map(|polling| polling.data as usize)
}

/// Has the current task queued again behind the others, if `cx` is its own. Else returns false.
pub(crate) fn yield_current(cx: &Context<'_>) -> bool {
  yield_as(cx, Yielded::Here)
}

/// Has the current task queued behind those in the shared queue, so that another worker may take it. Returns
/// false if `cx` is not its own. If any worker sleeps, one is woken to take the task, and this one leaves the
/// shared queue alone at its next look for work. This is no yield, for which it would look there first.
pub fn yield_to_all(cx: &Context<'_>) -> bool {
  yield_as(cx, Yielded::ToAll)
}

fn yield_as(cx: &Context<'_>, how: Yielded) -> bool {
  let polling = POLLING.get();
  if polling.is_null() {
    return false;
  }
  // SAFETY: `with_context` keeps it alive for as long as the pointer is set.
  let polling = unsafe { &*polling };
  let is_own = polling.data == cx.waker().data();
  // If a part of the task yields as usual, that decides.
  if is_own && (how == Yielded::Here || polling.yielded.get() == Yielded::No) {
    polling.yielded.set(how);
  }
  is_own
}
