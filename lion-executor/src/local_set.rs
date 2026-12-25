#![cfg_attr(verus_keep_ghost, verus::trusted)]
//! `LocalSet`: tasks of one thread that end with their set. They run in the queue of that thread's executor, as all others
//! do. The set only keeps those that came before it had a queue, and a hold on each to cancel it.

use crate::current::{is_inside_block_on, with_current, Entry};
use crate::handle::InnerHandle;
use crate::types::join_handle::{abort, lock, Joined, Shared};
use crate::types::JoinHandle;
use crate::NO_LOCAL_TASK;
use std::cell::RefCell;
use std::future::{poll_fn, Future};
use std::marker::PhantomData;
use std::mem::replace;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::pin::{pin, Pin};
use std::sync::{Arc, Mutex, OnceLock, Weak};
use std::task::{Context, Poll, Wake, Waker};

thread_local! {
  /// Whose `run_until` is polled here, whose task is polled or dropped, or whose guard lives. It stays until then, so that it can
  /// refuse a task that comes after its `LocalSet` is gone.
  static CURRENT: RefCell<Option<Arc<Set>>> = const { RefCell::new(None) };
}

/// Dropping it cancels its tasks.
///
/// It belongs to the thread and runtime that first run it. In another one, `run_until` and `block_on` panic. Tokio's may move. For a thread
/// that calls `block_on` of several runtimes of several threads, these count as the same.
///
/// Another difference: once it was run, its tasks also run while nobody waits in it, but its thread is in `block_on`.
#[derive(Default)]
pub struct LocalSet(Arc<Set>);

#[derive(Default)]
pub(crate) struct Set(Mutex<State>);

#[derive(Default)]
struct State {
  /// Set by the first run.
  queue: Option<InnerHandle>,
  /// Those that wait for it, in order.
  early: Vec<Arc<dyn Held>>,
  /// All that may not have finished.
  held: Vec<Arc<dyn Held>>,
  /// At so many, the finished ones are taken out of `held`.
  is_full_at: usize,
  is_gone: bool,
}

impl LocalSet {
  pub fn new() -> Self {
    Self::default()
  }

  /// # Panics
  ///
  /// As `spawn_local` on a worker of a runtime of several threads.
  pub fn spawn_local<T: Send + 'static>(&self, future: impl Future<Output = T> + Send + 'static) -> JoinHandle<T> {
    if with_current(|current| current.is_some_and(Entry::is_worker)) {
      // Before the panic: its destructor may panic too.
      drop(future);
      std::panic::panic_any(NO_LOCAL_TASK);
    }
    self.0.spawn(future)
  }

  /// `spawn_local` in `future` gives tasks to this set.
  ///
  /// # Panics
  ///
  /// Outside `block_on`, on a worker of a runtime of several threads, and where the set does not belong.
  pub async fn run_until<F: Future>(&self, future: F) -> F::Output {
    let mut future = pin!(future);
    poll_fn(|cx| {
      self.0.run_here();
      let _entered = self.enter();
      future.as_mut().poll(cx)
    }).await
  }

  pub fn block_on<F: Future>(&self, runtime: &impl BlockOn, future: F) -> F::Output {
    runtime.block_on(self.run_until(future))
  }

  /// How many tasks it looks after. Some may have finished.
  #[doc(hidden)]
  pub fn n_held(&self) -> usize {
    lock(&self.0.0).held.len()
  }

  /// Until the guard is dropped, `spawn_local` gives tasks to this set.
  pub fn enter(&self) -> LocalEnterGuard {
    enter(self.0.clone())
  }
}

/// A runtime that can run a `LocalSet`.
pub trait BlockOn {
  fn block_on<F: Future>(&self, future: F) -> F::Output;
}

impl Drop for LocalSet {
  fn drop(&mut self) {
    let mut state = lock(&self.0.0);
    state.is_gone = true;
    let (early, held) = (std::mem::take(&mut state.early), std::mem::take(&mut state.held));
    drop(state);
    held.iter().for_each(|task| task.cancel());
    drop(early);
  }
}

/// The set that `spawn_local` uses here, unless its tasks run in another queue than that of the current runtime.
pub(crate) fn current() -> Option<Arc<Set>> {
  let set = CURRENT.try_with(|current| current.borrow().clone()).ok()??;
  let queue = lock(&set.0).queue.clone();
  let fits = with_current(|current| match (current, &queue) {
    (Some(Entry { here, .. }), Some(queue)) => Arc::ptr_eq(&here.ctx, &queue.ctx),
    _ => true,
  });
  fits.then_some(set)
}

fn enter(set: Arc<Set>) -> LocalEnterGuard {
  let before = CURRENT.try_with(|current| current.replace(Some(set))).ok().flatten();
  LocalEnterGuard { before, _here: PhantomData }
}

pub struct LocalEnterGuard {
  before: Option<Arc<Set>>,
  _here: PhantomData<*const ()>,
}

impl Drop for LocalEnterGuard {
  fn drop(&mut self) {
    // Fails in destructors of other thread-locals.
    let _ = CURRENT.try_with(|current| current.replace(self.before.take()));
  }
}

impl Set {
  pub(crate) fn spawn<T: Send + 'static>(self: &Arc<Self>, future: impl Future<Output = T> + Send + 'static) -> JoinHandle<T> {
    let shared = Shared::new();
    let future = Mutex::new(Place::Rests(Box::pin(future)));
    let task = Arc::new(Task { future, shared: shared.clone(), waker: OnceLock::new(), set: Arc::downgrade(self) });
    let waker = Waker::from(task.clone());
    shared.name_after(&waker);
    let handle = shared.handle(Some(waker));
    let mut state = lock(&self.0);
    if state.is_gone {
      drop(state);
      task.cancel();
      return handle;
    }
    if state.held.len() >= state.is_full_at {
      state.held.retain(|task| !task.is_finished());
      state.is_full_at = 2 * state.held.len().max(16);
    }
    state.held.push(task.clone());
    match state.queue.clone() {
      Some(queue) => {
        drop(state);
        task.start(&queue);
      }
      None => state.early.push(task),
    }
    handle
  }

  fn run_here(&self) {
    let here = with_current(|current| match current {
      Some(current) if is_inside_block_on() => (!current.is_worker()).then(|| current.here.clone()).ok_or(NO_LOCAL_TASK),
      _ => Err("a `LocalSet` runs only in `block_on`"),
    });
    let here = here.unwrap_or_else(|message| std::panic::panic_any(message));
    let mut state = lock(&self.0);
    if let Some(queue) = &state.queue {
      let is_ours = Arc::ptr_eq(&queue.ctx, &here.ctx);
      drop(state);
      assert!(is_ours, "this `LocalSet` ran in another runtime or on another thread before: use a new one");
      return;
    }
    state.queue = Some(here.clone());
    let early = std::mem::take(&mut state.early);
    drop(state);
    early.into_iter().for_each(|task| task.start(&here));
  }
}

struct Task<F: Future> {
  future: Mutex<Place<F>>,
  shared: Arc<Shared<F::Output>>,
  /// The executor's, once it has the task.
  waker: OnceLock<Waker>,
  set: Weak<Set>,
}

enum Place<F> {
  Rests(Pin<Box<F>>),
  /// Its poll has it.
  Runs,
  Gone,
}

/// What a set does with a task of any type.
trait Held: Send + Sync {
  fn start(self: Arc<Self>, queue: &InnerHandle);
  /// Drops the future at once, or, inside its poll, after that.
  fn cancel(&self);
  fn is_finished(&self) -> bool;
}

impl<F: Future<Output: Send> + Send + 'static> Held for Task<F> {
  fn start(self: Arc<Self>, queue: &InnerHandle) {
    let run = Joined::new(Run(self.clone()), self.shared.clone());
    let _refused = queue.spawn_joined(run, |waker| drop(self.waker.set(waker)));
  }

  fn cancel(&self) {
    let place = replace(&mut *lock(&self.future), Place::Gone);
    if let Place::Rests(future) = place {
      let _entered = self.enter();
      self.end(future);
    }
    // What is left of it in the queue ends too, when that runs again.
    abort(&self.shared.flags, &self.waker.get().cloned());
  }

  fn is_finished(&self) -> bool {
    self.shared.is_finished()
  }
}

impl<F: Future> Task<F> {
  /// `None` only once the set is gone. Then the future is too.
  fn enter(&self) -> Option<LocalEnterGuard> {
    self.set.upgrade().map(enter)
  }

  fn end(&self, future: Pin<Box<F>>) {
    let result = catch_unwind(AssertUnwindSafe(|| drop(future)));
    self.shared.finish(Err(match result {
      Ok(()) => self.shared.cancelled(),
      Err(payload) => self.shared.panicked(payload),
    }));
  }
}

/// Of the `JoinHandle`, which exists before the executor has the task.
impl<F: Future<Output: Send> + Send + 'static> Wake for Task<F> {
  fn wake(self: Arc<Self>) {
    if let Some(waker) = self.waker.get() {
      waker.wake_by_ref();
    }
  }
}

/// What the executor polls.
struct Run<F: Future>(Arc<Task<F>>);

impl<F: Future> Future for Run<F> {
  type Output = F::Output;

  fn poll(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<F::Output> {
    let task = &self.0;
    // Before `future`, so that it still holds as that is dropped by a panic.
    let _entered = task.enter();
    let mut place = lock(&task.future);
    if !matches!(*place, Place::Rests(_)) {
      // Cancelled. Its `JoinHandle` knows.
      return Poll::Pending;
    }
    let Place::Rests(mut future) = replace(&mut *place, Place::Runs) else { unreachable!() };
    drop(place);
    let result = future.as_mut().poll(cx);
    let mut place = lock(&task.future);
    match *place {
      Place::Gone => {
        drop(place);
        task.end(future);
        Poll::Pending
      }
      _ if result.is_pending() => {
        *place = Place::Rests(future);
        Poll::Pending
      }
      _ => {
        *place = Place::Gone;
        drop(place);
        drop(future);
        result
      }
    }
  }
}

/// Aborted, or its executor ends.
impl<F: Future> Drop for Run<F> {
  fn drop(&mut self) {
    let future = replace(&mut *lock(&self.0.future), Place::Gone);
    let _entered = self.0.enter();
    drop(future);
  }
}
