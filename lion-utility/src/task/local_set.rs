#![cfg_attr(verus_keep_ghost, verus::trusted)]
//! Tasks whose futures are not `Send`. They are tasks of the runtime that drives this thread, so
//! unlike Tokio's they also run while nobody polls their `LocalSet`.

use lion_executor::{contain, AbortHandle, ExecutorHandle, JoinHandle, Runtime};
use std::cell::{Cell, RefCell};
use std::fmt;
use std::future::{poll_fn, Future};
use std::mem::ManuallyDrop;
use std::pin::{pin, Pin};
use std::rc::Rc;
use std::task::{Context, Poll, Waker};

thread_local! {
  /// The set whose task, `run_until` or guard is running. Without a destructor, so that sets work in
  /// those of other thread-locals. `LocalEnterGuard` drops it.
  static CURRENT: RefCell<Option<ManuallyDrop<Rc<Set>>>> = const { RefCell::new(None) };
}

#[derive(Default)]
struct Set {
  /// Starts what was spawned before there was a runtime.
  unstarted: RefCell<Vec<Box<dyn FnOnce(&ExecutorHandle)>>>,
  /// All that have not finished, and some that have.
  tasks: RefCell<Vec<AbortHandle>>,
  n_unfinished: Cell<usize>,
  /// Who polled the `LocalSet` last, and waits until all have finished.
  waiting: RefCell<Option<Waker>>,
}

impl Set {
  fn enter(self: &Rc<Self>) -> LocalEnterGuard {
    LocalEnterGuard(swap_current(Some(self.clone())))
  }

  async fn run<F: Future>(self: Rc<Self>, future: F) -> F::Output {
    let mut future = pin!(future);
    poll_fn(|cx| {
      let _guard = self.enter();
      future.as_mut().poll(cx)
    })
    .await
  }

  fn spawn<F: Future<Output: 'static> + 'static>(self: &Rc<Self>, future: F) -> JoinHandle<F::Output> {
    self.n_unfinished.update(|n| n + 1);
    let unfinished = Unfinished(self.clone());
    let running = self.clone().run(future);
    let future = async move {
      let _unfinished = unfinished;
      running.await
    };
    let task = match ExecutorHandle::try_current() {
      Ok(runtime) if runtime.is_here() => runtime.spawn_local(future),
      _ => {
        let (task, start) = ExecutorHandle::spawn_local_later(future);
        self.unstarted.borrow_mut().push(Box::new(start));
        task
      }
    };
    let mut tasks = self.tasks.borrow_mut();
    // Not at each call, so that a call costs little on average.
    if tasks.len() >= 2 * self.n_unfinished.get().max(16) {
      tasks.retain(|task| !task.is_finished());
    }
    tasks.push(task.abort_handle());
    task
  }

  #[track_caller]
  fn start(&self) {
    let unstarted = self.unstarted.take();
    if !unstarted.is_empty() {
      let runtime = ExecutorHandle::current();
      unstarted.into_iter().for_each(|start| start(&runtime));
    }
  }
}

struct Unfinished(Rc<Set>);

impl Drop for Unfinished {
  fn drop(&mut self) {
    self.0.n_unfinished.update(|n| n - 1);
    if self.0.n_unfinished.get() == 0 {
      if let Some(waker) = self.0.waiting.take() {
        contain(|| waker.wake());
      }
    }
  }
}

/// Dropping it aborts its tasks. Awaiting it waits until all have finished.
#[derive(Default)]
pub struct LocalSet(Rc<Set>);

impl LocalSet {
  pub fn new() -> Self {
    Self::default()
  }

  /// The task starts once a runtime drives this thread. It stays with that one.
  pub fn spawn_local<F: Future<Output: 'static> + 'static>(&self, future: F) -> JoinHandle<F::Output> {
    self.0.spawn(future)
  }

  /// In `future`, `spawn_local` means this set.
  pub async fn run_until<F: Future>(&self, future: F) -> F::Output {
    self.0.start();
    self.0.clone().run(future).await
  }

  pub fn block_on<F: Future>(&self, runtime: &Runtime, future: F) -> F::Output {
    runtime.block_on(self.run_until(future))
  }

  /// While the guard lives, `spawn_local` means this set.
  pub fn enter(&self) -> LocalEnterGuard {
    self.0.enter()
  }
}

impl Future for LocalSet {
  type Output = ();

  fn poll(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<()> {
    self.0.start();
    if self.0.n_unfinished.get() == 0 {
      return Poll::Ready(());
    }
    if !self.0.waiting.borrow().as_ref().is_some_and(|w| w.will_wake(cx.waker())) {
      // Cloned and dropped without the borrow: both can run any code.
      let new = cx.waker().clone();
      drop(self.0.waiting.replace(Some(new)));
    }
    Poll::Pending
  }
}

impl Drop for LocalSet {
  fn drop(&mut self) {
    drop(self.0.unstarted.take());
    self.0.tasks.take().iter().for_each(AbortHandle::abort);
  }
}

impl fmt::Debug for LocalSet {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    f.debug_struct("LocalSet").finish_non_exhaustive()
  }
}

fn swap_current(set: Option<Rc<Set>>) -> Option<Rc<Set>> {
  CURRENT.replace(set.map(ManuallyDrop::new)).map(ManuallyDrop::into_inner)
}

/// Guards must be dropped in the reverse order in which they were made.
#[must_use]
pub struct LocalEnterGuard(Option<Rc<Set>>);

impl Drop for LocalEnterGuard {
  fn drop(&mut self) {
    drop(swap_current(self.0.take()));
  }
}

/// Spawns into the current `LocalSet`, or else, where Tokio's panics, on the current runtime.
#[track_caller]
pub fn spawn_local<F: Future<Output: 'static> + 'static>(future: F) -> JoinHandle<F::Output> {
  match CURRENT.with_borrow(|set| set.as_deref().cloned()) {
    Some(set) => set.spawn(future),
    None => ExecutorHandle::current().spawn_local(future),
  }
}
