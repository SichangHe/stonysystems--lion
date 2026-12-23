//! A handle to a runtime, and which runtime is the current one.

use lion_reactor::clock::{Clock, ClockGuard};
use lion_reactor::{Reactor, ReactorGuard};
use std::cell::{Cell, RefCell};
use std::fmt;
use std::future::Future;
use std::marker::PhantomData;
use std::ptr::null;
use std::rc::Rc;
use std::sync::Arc;
use std::task::Waker;
use std::thread::ThreadId;
use crate::collections::MpscSender;
use crate::types::join_handle::{Joined, LateWaker, Named, OnOwnThread, Shared};
use crate::types::{waker_of, JoinHandle, NewTask, WakeCtx};
use crate::blocking::Pool;
use crate::{tls, Group, RuntimeBuilder};

thread_local! {
  static CURRENT_HANDLE: RefCell<Option<ExecutorHandle>> = const { RefCell::new(None) };
}

/// Refers to a runtime from any thread. Does not keep it running.
#[derive(Clone)]
pub struct ExecutorHandle {
  inner: Arc<Inner>,
  /// The runtime that `spawn` means, if another one. Only for calls on this handle itself: where it
  /// is entered, `spawn` means `inner`.
  spawns_on: Option<Arc<Inner>>,
}

struct Inner {
  injection_queue: MpscSender<NewTask>,
  ctx: Arc<WakeCtx>,
  reactor: OwnReactor,
  clock: Arc<Clock>,
  pool: Arc<Pool>,
  group: Option<Group>,
  /// Each unfinished task has a clone.
  alive: Arc<()>,
}

/// The runtime's reactor, for its own thread only.
struct OwnReactor {
  thread: ThreadId,
  /// Null once the runtime is gone. Until then, the runtime has an `Rc` with this address.
  ptr: Cell<*const RefCell<Reactor>>,
}

/// `ptr` is only used on `thread`.
unsafe impl Send for OwnReactor {}
unsafe impl Sync for OwnReactor {}

impl OwnReactor {
  fn get(&self) -> Option<Rc<RefCell<Reactor>>> {
    if tls::thread_id() != self.thread || self.ptr.get().is_null() {
      return None;
    }
    // SAFETY: from `Rc::as_ptr`, and the runtime still has its `Rc`.
    unsafe {
      Rc::increment_strong_count(self.ptr.get());
      Some(Rc::from_raw(self.ptr.get()))
    }
  }
}

impl ExecutorHandle {
  /// On the runtime's thread. `close` must be called before the runtime drops `reactor`.
  pub(crate) fn new(
    injection_queue: MpscSender<NewTask>,
    ctx: Arc<WakeCtx>,
    reactor: &Rc<RefCell<Reactor>>,
    clock: Arc<Clock>,
    pool: Arc<Pool>,
    group: Option<Group>,
  ) -> Self {
    let reactor = OwnReactor { thread: tls::thread_id(), ptr: Cell::new(Rc::as_ptr(reactor)) };
    ExecutorHandle { inner: Arc::new(Inner { injection_queue, ctx, reactor, clock, pool, group, alive: Arc::new(()) }), spawns_on: None }
  }

  /// As this one, but tasks of its `spawn` go to `other`.
  pub fn spawning_on(&self, other: &Self) -> Self {
    ExecutorHandle { inner: self.inner.clone(), spawns_on: Some(other.inner.clone()) }
  }

  fn without_other(inner: &Arc<Inner>) -> Self {
    ExecutorHandle { inner: inner.clone(), spawns_on: None }
  }

  /// On the runtime's thread.
  pub(crate) fn close(&self) {
    self.inner.reactor.ptr.set(null());
  }

  pub(crate) fn ctx(&self) -> &Arc<WakeCtx> {
    &self.inner.ctx
  }

  /// The runtime that runs the caller, or that the caller entered. Panics if there is none.
  #[track_caller]
  pub fn current() -> Self {
    match Self::try_current() {
      Ok(handle) => handle,
      Err(e) => panic!("{e}"),
    }
  }

  pub fn try_current() -> Result<Self, TryCurrentError> {
    CURRENT_HANDLE.try_with(|h| h.borrow().clone()).ok().flatten().ok_or(TryCurrentError(()))
  }

  /// While the guard lives, `spawn` means this runtime. So do timers and sockets on the
  /// runtime's own thread; on other threads they panic, unlike Tokio's.
  pub fn enter(&self) -> EnterGuard<'_> {
    self.enter_with(self.inner.reactor.get())
  }

  pub(crate) fn enter_with(&self, reactor: Option<Rc<RefCell<Reactor>>>) -> EnterGuard<'_> {
    let previous = swap_current(Some(Self::without_other(&self.inner)));
    let _clock = ClockGuard::new(self.inner.clock.clone());
    EnterGuard { previous, _reactor: ReactorGuard::new(reactor), _clock, _handle: PhantomData }
  }

  pub fn spawn<T: Send + 'static>(&self, future: impl Future<Output = T> + Send + 'static) -> JoinHandle<T> {
    if let Some(other) = &self.spawns_on {
      return Self::without_other(other).spawn(future);
    }
    let shared = Shared::new();
    let task = self.start(self.count(Joined::new(future, shared.clone())), |task| shared.name_after(task));
    shared.handle(Some(task))
  }

  fn count<F: Future>(&self, mut task: Joined<F>) -> Joined<F> {
    task.alive = Some(self.inner.alive.clone());
    task
  }

  /// How many of the runtime's tasks have not finished.
  pub fn n_alive_tasks(&self) -> usize {
    Arc::strong_count(&self.inner.alive) - 1
  }

  /// Returns the task's waker. `note` gets it before the task can run.
  fn start(&self, future: impl Future<Output = ()> + Send + 'static, note: impl FnOnce(&Waker)) -> Waker {
    let task = NewTask::new(future, self.inner.ctx.clone());
    let waker = waker_of(task.task());
    note(&waker);
    self.inner.injection_queue.send(task);
    self.inner.ctx.interrupt();
    waker
  }

  /// For futures that are not `Send`. Panics if called on another thread than the runtime's.
  /// The idea is upstream's (c91784a, Shuai Mu).
  #[track_caller]
  pub fn spawn_local<F: Future<Output: 'static> + 'static>(&self, future: F) -> JoinHandle<F::Output> {
    let shared = Shared::new();
    let task = self.start_local(self.count(Joined::new(future, shared.clone())), |task| shared.name_after(task));
    shared.handle(Some(task))
  }

  #[track_caller]
  fn start_local(&self, future: impl Future<Output = ()> + 'static, note: impl FnOnce(&Waker)) -> Waker {
    assert!(self.is_here(), "`spawn_local` on another thread than the runtime's");
    self.start(OnOwnThread(future), note)
  }

  /// Whether this is the thread of the runtime.
  pub fn is_here(&self) -> bool {
    tls::thread_id() == self.inner.reactor.thread
  }

  /// As `spawn_local`, but the task starts when the closure is called.
  pub fn spawn_local_later<F: Future<Output: 'static> + 'static>(
    future: F,
  ) -> (JoinHandle<F::Output>, impl FnOnce(&Self) + 'static) {
    let (shared, waker) = (Shared::new(), Arc::new(LateWaker::default()));
    let id = shared.id();
    let joined = Joined::new(future, shared.clone());
    let handle = shared.handle(Some(waker.clone().into()));
    (handle, move |runtime: &Self| {
      runtime.start_local(Named { id, task: runtime.count(joined) }, |task| waker.set(task));
    })
  }

  pub fn spawn_blocking<F, R>(&self, f: F) -> JoinHandle<R>
  where
    F: FnOnce() -> R + Send + 'static,
    R: Send + 'static,
  {
    let handle = self.clone();
    let ctx = self.inner.ctx.clone();
    let busy = self.inner.clock.busy(move || ctx.interrupt());
    self.inner.pool.spawn(busy, move || {
      let _guard = handle.enter();
      f()
    })
  }

  /// Runs `future` on this thread, which it blocks. What it spawns goes to this runtime, but its
  /// timers and sockets go to a new reactor that ends with this call. If this is the runtime's
  /// own thread, the runtime's tasks do not run meanwhile. The runtime's workers can take the sockets over.
  pub fn block_on<F: Future>(&self, future: F) -> F::Output {
    let mut builder = RuntimeBuilder::new();
    if let Some(group) = self.inner.group {
      builder = builder.group(group, false);
    }
    builder.build().expect("failed to create a reactor").block_on_as(self, future)
  }
}

impl fmt::Debug for ExecutorHandle {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    f.debug_struct("Handle").finish_non_exhaustive()
  }
}

/// Does nothing while the thread ends.
fn swap_current(handle: Option<ExecutorHandle>) -> Option<ExecutorHandle> {
  CURRENT_HANDLE.try_with(|h| h.replace(handle)).ok().flatten()
}

/// Guards must be dropped in the reverse order in which they were made.
#[must_use]
pub struct EnterGuard<'a> {
  previous: Option<ExecutorHandle>,
  _reactor: ReactorGuard,
  _clock: ClockGuard,
  _handle: PhantomData<&'a ExecutorHandle>,
}

impl Drop for EnterGuard<'_> {
  fn drop(&mut self) {
    drop(swap_current(self.previous.take()));
  }
}

/// There is no current runtime.
#[derive(Debug)]
pub struct TryCurrentError(());

impl TryCurrentError {
  pub fn is_missing_context(&self) -> bool {
    true
  }
}

impl fmt::Display for TryCurrentError {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    f.write_str("there is no Lion runtime here: call this inside `block_on`, a task, or after `enter`")
  }
}

impl std::error::Error for TryCurrentError {}
