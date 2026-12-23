//! A handle to a runtime, and which runtime is the current one.

use lion_reactor::{Reactor, ReactorGuard};
use std::cell::{Cell, RefCell};
use std::fmt;
use std::future::Future;
use std::marker::PhantomData;
use std::ptr::null;
use std::rc::Rc;
use std::sync::Arc;
use std::thread::ThreadId;
use crate::collections::MpscSender;
use crate::types::{JoinHandle, NewTask, WakeCtx};
use crate::{blocking, stealing, tls, Runtime};

thread_local! {
  static CURRENT_HANDLE: RefCell<Option<ExecutorHandle>> = const { RefCell::new(None) };
}

/// Refers to a runtime from any thread. Does not keep it running.
#[derive(Clone)]
pub struct ExecutorHandle {
  inner: AnyHandle,
}

#[derive(Clone)]
enum AnyHandle {
  OneThread(Arc<Inner>),
  Stealing(Arc<stealing::Shared>),
}

struct Inner {
  injection_queue: MpscSender<NewTask>,
  ctx: Arc<WakeCtx>,
  reactor: OwnReactor,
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
  ) -> Self {
    let reactor = OwnReactor { thread: tls::thread_id(), ptr: Cell::new(Rc::as_ptr(reactor)) };
    ExecutorHandle { inner: AnyHandle::OneThread(Arc::new(Inner { injection_queue, ctx, reactor })) }
  }

  pub(crate) fn stealing(shared: Arc<stealing::Shared>) -> Self {
    ExecutorHandle { inner: AnyHandle::Stealing(shared) }
  }

  /// On the runtime's thread.
  pub(crate) fn close(&self) {
    if let AnyHandle::OneThread(inner) = &self.inner {
      inner.reactor.ptr.set(null());
    }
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
    with_current(Self::clone)
  }

  /// While the guard lives, `spawn` means this runtime. So do timers and sockets on the
  /// runtime's own thread; on other threads they panic, unlike Tokio's. A `StealingRuntime` has no
  /// own thread.
  pub fn enter(&self) -> EnterGuard<'_> {
    self.enter_with(match &self.inner {
      AnyHandle::OneThread(inner) => inner.reactor.get(),
      AnyHandle::Stealing(_) => None,
    })
  }

  pub(crate) fn enter_with(&self, reactor: Option<Rc<RefCell<Reactor>>>) -> EnterGuard<'_> {
    let previous = swap_current(Some(self.clone()));
    EnterGuard { previous, _reactor: ReactorGuard::new(reactor), _handle: PhantomData }
  }

  pub fn spawn<T: Send + 'static>(&self, future: impl Future<Output = T> + Send + 'static) -> JoinHandle<T> {
    let (handle, sender) = JoinHandle::new();
    let future = async move { sender.complete(future.await) };
    match &self.inner {
      AnyHandle::OneThread(inner) => {
        inner.injection_queue.send(NewTask::new(future, inner.ctx.clone()));
        inner.ctx.interrupt();
      }
      AnyHandle::Stealing(shared) => shared.spawn(future),
    }
    handle
  }

  pub fn spawn_blocking<F, R>(&self, f: F) -> JoinHandle<R>
  where
    F: FnOnce() -> R + Send + 'static,
    R: Send + 'static,
  {
    let handle = self.clone();
    blocking::spawn(move || {
      let _guard = handle.enter();
      f()
    })
  }

  /// Runs `future` on this thread, which it blocks. What it spawns goes to this runtime, but its
  /// timers and sockets go to a new reactor that ends with this call. If this is the runtime's
  /// own thread, the runtime's tasks do not run meanwhile. Panics in a task of a
  /// `StealingRuntime`, unless inside `block_in_place`.
  pub fn block_on<F: Future>(&self, future: F) -> F::Output {
    Runtime::new().expect("failed to create a reactor").block_on_as(self, future)
  }
}

impl fmt::Debug for ExecutorHandle {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    f.debug_struct("Handle").finish_non_exhaustive()
  }
}

pub(crate) fn with_current<R>(f: impl FnOnce(&ExecutorHandle) -> R) -> Result<R, TryCurrentError> {
  CURRENT_HANDLE.try_with(|h| h.borrow().as_ref().map(f)).ok().flatten().ok_or(TryCurrentError(()))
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
