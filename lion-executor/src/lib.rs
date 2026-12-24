#![allow(unused_imports)]
#![allow(unused_braces)]
#![allow(unused_variables)]
#![allow(unused_assignments)]
#![allow(dead_code)]
#![allow(unused_mut)]

use vstd::prelude::*;

mod collections;
mod config;
mod executor;
mod framework;
mod spec;
mod proof;
pub mod types;
mod handle;
mod stealing;
pub mod tls;
pub mod blocking;
pub mod coop;

use std::future::Future;
use std::pin::pin;
use std::task::Poll;
use std::cell::RefCell;
use std::rc::Rc;
use std::sync::Arc;
use blocking::BlockingPool;
use lion_reactor::clock::Clock;
use lion_reactor::Reactor;
pub use lion_reactor::Group;
use config::RuntimeConfig;
use collections::mpsc_queue;
use types::{NewTask, WakeCtx};
use executor::Executor;

pub struct Runtime {
  executor: RefCell<Box<Executor>>,
  ctx: Arc<WakeCtx>,
  handle: ExecutorHandle,
  reactor: Rc<RefCell<Reactor>>,
  _pool: BlockingPool,
}

impl Runtime {
  pub fn new() -> std::io::Result<Self> {
  RuntimeBuilder::new().build()
  }

  fn with_config(config: RuntimeConfig, clock: Arc<Clock>, pool: BlockingPool, group: Option<(Group, bool)>, whole: Arc<Whole>) -> std::io::Result<Self> {
  let (reactor, interrupt_handle) = match Reactor::new() {
    lion_reactor::IoResult::Ok(r) => r,
    lion_reactor::IoResult::Err(_) => {
    return Err(std::io::Error::new(
      std::io::ErrorKind::Other,
      "Failed to create reactor",
    ))
    }
  };

  if let Some((group, is_worker)) = group {
    reactor.join_group(group, is_worker);
  }

  let (injection_sender, injection_receiver) = mpsc_queue();
  let executor = Box::new(Executor::new(
    reactor,
    injection_receiver,
    interrupt_handle,
    config,
  ));
  let reactor = executor.reactor.shared().clone();
  let ctx = executor.wake_ctx.clone();
  let handle = ExecutorHandle::new(injection_sender, ctx.clone(), &reactor, clock, pool.pool().clone(), group.map(|(group, _)| group), whole);

  Ok(Runtime {
    executor: RefCell::new(executor),
    ctx,
    handle,
    reactor,
    _pool: pool,
  })
  }

  pub fn handle(&self) -> &ExecutorHandle {
  &self.handle
  }

  /// For tasks that need not be waited for. They run while `block_on` runs.
  pub fn spawn<T: Send + 'static>(&self, future: impl Future<Output = T> + Send + 'static) -> JoinHandle<T> {
    self.handle.spawn(future)
  }

  pub fn spawn_blocking<F, R>(&self, f: F) -> JoinHandle<R>
  where
    F: FnOnce() -> R + Send + 'static,
    R: Send + 'static,
  {
    self.handle.spawn_blocking(f)
  }

  /// See `ExecutorHandle::enter`.
  pub fn enter(&self) -> EnterGuard<'_> {
    self.handle.enter()
  }

  /// As dropping it: that never waits for blocking closures.
  pub fn shutdown_background(self) {}

  /// As dropping it: that never waits for blocking closures.
  pub fn shutdown_timeout(self, _timeout: std::time::Duration) {}

  pub fn block_on<F: Future>(&self, future: F) -> F::Output {
    self.block_on_as(&self.handle, future)
  }

  /// With `current` as the current runtime, but this one's reactor and tasks.
  fn block_on_as<F: Future>(&self, current: &ExecutorHandle, future: F) -> F::Output {
    assert!(self.executor.try_borrow_mut().is_ok(), "`block_on` inside a task of the same runtime");
    stealing::assert_may_block();
    let _guard = current.enter_on(&self.handle);
    let mut future = pin!(future);
    // Stands in for `future`, which stays on this stack.
    let task = NewTask::new(std::future::ready(()), self.ctx.clone()).into_block_on();

    loop {
      tls::set_block_on_woken(false);
      let poll_result = future.as_mut().poll(&mut types::TaskContext::enter(&task).context());
      if let Poll::Ready(result) = poll_result {
        // If this call is nested in another `block_on`, that one's wakes used the same flag.
        tls::set_block_on_woken(true);
        return result;
      }
      self.executor.borrow_mut().tick();
    }
  }
}

// A panic in `block_on` leaves the executor as after a turn, and it can go on.
impl std::panic::UnwindSafe for Runtime {}
impl std::panic::RefUnwindSafe for Runtime {}

impl Drop for Runtime {
  fn drop(&mut self) {
    // Destructors of futures may spawn, and drop timers.
    let _guard = self.handle.enter();
    let executor = self.executor.get_mut();
    // Drops the tasks that were never polled, while this runtime is the current one. From now on,
    // `spawn` drops its task at once: nothing would poll it, and a destructor may wait for it.
    drop(std::mem::replace(&mut executor.injection_queue, mpsc_queue().1));
    executor.shut_down();
    self.handle.close();
  }
}

/// On the current runtime. Panics if there is none.
#[track_caller]
pub fn spawn<T: Send + 'static>(future: impl Future<Output = T> + Send + 'static) -> JoinHandle<T> {
  // A clone, as a runtime that is gone drops the future at once, and its destructor may `enter`.
  match ExecutorHandle::try_current() {
    Ok(handle) => handle.spawn(future),
    Err(e) => {
      // Before the panic: its destructor may spawn or panic, too.
      drop(future);
      panic!("{e}")
    }
  }
}

/// Runs `f` on a thread of the current runtime's pool, or of the one that runtimes share. If there is a current runtime, it is
/// also the current one inside `f`.
pub fn spawn_blocking<F, R>(f: F) -> JoinHandle<R>
where
  F: FnOnce() -> R + Send + 'static,
  R: Send + 'static,
{
  match ExecutorHandle::try_current() {
    Ok(handle) => handle.spawn_blocking(f),
    Err(_) => BlockingPool::shared().pool().spawn((), f),
  }
}

/// Runs `f` here, where it may block the thread, also with `block_on` and in a task of a `StealingRuntime`.
/// The thread's other tasks and sockets wait until it is done, unless another worker takes the tasks.
pub fn block_in_place<R>(f: impl FnOnce() -> R) -> R {
  tls::block_in_place(f)
}

/// The ID of the task that calls this, if one does.
pub fn try_id() -> Option<Id> {
  tls::current_task_id().map(Id)
}

pub use stealing::StealingRuntime;
pub use types::JoinHandle;
pub use types::join_handle::{contain, AbortHandle, Id, JoinError};
pub use types::waker::reactor_waker;
pub use handle::{EnterGuard, ExecutorHandle, RuntimeFlavor, RuntimeId, RuntimeMetrics, TryCurrentError, Whole};

pub struct RuntimeBuilder {
  config: RuntimeConfig,
  can_pause: bool,
  start_paused: bool,
  pool: Option<BlockingPool>,
  group: Option<(Group, bool)>,
  whole: Option<Arc<Whole>>,
}

impl RuntimeBuilder {
  pub fn new() -> Self {
  Self {
    config: RuntimeConfig::default(),
    can_pause: true,
    start_paused: false,
    pool: None,
    group: None,
    whole: None,
  }
  }

  pub fn event_interval(mut self, interval: usize) -> Self {
  assert!(interval > 0, "event_interval must be > 0");
  self.config.event_interval = interval;
  self
  }

  /// Whether `time::pause` works: not if the runtime is one of several that act as one.
  pub fn can_pause(mut self, can_pause: bool) -> Self {
    self.can_pause = can_pause;
    self
  }

  /// `build` panics if it cannot pause.
  pub fn start_paused(mut self, start_paused: bool) -> Self {
    self.start_paused = start_paused;
    self
  }

  /// Instead of the pool that runtimes share.
  pub fn blocking_pool(mut self, pool: BlockingPool) -> Self {
    self.pool = Some(pool);
    self
  }

  /// For runtimes that act as one and end together. A worker's thread must be in `block_on` until
  /// then. It takes over sockets that its tasks wait for from those of the group that are no workers.
  pub fn group(mut self, group: Group, is_worker: bool) -> Self {
    self.group = Some((group, is_worker));
    self
  }

  /// Else this is one runtime alone, without a name.
  pub fn part_of(mut self, whole: Arc<Whole>) -> Self {
    self.whole = Some(whole);
    self
  }

  pub fn build(self) -> std::io::Result<Runtime> {
    let whole = self.whole.unwrap_or_else(|| Whole::new(1, None));
    let clock = Clock::new(self.can_pause, self.start_paused);
    Runtime::with_config(self.config, clock, self.pool.unwrap_or_else(BlockingPool::shared), self.group, whole)
  }
}

impl Default for RuntimeBuilder {
  fn default() -> Self {
  Self::new()
  }
}

verus! {

fn main() {
}

}
