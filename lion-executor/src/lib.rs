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
mod current;
mod handle;
mod local_set;
mod stand_in;
mod workers;
pub mod tls;
pub mod coop;
pub mod blocking;

use std::future::Future;
use std::pin::pin;
use std::task::Poll;
use std::cell::{OnceCell, RefCell};
use std::sync::Arc;
use lion_reactor::{Reactor, ReactorId};
use config::RuntimeConfig;
use current::{Built, Entry};
use handle::InnerHandle;
pub use stand_in::StandIn;
pub use local_set::{BlockOn, LocalEnterGuard, LocalSet};
pub use workers::{give_back_timer, ExecutorHandle, Home, Worker, Workers};
use types::{NewTask, WakeCtx};
use executor::Executor;

pub struct Runtime {
  executor: RefCell<Box<Executor>>,
  /// Dropped last.
  built: Built,
}

impl Runtime {
  pub fn new() -> std::io::Result<Self> {
  RuntimeBuilder::new().build()
  }

  fn with_config(config: RuntimeConfig, worker_of: Option<Arc<Workers>>, build: fn(Entry) -> Built) -> std::io::Result<Self> {
  let (reactor, interrupt_handle) = match Reactor::new() {
    lion_reactor::IoResult::Ok(r) => r,
    lion_reactor::IoResult::Err(_) => {
    return Err(std::io::Error::new(
      std::io::ErrorKind::Other,
      "Failed to create reactor",
    ))
    }
  };

  let mut executor = Box::new(Executor::new(reactor, interrupt_handle, config));
  let here = InnerHandle::new(executor.wake_ctx.clone());
  let handle = ExecutorHandle::one(here.clone());

  let built = build(Entry { handle, here, worker_of, reactor: executor.reactor.share() });
  Ok(Runtime {
    executor: RefCell::new(executor),
    built,
  })
  }

  pub fn handle(&self) -> &ExecutorHandle {
  &self.built.entry().handle
  }

  /// For `Workers::start`. To be called on this runtime's thread, outside of any `block_on`.
  pub fn as_worker(&self) -> Worker {
  Worker { executor: self.built.entry().here.clone(), reactor: ReactorId::here() }
  }

  /// # Panics
  ///
  /// Inside a task of this runtime, also in a destructor or a waker that runs there, as the other tasks would stand
  /// still meanwhile. If the task is panicking already, the process aborts. Works inside the future of another
  /// `block_on` of this runtime.
  pub fn block_on<F: Future>(&self, future: F) -> F::Output {
    self.block_on_for(self.handle().clone(), future)
  }

  /// `spawn` in `future` uses `handle`.
  fn block_on_for<F: Future>(&self, handle: ExecutorHandle, future: F) -> F::Output {
    // At once, not only when `future` has to wait.
    assert!(self.executor.try_borrow_mut().is_ok(), "`block_on` inside a task of the same runtime");
    // Before `future` is pinned, so that its destructor runs in this runtime too.
    let _entered = self.built.enter_for(handle);
    let mut future = pin!(future);
    let ctx = &self.built.entry().here.ctx;
    // Stands in for `future`, which stays on this stack.
    let task = NewTask::new(std::future::ready(()), ctx.clone()).into_block_on();

    let _wake_outer = WakesOuterBlockOn(ctx);
    loop {
      ctx.take_block_on_woken();
      let poll_result = types::with_task_context(&task, |cx| future.as_mut().poll(cx));
      if let Poll::Ready(result) = poll_result {
        return result;
      }
      let mut exec = self.executor.borrow_mut();
      let earlier = ctx.queue().note_log();
      exec.tick(earlier);
    }
  }
}

thread_local! {
  /// Of a thread that calls `block_on` of a runtime of several threads.
  static CALLER: OnceCell<Runtime> = const { OnceCell::new() };
}

fn new_caller() -> Runtime {
  Runtime::with_config(RuntimeConfig::default(), None, Built::unlisted).expect("no reactor for `block_on`")
}

/// `block_on` of a runtime of several threads: tasks that `future` spawns go to `workers`. This thread runs only `future` and
/// the tasks of `spawn_local`. What is left of these stays until its next call, until it ends, or until their `LocalSet` is dropped.
///
/// # Panics
///
/// Inside another `block_on`, also in a task: what runs there would stand still meanwhile. `block_in_place` makes it possible.
#[track_caller]
pub fn block_on_beside<F: Future>(workers: &ExecutorHandle, future: F) -> F::Output {
  assert!(!is_inside_block_on(), "`block_on` inside another one or in a task: await the future there, or use `block_in_place`");
  let mut future = Some(future);
  let mut run = |caller: &Runtime| caller.block_on_for(workers.clone(), future.take().unwrap());
  match CALLER.try_with(|caller| run(caller.get_or_init(new_caller))) {
    Ok(result) => result,
    // This thread ends, and its own is gone.
    Err(_) => run(&new_caller()),
  }
}

/// If a `block_on` is nested in another one, both use the same flag for wakes. So when it ends, also
/// by a panic, the outer one polls its future again before it sleeps.
struct WakesOuterBlockOn<'a>(&'a WakeCtx);

impl Drop for WakesOuterBlockOn<'_> {
  fn drop(&mut self) {
    self.0.wake_block_on();
  }
}

impl Drop for Runtime {
  fn drop(&mut self) {
  // Destructors of tasks may use timers or spawn.
  let _entered = self.built.enter();
  self.executor.get_mut().shut_down();
  }
}

/// In a closure of `spawn_blocking` or `block_in_place`, the same as `Handle::current().spawn`.
///
/// # Panics
///
/// Without a current runtime.
pub fn spawn<T: Send + 'static>(future: impl Future<Output = T> + Send + 'static) -> JoinHandle<T> {
  if !is_inside_block_on() {
    if let Ok(works_for) = ExecutorHandle::try_current() {
      return works_for.spawn(future);
    }
  }
  spawn_with(|current| Ok(current.handle.next()), future)
}

const NO_LOCAL_TASK: &str = "`spawn_local` or a `LocalSet` on a worker of a runtime of several threads: use it in `block_on`";

/// As `spawn`, but the task runs on this thread, while the current runtime runs here. In a `LocalSet`, the task belongs to that.
///
/// # Panics
///
/// As `spawn`, and on a worker of a runtime of several threads: its tasks may go to another worker one day.
pub fn spawn_local<T: Send + 'static>(future: impl Future<Output = T> + Send + 'static) -> JoinHandle<T> {
  if !current::with_current(|current| current.is_some_and(Entry::is_worker)) {
    if let Some(set) = local_set::current() {
      return set.spawn(future);
    }
  }
  spawn_with(|current| if current.is_worker() { Err(NO_LOCAL_TASK) } else { Ok(&current.here) }, future)
}

fn spawn_with<T: Send + 'static>(
  choose: impl FnOnce(&Entry) -> Result<&InnerHandle, &'static str>,
  future: impl Future<Output = T> + Send + 'static,
) -> JoinHandle<T> {
  let spawned = current::with_current(|current| {
    match current.ok_or("lion::spawn() called outside Lion runtime context").and_then(choose) {
      Ok(handle) => Ok(handle.spawn(future)),
      Err(message) => Err((message, future)),
    }
  });
  match spawned {
    Ok((handle, _refused)) => handle,
    Err((message, future)) => {
      // Not inside `with_current`, and before the panic: its destructor may make a runtime, spawn, or panic.
      drop(future);
      std::panic::panic_any(message)
    }
  }
}

pub use current::{is_inside_block_on, TryCurrentError, WorksFor};
pub use types::JoinHandle;
pub use types::join_handle::{contain, AbortHandle, Id, JoinError};
pub use blocking::spawn_blocking;

pub struct RuntimeBuilder {
  config: RuntimeConfig,
  worker_of: Option<Arc<Workers>>,
}

impl RuntimeBuilder {
  pub fn new() -> Self {
  Self {
    config: RuntimeConfig::default(),
    worker_of: None,
  }
  }

  pub fn event_interval(mut self, interval: usize) -> Self {
  assert!(interval > 0, "event_interval must be > 0");
  self.config.event_interval = interval;
  self
  }

  /// Its thread is one of `workers`, and waits for no result in `block_on`.
  pub fn worker_of(mut self, workers: Arc<Workers>) -> Self {
  self.worker_of = Some(workers);
  self
  }

  pub fn build(self) -> std::io::Result<Runtime> {
  Runtime::with_config(self.config, self.worker_of, Built::new)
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
