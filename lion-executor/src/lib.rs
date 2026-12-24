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
pub mod tls;
pub mod coop;
pub mod blocking;

use std::future::Future;
use std::pin::pin;
use std::task::Poll;
use std::cell::{OnceCell, RefCell};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;
use lion_reactor::Reactor;
use config::RuntimeConfig;
use current::{Built, Entry};
use handle::InnerHandle;
use types::{NewTask, WakeCtx};
use executor::Executor;

#[derive(Clone)]
pub struct ExecutorHandle(To);

#[derive(Clone)]
enum To {
  One(InnerHandle),
  InTurn(Arc<Workers>),
}

/// All workers of a runtime of several threads.
struct Workers {
  all: Box<[InnerHandle]>,
  /// Of the next task, modulo their number.
  next: AtomicUsize,
}

impl ExecutorHandle {
  /// Gives tasks to these in turn.
  pub fn in_turn(handles: impl IntoIterator<Item = ExecutorHandle>) -> Self {
  let all: Box<[_]> = handles.into_iter().map(|handle| handle.next().clone()).collect();
  assert!(!all.is_empty(), "no executor");
  ExecutorHandle(To::InTurn(Arc::new(Workers { all, next: AtomicUsize::new(0) })))
  }

  /// Who gets the next task.
  fn next(&self) -> &InnerHandle {
  match &self.0 {
    To::One(executor) => executor,
    To::InTurn(workers) => &workers.all[workers.next.fetch_add(1, Ordering::Relaxed) % workers.all.len()],
  }
  }

  pub fn spawn<T: Send + 'static>(&self, future: impl Future<Output = T> + Send + 'static) -> types::JoinHandle<T> {
  self.next().spawn(future).0
  }
}

pub struct Runtime {
  executor: RefCell<Box<Executor>>,
  /// Dropped last.
  built: Built,
}

impl Runtime {
  pub fn new() -> std::io::Result<Self> {
  RuntimeBuilder::new().build()
  }

  fn with_config(config: RuntimeConfig, is_worker: bool, build: fn(Entry) -> Built) -> std::io::Result<Self> {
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
  let handle = ExecutorHandle(To::One(here.clone()));

  let built = build(Entry { handle, here, is_worker, reactor: executor.reactor.share() });
  Ok(Runtime {
    executor: RefCell::new(executor),
    built,
  })
  }

  pub fn handle(&self) -> &ExecutorHandle {
  &self.built.entry().handle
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
      exec.tick();
    }
  }
}

thread_local! {
  /// Of a thread that calls `block_on` of a runtime of several threads.
  static CALLER: OnceCell<Runtime> = const { OnceCell::new() };
}

fn new_caller() -> Runtime {
  Runtime::with_config(RuntimeConfig::default(), false, Built::unlisted).expect("no reactor for `block_on`")
}

/// `block_on` of a runtime of several threads: tasks that `future` spawns go to `workers`. This thread runs only `future` and
/// the tasks of `spawn_local`. What is left of these stays until its next call, or until it ends.
///
/// # Panics
///
/// Inside another `block_on`, also in a task: what runs there would stand still meanwhile. `block_in_place` makes it possible.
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

/// # Panics
///
/// Without a current runtime.
pub fn spawn<T: Send + 'static>(future: impl Future<Output = T> + Send + 'static) -> JoinHandle<T> {
  spawn_with(|current| Ok(current.handle.next()), future)
}

/// As `spawn`, but the task runs on this thread, while the current runtime runs here.
///
/// # Panics
///
/// As `spawn`, and on a worker of a runtime of several threads: its tasks may go to another worker one day.
pub fn spawn_local<T: Send + 'static>(future: impl Future<Output = T> + Send + 'static) -> JoinHandle<T> {
  spawn_with(|current| match current {
    Entry { is_worker: true, .. } => Err("`spawn_local` on a worker of a runtime of several threads: call it in `block_on`"),
    Entry { here, .. } => Ok(here),
  }, future)
}

/// As `spawn_local`, but without a current runtime the task waits for the next `block_on_beside` of this thread.
pub fn spawn_local_early<T: Send + 'static>(future: impl Future<Output = T> + Send + 'static) -> JoinHandle<T> {
  if current::with_current(|current| current.is_some()) {
    return spawn_local(future);
  }
  let here = CALLER.with(|caller| caller.get_or_init(new_caller).built.entry().here.clone());
  let (handle, _refused) = here.spawn(future);
  handle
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

pub use current::is_inside_block_on;
pub use types::JoinHandle;
pub use types::join_handle::{contain, AbortHandle, Id, JoinError};
pub use blocking::spawn_blocking;

pub struct RuntimeBuilder {
  config: RuntimeConfig,
  is_worker: bool,
}

impl RuntimeBuilder {
  pub fn new() -> Self {
  Self {
    config: RuntimeConfig::default(),
    is_worker: false,
  }
  }

  pub fn event_interval(mut self, interval: usize) -> Self {
  assert!(interval > 0, "event_interval must be > 0");
  self.config.event_interval = interval;
  self
  }

  /// Its thread is one of several that run the tasks of one runtime, and waits for no result in `block_on`.
  pub fn worker(mut self) -> Self {
  self.is_worker = true;
  self
  }

  pub fn build(self) -> std::io::Result<Runtime> {
  Runtime::with_config(self.config, self.is_worker, Built::new)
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
