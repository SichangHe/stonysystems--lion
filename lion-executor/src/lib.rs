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
mod crew;
mod current;
mod handle;
mod local_set;
mod stand_in;
mod workers;
pub mod tls;
pub mod blocking;
pub mod coop;

use std::future::Future;
use std::pin::pin;
use std::task::Poll;
use std::cell::{OnceCell, RefCell};
use std::sync::Arc;
use lion_reactor::{InterruptHandle, Reactor, ReactorId};
use config::RuntimeConfig;
pub use config::DEFAULT_WAKE_LIMIT;
use current::{Built, Entry};
use handle::InnerHandle;
pub use stand_in::StandIn;
pub use local_set::{BlockOn, LocalEnterGuard, LocalSet};
pub use workers::{give_back_timer, ExecutorHandle, Home, Newcomer, Worker, Workers};
pub use types::Seat;
use types::WakeCtx;
use executor::Executor;

pub struct Runtime {
  executor: RefCell<Box<Executor>>,
  /// Dropped last.
  built: Built,
}

fn new_reactor() -> std::io::Result<(Reactor, InterruptHandle)> {
  match Reactor::new() {
    lion_reactor::IoResult::Ok(both) => Ok(both),
    lion_reactor::IoResult::Err(_) => Err(std::io::Error::new(std::io::ErrorKind::Other, "Failed to create reactor")),
  }
}

/// A worker that has its reactor, and waits for the others. Stays on its thread.
pub struct StartingWorker {
  reactor: Reactor,
  config: RuntimeConfig,
}

impl StartingWorker {
  /// `seat`: what `Workers::start` gave for the `Newcomer` that came with this.
  pub fn finish(self, seat: Seat, workers: Arc<Workers>) -> Runtime {
    Runtime::at(seat, self.reactor, self.config, Some(workers), Built::new)
  }
}

impl Runtime {
  pub fn new() -> std::io::Result<Self> {
  RuntimeBuilder::new().build()
  }

  /// A runtime of this thread alone.
  fn with_config(config: RuntimeConfig, build: fn(Entry) -> Built) -> std::io::Result<Self> {
    let (reactor, interrupt) = new_reactor()?;
    let seat = Seat::for_all(vec![interrupt], 0).and_then(|mut seats| seats.pop()).expect("one seat");
    Ok(Self::at(seat, reactor, config, None, build))
  }

  fn at(seat: Seat, reactor: Reactor, config: RuntimeConfig, worker_of: Option<Arc<Workers>>, build: fn(Entry) -> Built) -> Self {
  let here = InnerHandle::new(seat.me().clone());
  let executor = Box::new(Executor::new(reactor, seat, config));
  let handle = ExecutorHandle::one(here.clone());

  let built = build(Entry { handle, here, worker_of, reactor: executor.reactor.share() });
  Runtime {
    executor: RefCell::new(executor),
    built,
  }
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
    let worker = &self.built.entry().here.worker;
    let ctx = worker.ctx();
    // Stands in for `future`, which stays on this stack.
    let task = worker.block_on_task(std::future::ready(()));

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
  Runtime::with_config(RuntimeConfig::default(), Built::unlisted).expect("no reactor for `block_on`")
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
/// As `spawn`, and on a worker of a runtime of several threads: its tasks may go to another worker.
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

#[derive(Clone)]
pub struct RuntimeBuilder {
  config: RuntimeConfig,
}

impl RuntimeBuilder {
  pub fn new() -> Self {
  Self {
    config: RuntimeConfig::default(),
  }
  }

  pub fn event_interval(mut self, interval: usize) -> Self {
  assert!(interval > 0, "event_interval must be > 0");
  self.config.event_interval = interval;
  self
  }

  /// For a worker of several: when it has no task, it takes half of those that wait at another worker, rounded up, but at most `n`. The default is
  /// 128. A smaller one holds the other worker up for a shorter time.
  pub fn steal_limit(mut self, n: usize) -> Self {
    assert!(n > 0, "steal_limit must be > 0: see `never_steal`");
    self.config.steal_limit = n;
    self
  }

  /// For the workers of one runtime, all with the same `n`: a task that comes to a busy worker wakes a sleeping one, which steals, only if more than `n` tasks
  /// then wait there, itself included. 0: always.
  ///
  /// Two tasks that wake each other in turn stay on one worker with 1, which is much faster. The price: beside a poll that runs on for long, up to `n` tasks
  /// may wait until it ends, or up to 100 ms, though other workers sleep. If your tasks
  /// block for long, give that work to `spawn_blocking`, or use 0.
  ///
  /// The default is `DEFAULT_WAKE_LIMIT`, or the number in the environment variable `LION_WAKE_LIMIT`, for trials. The variable is read only if the program sets no limit.
  pub fn wake_limit(mut self, n: usize) -> Self {
    self.config.wake_limit = Some(n);
    self
  }

  /// This worker takes no tasks of others.
  pub fn never_steal(mut self) -> Self {
    self.config.steal_limit = 0;
    self
  }

  /// For a runtime of several threads, on the thread of one worker. That one waits for no result in `block_on`. Give the
  /// second to `Workers::start`.
  pub fn start_worker(self) -> std::io::Result<(StartingWorker, Newcomer)> {
    let (reactor, interrupt) = new_reactor()?;
    let newcomer = Newcomer { interrupt, reactor: ReactorId::of(&reactor), config: self.config };
    Ok((StartingWorker { reactor, config: self.config }, newcomer))
  }

  pub fn build(self) -> std::io::Result<Runtime> {
  Runtime::with_config(self.config, Built::new)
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
