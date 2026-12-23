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
pub mod tls;
mod blocking;

use std::future::Future;
use std::pin::pin;
use std::task::Poll;
use std::cell::RefCell;
use std::rc::Rc;
use lion_reactor::Reactor;
use config::RuntimeConfig;
use collections::mpsc_queue;
use types::NewTask;
use executor::Executor;

pub struct Runtime {
  executor: RefCell<Box<Executor>>,
  handle: ExecutorHandle,
  reactor: Rc<RefCell<Reactor>>,
}

impl Runtime {
  pub fn new() -> std::io::Result<Self> {
  RuntimeBuilder::new().build()
  }

  fn with_config(config: RuntimeConfig) -> std::io::Result<Self> {
  let (reactor, interrupt_handle) = match Reactor::new() {
    lion_reactor::IoResult::Ok(r) => r,
    lion_reactor::IoResult::Err(_) => {
    return Err(std::io::Error::new(
      std::io::ErrorKind::Other,
      "Failed to create reactor",
    ))
    }
  };

  let (injection_sender, injection_receiver) = mpsc_queue();
  let executor = Box::new(Executor::new(
    reactor,
    injection_receiver,
    interrupt_handle,
    config,
  ));
  let reactor = executor.reactor.shared().clone();
  let handle = ExecutorHandle::new(injection_sender, executor.wake_ctx.clone(), &reactor);

  Ok(Runtime {
    executor: RefCell::new(executor),
    handle,
    reactor,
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
    let _guard = current.enter_with(Some(self.reactor.clone()));
    let mut future = pin!(future);
    // Stands in for `future`, which stays on this stack.
    let task = NewTask::new(std::future::ready(()), self.handle.ctx().clone()).into_block_on();

    loop {
      tls::set_block_on_woken(false);
      let poll_result = types::with_task_context(&task, |cx| future.as_mut().poll(cx));
      if let Poll::Ready(result) = poll_result {
        // If this call is nested in another `block_on`, that one's wakes used the same flag.
        tls::set_block_on_woken(true);
        return result;
      }
      let mut executor = self.executor.try_borrow_mut()
        .expect("`block_on` inside a task of the same runtime");
      executor.tick();
    }
  }
}

impl Drop for Runtime {
  fn drop(&mut self) {
    // Destructors of futures may spawn, and drop timers.
    let _guard = self.handle.enter();
    self.executor.get_mut().shut_down();
    self.handle.close();
  }
}

/// On the current runtime. Panics if there is none.
#[track_caller]
pub fn spawn<T: Send + 'static>(future: impl Future<Output = T> + Send + 'static) -> JoinHandle<T> {
  handle::with_current(|current| current.spawn(future)).unwrap_or_else(|e| panic!("{e}"))
}

/// Runs `f` on a thread of a pool that all runtimes share. If there is a current runtime, it is
/// also the current one inside `f`.
pub fn spawn_blocking<F, R>(f: F) -> JoinHandle<R>
where
  F: FnOnce() -> R + Send + 'static,
  R: Send + 'static,
{
  match ExecutorHandle::try_current() {
    Ok(handle) => handle.spawn_blocking(f),
    Err(_) => blocking::spawn(f),
  }
}

/// The ID of the task that calls this, if one does.
pub fn try_id() -> Option<Id> {
  tls::with_current_task(|data| Id(data as usize))
}

pub use types::JoinHandle;
pub use types::join_handle::{AbortHandle, Id, JoinError};
pub use types::waker::create_reactor_waker_for_current;
pub use handle::{EnterGuard, ExecutorHandle, TryCurrentError};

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

  pub fn build(self) -> std::io::Result<Runtime> {
  Runtime::with_config(self.config)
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
