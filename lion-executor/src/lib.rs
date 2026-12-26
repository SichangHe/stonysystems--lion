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
pub mod blocking;
pub mod coop;

use std::future::Future;
use std::pin::pin;
use std::task::Poll;
use std::cell::RefCell;
use std::sync::Arc;
use lion_reactor::Reactor;
use config::RuntimeConfig;
use current::Built;
use handle::InnerHandle;
use collections::mpsc_queue;
use types::{NewTask, WakeCtx};
use executor::Executor;

#[derive(Clone)]
pub struct ExecutorHandle {
  inner: InnerHandle,
}

impl ExecutorHandle {
  pub fn spawn<T: Send + 'static>(&self, future: impl Future<Output = T> + Send + 'static) -> types::JoinHandle<T> {
  self.inner.spawn(future)
  }
}

pub struct Runtime {
  executor: RefCell<Box<Executor>>,
  handle: ExecutorHandle,
  /// Dropped last.
  built: Built,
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

  let (cross_thread_tx, cross_thread_rx) = mpsc_queue();

  let (injection_sender, injection_receiver) = mpsc_queue();
  let mut executor = Box::new(Executor::new(
    reactor,
    injection_receiver,
    cross_thread_tx,
    cross_thread_rx,
    interrupt_handle,
    config,
  ));
  let inner_handle = InnerHandle::new(injection_sender, executor.wake_ctx.clone());
  let handle = ExecutorHandle { inner: inner_handle };

  let built = Built::new(handle.clone(), executor.reactor.share());
  Ok(Runtime {
    executor: RefCell::new(executor),
    handle,
    built,
  })
  }

  pub fn handle(&self) -> &ExecutorHandle {
  &self.handle
  }

  /// # Panics
  ///
  /// Inside a task of this runtime, whose other tasks would stand still meanwhile. Works inside the future of
  /// another `block_on` of it.
  pub fn block_on<F: Future>(&self, future: F) -> F::Output {
    // At once, not only when `future` has to wait.
    assert!(self.executor.try_borrow_mut().is_ok(), "`block_on` inside a task of the same runtime");
    // Before `future` is pinned, so that its destructor runs in this runtime too.
    let _entered = self.built.enter();
    let mut future = pin!(future);
    // Stands in for `future`, which stays on this stack.
    let task = NewTask::new(std::future::ready(()), self.handle.inner.ctx.clone()).into_block_on();

    let _wake_outer = WakesOuterBlockOn;
    loop {
      tls::set_block_on_woken(false);
      let poll_result = types::with_task_context(&task, |cx| future.as_mut().poll(cx));
      if let Poll::Ready(result) = poll_result {
        return result;
      }
      let mut exec = self.executor.borrow_mut();
      exec.tick();
    }
  }
}

/// If a `block_on` is nested in another one, both use the same flag for wakes. So when it ends, also
/// by a panic, the outer one polls its future again before it sleeps.
struct WakesOuterBlockOn;

impl Drop for WakesOuterBlockOn {
  fn drop(&mut self) {
    tls::set_block_on_woken(true);
  }
}

impl Drop for Runtime {
  fn drop(&mut self) {
  // Destructors of tasks may use timers or spawn.
  let _entered = self.built.enter();
  self.executor.get_mut().shut_down();
  }
}

pub fn spawn<T: Send + 'static>(future: impl Future<Output = T> + Send + 'static) -> JoinHandle<T> {
  // Not inside `with_handle`: a runtime that has ended drops `future`, and its destructor may make a runtime or spawn.
  match current::with_handle(|handle| handle.cloned()) {
    Some(handle) => handle.spawn(future),
    None => {
      // Before the panic, as it may panic, too.
      drop(future);
      panic!("lion::spawn() called outside Lion runtime context")
    }
  }
}

pub use types::JoinHandle;
pub use types::join_handle::{contain, AbortHandle, Id, JoinError};
pub use types::waker::create_reactor_waker_for_current;
pub use blocking::spawn_blocking;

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
