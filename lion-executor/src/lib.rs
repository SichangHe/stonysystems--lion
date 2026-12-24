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
pub mod blocking;

use std::future::Future;
use std::pin::pin;
use std::task::Poll;
use std::cell::RefCell;
use std::sync::Arc;
use lion_reactor::Reactor;
use config::RuntimeConfig;
use handle::InnerHandle;
use collections::mpsc_queue;
use types::{NewTask, ReactorGuard, WakeCtx};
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

thread_local! {
  static CURRENT_HANDLE: RefCell<Option<ExecutorHandle>> = RefCell::new(None);
}

pub struct Runtime {
  executor: RefCell<Box<Executor>>,
  handle: ExecutorHandle,
  _guard: ReactorGuard,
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
  let guard = executor.enter();
  let inner_handle = InnerHandle::new(injection_sender, executor.wake_ctx.clone());
  let handle = ExecutorHandle { inner: inner_handle };

  CURRENT_HANDLE.with(|h| {
    *h.borrow_mut() = Some(handle.clone());
  });

  Ok(Runtime {
    executor: RefCell::new(executor),
    handle,
    _guard: guard,
  })
  }

  pub fn handle(&self) -> &ExecutorHandle {
  &self.handle
  }

  pub fn block_on<F: Future>(&self, future: F) -> F::Output {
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
  // A runtime kept in a thread-local may outlive this one.
  let _ = CURRENT_HANDLE.try_with(|h| h.take());
  self.executor.get_mut().shut_down();
  }
}

pub fn spawn<T: Send + 'static>(future: impl Future<Output = T> + Send + 'static) -> JoinHandle<T> {
  CURRENT_HANDLE.with(|h| {
  h.borrow()
    .as_ref()
    .expect("lion::spawn() called outside Lion runtime context")
    .spawn(future)
  })
}

pub use types::JoinHandle;
pub use types::JoinSender;
pub use types::join_handle::JoinError;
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
