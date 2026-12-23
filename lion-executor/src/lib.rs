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

use std::future::Future;
use std::pin::pin;
use std::task::Poll;
use std::cell::RefCell;
use std::rc::Rc;
use std::sync::Arc;
use lion_reactor::{Reactor, ReactorGuard};
use config::RuntimeConfig;
use handle::InnerHandle;
use collections::mpsc_queue;
use types::{NewTask, WakeCtx};
use executor::Executor;

#[derive(Clone)]
pub struct ExecutorHandle {
  inner: AnyHandle,
}

#[derive(Clone)]
enum AnyHandle {
  OneThread(InnerHandle),
  Stealing(Arc<stealing::Shared>),
}

impl ExecutorHandle {
  pub(crate) fn stealing(shared: Arc<stealing::Shared>) -> Self {
    ExecutorHandle { inner: AnyHandle::Stealing(shared) }
  }

  pub fn spawn<T: Send + 'static>(&self, future: impl Future<Output = T> + Send + 'static) -> types::JoinHandle<T> {
    match &self.inner {
      AnyHandle::OneThread(handle) => handle.spawn(future),
      AnyHandle::Stealing(shared) => {
        let (handle, sender) = JoinHandle::new();
        shared.spawn(async move { sender.complete(future.await) });
        handle
      }
    }
  }
}

thread_local! {
  static CURRENT_HANDLE: RefCell<Option<ExecutorHandle>> = RefCell::new(None);
}

pub struct Runtime {
  executor: RefCell<Box<Executor>>,
  ctx: Arc<WakeCtx>,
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
  let ctx = executor.wake_ctx.clone();
  let inner_handle = InnerHandle::new(injection_sender, ctx.clone());
  let handle = ExecutorHandle { inner: AnyHandle::OneThread(inner_handle) };

  CURRENT_HANDLE.with(|h| {
    *h.borrow_mut() = Some(handle.clone());
  });

  Ok(Runtime {
    executor: RefCell::new(executor),
    ctx,
    handle,
    reactor,
  })
  }

  pub fn handle(&self) -> &ExecutorHandle {
  &self.handle
  }

  pub fn block_on<F: Future>(&self, future: F) -> F::Output {
    let _guard = ReactorGuard::new(Some(self.reactor.clone()));
    let mut future = pin!(future);
    // Stands in for `future`, which stays on this stack.
    let task = NewTask::new(std::future::ready(()), self.ctx.clone()).into_block_on();

    loop {
      tls::set_block_on_woken(false);
      let poll_result = types::with_task_context(&task, |cx| future.as_mut().poll(cx));
      if let Poll::Ready(result) = poll_result {
        // If this call is nested in another `block_on`, that one's wakes used the same flag.
        tls::set_block_on_woken(true);
        return result;
      }
      let mut exec = self.executor.borrow_mut();
      exec.tick();
    }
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

pub use stealing::StealingRuntime;
pub use types::JoinHandle;
pub use types::JoinSender;
pub use types::join_handle::JoinError;
pub use types::waker::reactor_waker;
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
