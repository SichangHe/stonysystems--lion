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
mod blocking;

use std::future::Future;
use std::pin::pin;
use std::task::Poll;
use std::cell::RefCell;
use std::rc::Rc;
use std::sync::Arc;
use lion_reactor::Reactor;
use config::RuntimeConfig;
use collections::mpsc_queue;
use types::{NewTask, WakeCtx};
use executor::Executor;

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
  let handle = ExecutorHandle::new(injection_sender, ctx.clone(), &reactor);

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

  /// See `ExecutorHandle::enter`.
  pub fn enter(&self) -> EnterGuard<'_> {
    self.handle.enter()
  }

  pub fn block_on<F: Future>(&self, future: F) -> F::Output {
    self.block_on_as(&self.handle, future)
  }

  /// With `current` as the current runtime, but this one's reactor and tasks.
  fn block_on_as<F: Future>(&self, current: &ExecutorHandle, future: F) -> F::Output {
    assert!(self.executor.try_borrow_mut().is_ok(), "`block_on` inside a task of the same runtime");
    assert!(!stealing::is_polling(), "{}", stealing::BLOCKS_A_WORKER);
    let _guard = current.enter_with(Some(self.reactor.clone()));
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
      self.executor.borrow_mut().tick();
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

/// Runs `f` here, where it may also call `block_on`. The current thread's other tasks and sockets
/// wait until it is done, unless another worker takes the tasks.
pub fn block_in_place<R>(f: impl FnOnce() -> R) -> R {
  /// Puts the task back, also when `f` panics.
  struct Restore(*const ());
  impl Drop for Restore {
    fn drop(&mut self) {
      tls::CURRENT_TASK.set(self.0);
    }
  }
  let _restore = Restore(tls::CURRENT_TASK.replace(std::ptr::null()));
  stealing::outside_of_polls(f)
}

pub use stealing::StealingRuntime;
pub use types::JoinHandle;
pub use types::JoinSender;
pub use types::join_handle::JoinError;
pub use types::waker::reactor_waker;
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
