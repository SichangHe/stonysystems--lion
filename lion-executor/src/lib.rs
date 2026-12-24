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
use std::cell::RefCell;
use std::sync::Arc;
use lion_reactor::Reactor;
use config::RuntimeConfig;
use current::Built;
use handle::InnerHandle;
use types::{NewTask, WakeCtx};
use executor::Executor;

#[derive(Clone)]
pub struct ExecutorHandle {
  inner: InnerHandle,
  /// Who gets the tasks instead, in turn.
  others: Option<Arc<Others>>,
}

struct Others {
  handles: Vec<ExecutorHandle>,
  next: std::sync::atomic::AtomicUsize,
}

impl ExecutorHandle {
  fn spawner(&self) -> &InnerHandle {
    let Some(others) = &self.others else { return &self.inner };
    let i = others.next.fetch_add(1, std::sync::atomic::Ordering::Relaxed) % others.handles.len();
    &others.handles[i].inner
  }
}

impl ExecutorHandle {
  pub fn spawn<T: Send + 'static>(&self, future: impl Future<Output = T> + Send + 'static) -> types::JoinHandle<T> {
  self.spawner().spawn(future).0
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

  fn with_config(config: RuntimeConfig, others: Option<Arc<Others>>) -> std::io::Result<Self> {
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
  let inner_handle = InnerHandle::new(executor.wake_ctx.clone());
  let handle = ExecutorHandle { inner: inner_handle, others };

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

  pub fn block_on<F: Future>(&self, future: F) -> F::Output {
    // Before `future` is pinned, so that its destructor runs in this runtime too.
    let _entered = self.built.enter();
    let mut future = pin!(future);
    // Stands in for `future`, which stays on this stack.
    let task = NewTask::new(std::future::ready(()), self.handle.inner.ctx.clone()).into_block_on();

    let _wake_outer = WakesOuterBlockOn(&self.handle.inner.ctx);
    loop {
      self.handle.inner.ctx.take_block_on_woken();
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

pub fn spawn<T: Send + 'static>(future: impl Future<Output = T> + Send + 'static) -> JoinHandle<T> {
  let (handle, _refused) = current::with_handle(|h| {
    h.expect("lion::spawn() called outside Lion runtime context").spawner().spawn(future)
  });
  handle
}

pub use types::JoinHandle;
pub use types::join_handle::{contain, AbortHandle, Id, JoinError};
pub use blocking::spawn_blocking;
pub use lion_reactor::Role;

pub struct RuntimeBuilder {
  config: RuntimeConfig,
  role: Role,
  others: Option<Arc<Others>>,
}

impl RuntimeBuilder {
  pub fn new() -> Self {
  Self {
    config: RuntimeConfig::default(),
    role: Role::Alone,
    others: None,
  }
  }

  pub fn event_interval(mut self, interval: usize) -> Self {
  assert!(interval > 0, "event_interval must be > 0");
  self.config.event_interval = interval;
  self
  }

  /// TRIAL: not for merging.
  pub fn role(mut self, role: Role) -> Self {
  self.role = role;
  self
  }

  /// Tasks that are spawned here go to these in turn. TRIAL: not for merging.
  pub fn spawn_on(mut self, handles: Vec<ExecutorHandle>) -> Self {
  self.others = Some(Arc::new(Others { handles, next: Default::default() }));
  self
  }

  pub fn build(self) -> std::io::Result<Runtime> {
  let runtime = Runtime::with_config(self.config, self.others)?;
  runtime.built.reactor().borrow().set_role(self.role);
  Ok(runtime)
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
