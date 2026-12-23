use crate::runtime::{Builder, EnterGuard, Handle, RuntimeMetrics};
use crate::{JoinHandle, Runtime};
use std::fmt;
use std::future::Future;
use std::marker::PhantomData;
use std::time::Duration;

/// A runtime of one thread whose `spawn_local` needs no `LocalSet`. In Lion `runtime::Runtime` can do
/// that too, if it has one thread; this is for programs that name Tokio's.
pub struct LocalRuntime {
  runtime: Runtime,
}

/// There are none yet, as in Tokio. Not `Send`, as there.
#[derive(Default, Debug)]
#[non_exhaustive]
pub struct LocalOptions {
  _not_send: PhantomData<*mut u8>,
}

impl LocalRuntime {
  pub fn new() -> std::io::Result<LocalRuntime> {
    Builder::new_current_thread().enable_all().build_local(LocalOptions::default())
  }

  pub fn handle(&self) -> &Handle {
    self.runtime.handle()
  }

  /// The task runs only during `block_on`.
  #[track_caller]
  pub fn spawn_local<F: Future<Output: 'static> + 'static>(&self, future: F) -> JoinHandle<F::Output> {
    self.handle().spawn_local(future)
  }

  pub fn spawn_blocking<R: Send + 'static>(&self, f: impl FnOnce() -> R + Send + 'static) -> JoinHandle<R> {
    self.runtime.spawn_blocking(f)
  }

  #[track_caller]
  pub fn block_on<F: Future>(&self, future: F) -> F::Output {
    self.runtime.block_on(future)
  }

  pub fn enter(&self) -> EnterGuard<'_> {
    self.runtime.enter()
  }

  pub fn metrics(&self) -> RuntimeMetrics {
    self.handle().metrics()
  }

  /// As dropping it, which never waits for blocking closures.
  pub fn shutdown_timeout(self, timeout: Duration) {
    self.runtime.shutdown_timeout(timeout);
  }

  /// As `shutdown_timeout`.
  pub fn shutdown_background(self) {
    self.runtime.shutdown_background();
  }
}

impl fmt::Debug for LocalRuntime {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    f.debug_struct("LocalRuntime").finish_non_exhaustive()
  }
}

impl From<Runtime> for LocalRuntime {
  fn from(runtime: Runtime) -> Self {
    LocalRuntime { runtime }
  }
}
