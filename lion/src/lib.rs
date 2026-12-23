pub mod multi;

pub use lion_executor::Runtime;
pub use lion_executor::RuntimeBuilder;
pub use lion_executor::ExecutorHandle as Handle;

pub use lion_executor::spawn;
pub use lion_executor::spawn_blocking;
pub use lion_executor::JoinHandle;
pub use lion_executor::JoinError;

pub use lion_macro::main;
pub use lion_macro::test;

pub mod task {
  pub use lion_utility_verified::yield_now;
  pub use crate::spawn_blocking;
  pub use crate::{spawn, JoinError, JoinHandle};
  pub use lion_executor::{try_id, AbortHandle, Id};
  pub use lion_utility_verified::task::JoinSet;

  /// Panics outside a task.
  #[track_caller]
  pub fn id() -> Id {
    try_id().expect("Can't get a task id when not inside a task")
  }

  // Trusted compat glue: a LocalSet API mirroring tokio's surface so the SAME
  // source can run on Lion. Lion is current-thread (thread-per-core), so a task
  // spawned "locally" is just a task on this thread's executor; the shim maps
  // spawn_local -> spawn and run_until -> awaiting the future (spawned tasks are
  // driven by the executor regardless of whether the LocalSet is being polled).
  #[derive(Default)]
  pub struct LocalSet;

  impl LocalSet {
    pub fn new() -> Self {
      LocalSet
    }

    pub fn spawn_local<F>(&self, future: F) -> JoinHandle<F::Output>
    where
      F: core::future::Future + Send + 'static,
      F::Output: Send + 'static,
    {
      crate::spawn(future)
    }

    pub async fn run_until<F: core::future::Future>(&self, future: F) -> F::Output {
      future.await
    }

    pub fn enter(&self) -> LocalEnterGuard {
      LocalEnterGuard
    }

    pub fn block_on<F: core::future::Future>(
      &self,
      rt: &crate::runtime::Runtime,
      future: F,
    ) -> F::Output {
      rt.block_on(future)
    }
  }

  pub struct LocalEnterGuard;

  pub fn spawn_local<F>(future: F) -> JoinHandle<F::Output>
  where
    F: core::future::Future + Send + 'static,
    F::Output: Send + 'static,
  {
    crate::spawn(future)
  }

  /// Runs `f` here. Other tasks of this thread wait until it is done: unlike Tokio, Lion does
  /// not move them. `f` may use `runtime::Handle::block_on`.
  pub fn block_in_place<R>(f: impl FnOnce() -> R) -> R {
    f()
  }
}

pub mod io {
  // Lion's TcpStream implements tokio's AsyncRead/AsyncWrite; the read/write
  // extension traits are runtime-agnostic, so re-export tokio's io surface to
  // match its API (lets the same source use `<rt>::io::AsyncReadExt`).
  pub use tokio::io::*;
}

pub mod net {
  // TCP comes from the formally verified lion-utility crate; UdpSocket is not
  // yet ported, so it still comes from the legacy unverified crate.
  pub use lion_utility_verified::net::{TcpListener, TcpSocket, TcpStream, ToSocketAddrs};
  pub use lion_utility_verified::net::UdpSocket;
}

pub mod fs {
  pub use lion_utility_verified::fs::{
    read_to_string, read, write, metadata, remove_file, create_dir_all, rename, copy,
    canonicalize, create_dir, hard_link, read_dir, read_link, remove_dir, remove_dir_all, symlink_metadata,
  };
}

pub mod sync {
  // Cross-task signalling primitives now come from the formally verified
  // lion-utility crate: each is thin trusted glue over the verified WaiterKernel
  // (safety + PassWaker-Contract liveness), with the value/buffer as data-glue.
  pub use lion_utility_verified::sync::*;
}

pub mod time {
  // sleep/sleep_until now come from the formally verified lion-utility crate
  // (verified kernel + thin trusted glue); the rest still come from the legacy
  // unverified utility crate until they are ported.
  pub use lion_utility_verified::time::{sleep, sleep_until, Sleep};
  pub use lion_utility_verified::time::{timeout, interval, interval_at, Duration, Elapsed, Instant, Interval, Timeout};
}

pub mod runtime {
  pub use crate::multi::{MultiRuntime, MultiHandle};
  pub use lion_executor::{EnterGuard, ExecutorHandle as Handle, TryCurrentError};
  use crate::JoinHandle;
  use std::future::Future;
  use std::time::Duration;

  pub struct Builder {
    num_threads: usize,
  }

  impl Builder {
    pub fn new_current_thread() -> Self {
      Self { num_threads: 1 }
    }

    pub fn new_multi_thread() -> Self {
      let num_cpus = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(4);
      Self { num_threads: num_cpus }
    }

    pub fn enable_all(&mut self) -> &mut Self {
      self
    }

    pub fn enable_io(&mut self) -> &mut Self {
      self
    }

    pub fn enable_time(&mut self) -> &mut Self {
      self
    }

    pub fn thread_name(&mut self, _name: &str) -> &mut Self {
      self
    }

    pub fn worker_threads(&mut self, n: usize) -> &mut Self {
      self.num_threads = n;
      self
    }

    pub fn build(&mut self) -> std::io::Result<Runtime> {
      if self.num_threads <= 1 {
        Ok(Runtime::Single(crate::Runtime::new()?))
      } else {
        Ok(Runtime::Multi(MultiRuntime::new(self.num_threads)?))
      }
    }
  }

  /// What `Builder` makes.
  pub enum Runtime {
    Single(crate::Runtime),
    Multi(MultiRuntime),
  }

  pub type RuntimeInstance = Runtime;

  impl Runtime {
    /// Runs all on the thread that calls `block_on`, unlike Tokio's.
    pub fn new() -> std::io::Result<Self> {
      Ok(Runtime::Single(crate::Runtime::new()?))
    }

    /// The one that `block_on` drives.
    fn main(&self) -> &crate::Runtime {
      match self {
        Runtime::Single(rt) => rt,
        Runtime::Multi(rt) => rt.main_runtime(),
      }
    }

    pub fn block_on<F: Future>(&self, future: F) -> F::Output {
      self.main().block_on(future)
    }

    pub fn handle(&self) -> &Handle {
      self.main().handle()
    }

    pub fn enter(&self) -> EnterGuard<'_> {
      self.main().enter()
    }

    pub fn spawn<T: Send + 'static>(&self, future: impl Future<Output = T> + Send + 'static) -> JoinHandle<T> {
      match self {
        Runtime::Single(rt) => rt.spawn(future),
        Runtime::Multi(rt) => rt.handle().spawn(future),
      }
    }

    pub fn spawn_blocking<R: Send + 'static>(&self, f: impl FnOnce() -> R + Send + 'static) -> JoinHandle<R> {
      self.main().spawn_blocking(f)
    }

    /// As dropping it: that never waits for blocking closures.
    pub fn shutdown_background(self) {}

    /// As dropping it: that never waits for blocking closures.
    pub fn shutdown_timeout(self, _timeout: Duration) {}
  }
}
