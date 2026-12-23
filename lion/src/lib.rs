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

// Tokio's code, not verified. It needs no runtime.
pub use tokio::{join, pin, select, task_local, try_join};

pub mod task {
  pub use lion_utility_verified::yield_now;
  pub use crate::spawn_blocking;
  pub use crate::{spawn, JoinError, JoinHandle};
  pub use lion_executor::{try_id, AbortHandle, Id};
  pub use lion_utility_verified::task::{spawn_local, JoinSet, LocalEnterGuard, LocalSet};
  pub use lion_executor::coop::{consume_budget, unconstrained, Unconstrained};

  pub mod coop {
    pub use lion_executor::coop::{consume_budget, has_budget_remaining, unconstrained, Unconstrained};
  }

  // Tokio's code, not verified.
  pub use tokio::task::{futures, LocalKey};

  /// Panics outside a task.
  #[track_caller]
  pub fn id() -> Id {
    try_id().expect("Can't get a task id when not inside a task")
  }

  /// Runs `f` here. Other tasks of this thread wait until it is done: unlike Tokio, Lion does
  /// not move them. `f` may use `runtime::Handle::block_on`.
  pub fn block_in_place<R>(f: impl FnOnce() -> R) -> R {
    f()
  }
}

pub mod io {
  /// Traits, helpers and flags that need no runtime. Tokio's code, not verified.
  pub use tokio::io::*;
  pub use lion_utility_verified::io::{stderr, stdin, stdout, Stderr, Stdin, Stdout};

  pub mod unix {
    pub use lion_utility_verified::net::{AsyncFd, AsyncFdReadyGuard, TryIoError};
  }
}

pub mod net {
  pub use lion_utility_verified::net::{lookup_host, TcpListener, TcpSocket, TcpStream, ToSocketAddrs, UdpSocket};
  pub use lion_utility_verified::net::{UnixDatagram, UnixListener, UnixStream};

  pub mod tcp {
    pub use lion_utility_verified::net::tcp::{OwnedReadHalf, OwnedWriteHalf, ReadHalf, WriteHalf};
    pub use lion_utility_verified::net::ReuniteError;
  }

  pub mod unix {
    pub use lion_utility_verified::net::unix::{OwnedReadHalf, OwnedWriteHalf, ReadHalf, SocketAddr, WriteHalf};
    pub use lion_utility_verified::net::ReuniteError;
  }
}

pub mod fs {
  pub use lion_utility_verified::fs::*;
}

pub use lion_utility_verified::{process, signal};

pub mod sync {
  // Thin plain Rust over verified kernels.
  pub use lion_utility_verified::sync::*;
  // Tokio's code, not verified. It needs no runtime.
  pub use tokio::sync::{
    Barrier, BarrierWaitResult, OnceCell, OwnedRwLockMappedWriteGuard, OwnedRwLockReadGuard, OwnedRwLockWriteGuard,
    RwLock, RwLockMappedWriteGuard, RwLockReadGuard, RwLockWriteGuard, SetError, SetOnce, SetOnceError,
  };
}

pub mod time {
  pub use lion_utility_verified::time::{sleep, sleep_until, Sleep};
  pub use lion_utility_verified::time::{
    interval, interval_at, timeout, timeout_at, Duration, Elapsed, Instant, Interval, MissedTickBehavior, Timeout,
  };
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

  impl std::ops::Deref for Runtime {
    type Target = crate::Runtime;

    /// The one that `block_on` drives, for `LocalSet::block_on`.
    fn deref(&self) -> &crate::Runtime {
      self.main()
    }
  }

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
