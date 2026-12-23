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
    pub use lion_executor::coop::{cooperative, poll_proceed, Coop, RestoreOnPending};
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
    pub use lion_utility_verified::net::{AsyncFd, AsyncFdReadyGuard, AsyncFdRegisterError, TryIoError};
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
    pub use lion_utility_verified::net::pipe;
    pub use lion_utility_verified::net::unix::{OwnedReadHalf, OwnedWriteHalf, ReadHalf, SocketAddr, UCred, WriteHalf};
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
  pub use lion_utility_verified::time::{advance, pause, resume, sleep, sleep_until, Sleep};
  pub use lion_utility_verified::time::{
    interval, interval_at, timeout, timeout_at, Duration, Elapsed, Instant, Interval, MissedTickBehavior, Timeout,
  };

  pub mod error {
    pub use lion_utility_verified::time::Elapsed;
  }
}

pub mod runtime {
  pub use crate::multi::{MultiRuntime, MultiHandle};
  pub use lion_executor::{EnterGuard, ExecutorHandle as Handle, RuntimeFlavor, RuntimeId as Id, TryCurrentError};
  use crate::JoinHandle;
  use lion_executor::blocking::{BlockingPool, PoolConfig, ThreadConfig};
  use lion_executor::RuntimeBuilder;
  use std::future::Future;
  use std::sync::Arc;
  use std::time::Duration;

  pub struct Builder {
    /// `None` for all on the thread that calls `block_on`.
    num_threads: Option<usize>,
    event_interval: Option<usize>,
    start_paused: bool,
    /// Else runtimes share a pool.
    pool: Option<PoolConfig>,
  }

  /// Threads are those that run tasks, but not the one that calls `block_on`, and those that run
  /// blocking closures. With any option about threads, the runtime has its own of the latter.
  impl Builder {
    fn new(num_threads: Option<usize>) -> Self {
      Builder { num_threads, event_interval: None, start_paused: false, pool: None }
    }

    pub fn new_current_thread() -> Self {
      Self::new(None)
    }

    pub fn new_multi_thread() -> Self {
      Self::new(Some(std::thread::available_parallelism().map_or(4, |n| n.get())))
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

    fn pool(&mut self) -> &mut PoolConfig {
      self.pool.get_or_insert_with(|| PoolConfig { threads: ThreadConfig::named("lion-worker"), ..Default::default() })
    }

    pub fn thread_name(&mut self, name: impl Into<String>) -> &mut Self {
      let name = name.into();
      self.thread_name_fn(move || name.clone())
    }

    /// Called for each thread.
    pub fn thread_name_fn(&mut self, name: impl Fn() -> String + Send + Sync + 'static) -> &mut Self {
      self.pool().threads.name = Arc::new(name);
      self
    }

    pub fn thread_stack_size(&mut self, bytes: usize) -> &mut Self {
      self.pool().threads.stack_size = Some(bytes);
      self
    }

    /// Runs `f` on each thread before anything else.
    pub fn on_thread_start(&mut self, f: impl Fn() + Send + Sync + 'static) -> &mut Self {
      self.pool().threads.on_start = Some(Arc::new(f));
      self
    }

    /// Runs `f` on each thread before it ends.
    pub fn on_thread_stop(&mut self, f: impl Fn() + Send + Sync + 'static) -> &mut Self {
      self.pool().threads.on_stop = Some(Arc::new(f));
      self
    }

    /// Panics if `n` is 0.
    #[track_caller]
    pub fn max_blocking_threads(&mut self, n: usize) -> &mut Self {
      assert!(n > 0, "Max blocking threads cannot be set to 0");
      self.pool().max_threads = n;
      self
    }

    /// How long a thread for blocking closures waits for the next one, while the runtime is there.
    pub fn thread_keep_alive(&mut self, duration: Duration) -> &mut Self {
      self.pool().keep_alive = duration;
      self
    }

    /// Of `new_multi_thread`, besides the one that calls `block_on`. Panics if `n` is 0.
    #[track_caller]
    pub fn worker_threads(&mut self, n: usize) -> &mut Self {
      assert!(n > 0, "Worker threads cannot be set to 0");
      self.num_threads = self.num_threads.map(|_| n);
      self
    }

    /// After how many tasks to look for events. Panics if `n` is 0.
    #[track_caller]
    pub fn event_interval(&mut self, n: u32) -> &mut Self {
      assert!(n > 0, "event_interval must be greater than 0");
      self.event_interval = Some(n as usize);
      self
    }

    /// See `time::pause`. `build` panics if there may be several threads.
    pub fn start_paused(&mut self, start_paused: bool) -> &mut Self {
      self.start_paused = start_paused;
      self
    }

    pub fn build(&mut self) -> std::io::Result<Runtime> {
      let pool = self.pool.clone().map(BlockingPool::new);
      if let Some(num_threads) = self.num_threads {
        assert!(!self.start_paused, "`start_paused` needs `new_current_thread`");
        let default = ThreadConfig::named("lion-worker");
        let threads = self.pool.as_ref().map_or(&default, |pool| &pool.threads);
        return Ok(Runtime::Multi(MultiRuntime::with_config(num_threads, self.event_interval, threads, pool)?));
      }
      let mut builder = RuntimeBuilder::new().start_paused(self.start_paused);
      if let Some(interval) = self.event_interval {
        builder = builder.event_interval(interval);
      }
      if let Some(pool) = pool {
        builder = builder.blocking_pool(pool);
      }
      Ok(Runtime::Single(builder.build()?))
    }
  }

  /// Counts of a runtime, taken when asked for.
  #[derive(Clone)]
  pub struct RuntimeMetrics {
    n_workers: usize,
    /// Of all threads that run tasks.
    handles: Vec<Handle>,
  }

  impl RuntimeMetrics {
    /// The thread that calls `block_on` counts only if it is the only one.
    pub fn num_workers(&self) -> usize {
      self.n_workers
    }

    /// Tasks that have not finished.
    pub fn num_alive_tasks(&self) -> usize {
      self.handles.iter().map(Handle::n_alive_tasks).sum()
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

    /// With several threads, tasks of its `spawn` all go to one worker, and run also while nobody
    /// calls `block_on`.
    pub fn handle(&self) -> &Handle {
      match self {
        Runtime::Single(rt) => rt.handle(),
        Runtime::Multi(rt) => rt.outside(),
      }
    }

    pub fn metrics(&self) -> RuntimeMetrics {
      let mut handles = match self {
        Runtime::Single(_) => vec![],
        Runtime::Multi(rt) => rt.handle().handles().to_vec(),
      };
      let n_workers = handles.len().max(1);
      handles.push(self.handle().clone());
      RuntimeMetrics { n_workers, handles }
    }

    pub fn enter(&self) -> EnterGuard<'_> {
      self.main().enter()
    }

    /// With several threads, the tasks are spread over the workers, and run also while nobody calls
    /// `block_on`. Those of `lion::spawn` and `Handle::current` stay on the current thread.
    pub fn spawn<T: Send + 'static>(&self, future: impl Future<Output = T> + Send + 'static) -> JoinHandle<T> {
      match self {
        Runtime::Single(rt) => rt.spawn(future),
        Runtime::Multi(rt) => rt.handle().spawn(future),
      }
    }

    pub fn spawn_blocking<R: Send + 'static>(&self, f: impl FnOnce() -> R + Send + 'static) -> JoinHandle<R> {
      self.main().spawn_blocking(f)
    }

    /// As dropping it, but does not wait for the tasks that other threads poll now.
    pub fn shutdown_background(self) {
      self.shutdown_timeout(Duration::ZERO);
    }

    /// As dropping it, but waits only so long for the tasks that other threads poll now. Nothing
    /// here ever waits for blocking closures.
    pub fn shutdown_timeout(self, timeout: Duration) {
      if let Runtime::Multi(rt) = self {
        rt.shutdown_timeout(timeout);
      }
    }
  }
}
