pub mod multi;

pub use lion_executor::Runtime;
pub use lion_executor::RuntimeBuilder;
pub use lion_executor::DEFAULT_WAKE_LIMIT;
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
  pub use crate::{JoinError, JoinHandle};
  pub use lion_executor::{AbortHandle, Id};

  pub use lion_executor::{LocalEnterGuard, LocalSet};

  pub fn spawn_local<F>(future: F) -> JoinHandle<F::Output>
  where
    F: core::future::Future + Send + 'static,
    F::Output: Send + 'static,
  {
    lion_executor::spawn_local(future)
  }

  /// Runs `f`, which may block or call `block_on`. If it panics, that goes on here.
  ///
  /// Tokio runs `f` on the current worker, and moves the other tasks off it. Lion runs it on a thread of its own, and the worker waits
  /// for that and runs nothing meanwhile. A socket of this worker that has to wait in `f` gives an error, as no event of it can come.
  /// What `f` spawns, also in `Handle::block_on`, runs elsewhere. If `f` waits for a task that uses a socket from outside of `f`, it may wait forever: see
  /// "Do not wait in `block_in_place`" in `TCB_and_limitations.md`.
  ///
  /// Outside of any runtime, it just calls `f`.
  ///
  /// # Panics
  ///
  /// In a runtime of one thread: all its tasks would wait. Use `spawn_blocking` there.
  #[track_caller]
  pub fn block_in_place<F, R>(f: F) -> R
  where
    F: FnOnce() -> R + Send,
    R: Send,
  {
    if !lion_executor::is_inside_block_on() {
      return f();
    }
    let has_workers = lion_executor::Home::here().is_some();
    assert!(has_workers, "`block_in_place` in a runtime of one thread: use `spawn_blocking`, or a runtime of several threads");
    let (stand_still, works_for) = (lion_reactor::StandStill::new(), lion_executor::WorksFor::here());
    std::thread::scope(|s| {
      s.spawn(move || {
        stand_still.note();
        works_for.run(f)
      })
      .join()
      .unwrap_or_else(|panic| std::panic::resume_unwind(panic))
    })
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
  pub use crate::Runtime;
  pub use crate::multi::{MultiRuntime, MultiHandle};
  pub use crate::Handle;
  pub use lion_executor::TryCurrentError;

  pub struct Builder {
    /// `None` for all on the thread that calls `block_on`.
    num_threads: Option<usize>,
    worker: crate::RuntimeBuilder,
  }

  impl Builder {
    pub fn new_current_thread() -> Self {
      Self { num_threads: None, worker: crate::RuntimeBuilder::new() }
    }

    /// With one worker for each CPU that this process may use, unless `worker_threads` says otherwise.
    pub fn new_multi_thread() -> Self {
      let num_cpus = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(1);
      Self { num_threads: Some(num_cpus), worker: crate::RuntimeBuilder::new() }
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

    /// How many threads run tasks, for `new_multi_thread`; without effect for `new_current_thread`. The thread that calls
    /// `block_on` comes on top. Panics if `n` is 0.
    #[track_caller]
    pub fn worker_threads(&mut self, n: usize) -> &mut Self {
      assert!(n > 0, "Worker threads cannot be set to 0");
      self.num_threads = self.num_threads.map(|_| n);
      self
    }

    /// See `RuntimeBuilder::steal_limit`. Tokio has no such method.
    #[track_caller]
    pub fn steal_limit(&mut self, n: usize) -> &mut Self {
      self.worker = self.worker.clone().steal_limit(n);
      self
    }

    /// How many tasks may wait at a busy worker while others sleep, up to 100 ms beside a long poll. 0: none. See `RuntimeBuilder::wake_limit`. Tokio has no
    /// such method.
    pub fn wake_limit(&mut self, n: usize) -> &mut Self {
      self.worker = self.worker.clone().wake_limit(n);
      self
    }

    /// Each task stays with the worker that got it first. Tokio has no such method.
    pub fn never_steal(&mut self) -> &mut Self {
      self.worker = self.worker.clone().never_steal();
      self
    }

    pub fn build(&mut self) -> std::io::Result<RuntimeInstance> {
      Ok(match self.num_threads {
        None => RuntimeInstance::Single(Runtime::new()?),
        Some(n) => RuntimeInstance::Multi(MultiRuntime::with_workers(n, self.worker.clone())?),
      })
    }
  }

  pub enum RuntimeInstance {
    Single(Runtime),
    Multi(MultiRuntime),
  }

  impl lion_executor::BlockOn for RuntimeInstance {
    fn block_on<F: std::future::Future>(&self, future: F) -> F::Output {
      self.block_on(future)
    }
  }

  impl RuntimeInstance {
    pub fn block_on<F: std::future::Future>(&self, future: F) -> F::Output {
      match self {
        RuntimeInstance::Single(rt) => rt.block_on(future),
        RuntimeInstance::Multi(rt) => rt.block_on(future),
      }
    }

    /// With several threads, gives tasks to the workers in turn.
    pub fn handle(&self) -> &crate::Handle {
      match self {
        RuntimeInstance::Single(rt) => rt.handle(),
        RuntimeInstance::Multi(rt) => rt.handle().executor_handle(),
      }
    }
  }
}
