//! Lion's runtimes, made as Tokio's.

use std::collections::HashSet;
use std::io::Result;
use std::sync::mpsc::channel;
use std::sync::{Arc, Barrier};
use std::time::Duration;

use lion::runtime::{Builder as LionBuilder, RuntimeInstance};

/// Tokio's own setting.
const WORKERS_VAR: &str = "TOKIO_WORKER_THREADS";
/// How many tasks a worker may steal at once. 0: it never steals. Without it, Lion's own limit counts. A program made for Tokio cannot ask for this.
const STEAL_VAR: &str = "LION_STEAL_LIMIT";
/// If set, SIGTERM ends the program with `exit`, which runs what waits for that. Not for programs that handle SIGTERM themselves.
const EXIT_VAR: &str = "TOKIO_ON_LION_EXIT_ON_SIGTERM";
/// Lion's own setting for its blocking pool, which all runtimes share.
const MAX_BLOCKING_VAR: &str = "LION_BLOCKING_THREADS";
/// Of that pool, without the setting.
const DEFAULT_MAX_BLOCKING: usize = 512;
/// Far longer than all workers need to start.
const MAX_START: Duration = Duration::from_secs(30);

pub struct Builder {
  lion: LionBuilder,
  /// `None` for a runtime on the thread that calls `block_on`.
  n_workers: Option<usize>,
  thread_name: Option<String>,
}

pub struct Runtime(RuntimeInstance);

fn max_blocking() -> usize {
  let set = std::env::var(MAX_BLOCKING_VAR).ok().and_then(|n| n.parse().ok()).filter(|n| *n > 0);
  set.unwrap_or(DEFAULT_MAX_BLOCKING)
}

/// `None` if not set.
fn number_from_env(name: &str) -> Option<usize> {
  match std::env::var(name) {
    Ok(n) => Some(n.parse().unwrap_or_else(|_| panic!("{name} is no number: {n}"))),
    Err(std::env::VarError::NotPresent) => None,
    Err(e) => panic!("{name}: {e}"),
  }
}

impl Builder {
  pub fn new_current_thread() -> Self {
    Builder { lion: LionBuilder::new_current_thread(), n_workers: None, thread_name: None }
  }

  /// With one worker for each CPU that the process may use, or as many as `TOKIO_WORKER_THREADS` says.
  pub fn new_multi_thread() -> Self {
    let n = number_from_env(WORKERS_VAR).unwrap_or_else(|| std::thread::available_parallelism().map_or(1, |n| n.get()));
    let mut builder = Builder { lion: LionBuilder::new_multi_thread(), n_workers: Some(n), thread_name: None };
    builder.worker_threads(n);
    builder
  }

  /// Lion always has both timers and sockets.
  pub fn enable_all(&mut self) -> &mut Self {
    self
  }

  #[track_caller]
  pub fn worker_threads(&mut self, n: usize) -> &mut Self {
    self.lion.worker_threads(n);
    self.n_workers = self.n_workers.map(|_| n);
    self
  }

  /// For the workers. Threads of the blocking pool keep Lion's name.
  pub fn thread_name(&mut self, name: impl Into<String>) -> &mut Self {
    self.thread_name = Some(name.into());
    self
  }

  /// # Panics
  ///
  /// If Lion's blocking pool has another limit, as that can only be set from outside.
  #[track_caller]
  pub fn max_blocking_threads(&mut self, n: usize) -> &mut Self {
    let max = max_blocking();
    assert!(n == max, "Lion's blocking pool has at most {max} threads, not {n}: start the program with {MAX_BLOCKING_VAR}={n}");
    self
  }

  /// Prints one line that says that the runtime is Lion's.
  ///
  /// # Panics
  ///
  /// If the workers are not that many threads of Lion.
  pub fn build(&mut self) -> Result<Runtime> {
    let steal_limit = number_from_env(STEAL_VAR);
    match steal_limit {
      None => {}
      Some(0) => drop(self.lion.never_steal()),
      Some(n) => drop(self.lion.steal_limit(n)),
    }
    if std::env::var_os(EXIT_VAR).is_some() {
      exit_on_sigterm()?;
    }
    let runtime = self.lion.build()?;
    let threads = match self.n_workers {
      None => "1 thread".into(),
      Some(n) => {
        greet_workers(&runtime, n, self.thread_name.clone())?;
        let steal = match steal_limit {
          None => "steal as Lion does by default".into(),
          Some(0) => "never steal".into(),
          Some(n) => format!("steal up to {n} tasks at once"),
        };
        format!("{n} workers that {steal}")
      }
    };
    eprintln!("tokio-on-lion: this runtime is Lion's, with {threads}, and at most {} for blocking", max_blocking());
    Ok(Runtime(runtime))
  }
}

/// The threads that start later inherit that the signal is blocked, so only the one that waits for it gets it. The caller has to be the
/// only thread so far.
fn exit_on_sigterm() -> Result<()> {
  // SAFETY: both only read or write the set.
  let set = unsafe {
    let mut set = std::mem::zeroed();
    libc::sigemptyset(&mut set);
    libc::sigaddset(&mut set, libc::SIGTERM);
    match libc::pthread_sigmask(libc::SIG_BLOCK, &set, std::ptr::null_mut()) {
      0 => set,
      e => return Err(std::io::Error::from_raw_os_error(e)),
    }
  };
  std::thread::Builder::new().name("exit-on-sigterm".into()).spawn(move || {
    let mut signal = 0;
    // SAFETY: as above.
    let e = unsafe { libc::sigwait(&set, &mut signal) };
    assert_eq!(e, 0, "cannot wait for SIGTERM");
    std::process::exit(0)
  })?;
  Ok(())
}

/// Runs one task on each worker, which checks that it is one of Lion and gives it its name.
fn greet_workers(runtime: &RuntimeInstance, n: usize, name: Option<String>) -> Result<()> {
  let (tx, rx) = channel();
  // Each task holds its worker until all are there. So no worker can run two. If one steals another's task, that one steals too.
  let all_here = Arc::new(Barrier::new(n));
  for _ in 0..n {
    let (tx, all_here, name) = (tx.clone(), all_here.clone(), name.clone());
    runtime.handle().spawn(async move {
      all_here.wait();
      assert!(lion_executor::is_inside_block_on(), "a worker is not Lion's");
      // Linux cuts it, as it does with Tokio's.
      let named = name.map_or(Ok(()), |name| std::fs::write("/proc/thread-self/comm", name));
      let _ = tx.send(named.map(|()| std::thread::current().id()));
    });
  }
  drop(tx);
  let next = |_| rx.recv_timeout(MAX_START).expect("not all workers of Lion run a task");
  let workers = (0..n).map(next).collect::<Result<HashSet<_>>>()?;
  assert_eq!(workers.len(), n, "not all workers are Lion's");
  Ok(())
}

impl Runtime {
  pub fn block_on<F: std::future::Future>(&self, future: F) -> F::Output {
    self.0.block_on(future)
  }
}
