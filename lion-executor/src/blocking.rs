#![cfg_attr(verus_keep_ghost, verus::trusted)]
//! Runs closures that block on threads of a pool. Runtimes share one, unless given another.

use std::collections::VecDeque;
use std::sync::{Arc, Condvar, Mutex, MutexGuard, OnceLock, PoisonError};
use std::time::Duration;
use crate::types::join_handle::{JoinHandle, Shared};

type Task = Box<dyn FnOnce() + Send>;

/// As Tokio's.
const MAX_THREADS: usize = 512;
const IDLE: Duration = Duration::from_secs(10);

type Hook = Arc<dyn Fn() + Send + Sync>;

/// How to start threads.
#[derive(Clone)]
pub struct ThreadConfig {
  pub name: Arc<dyn Fn() -> String + Send + Sync>,
  pub stack_size: Option<usize>,
  pub on_start: Option<Hook>,
  pub on_stop: Option<Hook>,
}

impl ThreadConfig {
  pub fn named(name: impl Into<String>) -> Self {
    let name = name.into();
    ThreadConfig { name: Arc::new(move || name.clone()), stack_size: None, on_start: None, on_stop: None }
  }

  pub fn spawn(&self, f: impl FnOnce() + Send + 'static) -> std::io::Result<std::thread::JoinHandle<()>> {
    let mut thread = std::thread::Builder::new().name((self.name)());
    if let Some(size) = self.stack_size {
      thread = thread.stack_size(size);
    }
    let (on_start, on_stop) = (self.on_start.clone(), self.on_stop.clone());
    thread.spawn(move || {
      if let Some(on_start) = on_start {
        on_start();
      }
      f();
      if let Some(on_stop) = on_stop {
        on_stop();
      }
    })
  }
}

#[derive(Clone)]
pub struct PoolConfig {
  pub threads: ThreadConfig,
  /// At least 1.
  pub max_threads: usize,
  /// How long a thread waits for work before it ends.
  pub keep_alive: Duration,
}

impl Default for PoolConfig {
  fn default() -> Self {
    PoolConfig { threads: ThreadConfig::named("lion-blocking"), max_threads: MAX_THREADS, keep_alive: IDLE }
  }
}

#[derive(Clone)]
pub struct BlockingPool(Arc<Pool>);

struct Pool {
  state: Mutex<State>,
  work: Condvar,
  config: PoolConfig,
}

#[derive(Default)]
struct State {
  tasks: VecDeque<Task>,
  n_threads: usize,
  /// Waiting. Each of them can take one of `tasks`.
  n_idle: usize,
}

static SHARED: OnceLock<BlockingPool> = OnceLock::new();

impl BlockingPool {
  pub fn new(config: PoolConfig) -> Self {
    BlockingPool(Arc::new(Pool { state: Mutex::default(), work: Condvar::new(), config }))
  }

  /// With at most `LION_BLOCKING_THREADS` threads, if set.
  pub(crate) fn shared() -> Self {
    let new = || {
      let n = std::env::var("LION_BLOCKING_THREADS").ok().and_then(|s| s.parse().ok()).filter(|n| *n > 0);
      let config = PoolConfig::default();
      BlockingPool::new(PoolConfig { max_threads: n.unwrap_or(config.max_threads), ..config })
    };
    SHARED.get_or_init(new).clone()
  }

  /// Drops `keep` after the handle has the result. There is no current runtime inside `f`.
  pub(crate) fn spawn<F, R>(&self, keep: impl Send + 'static, f: F) -> JoinHandle<R>
  where
    F: FnOnce() -> R + Send + 'static,
    R: Send + 'static,
  {
    let shared = Shared::new();
    let handle = shared.clone().handle(None);
    self.0.push(Box::new(move || {
      shared.run(f);
      drop(keep);
    }));
    handle
  }
}

impl Pool {
  fn lock(&self) -> MutexGuard<'_, State> {
    self.state.lock().unwrap_or_else(PoisonError::into_inner)
  }

  /// A closure waits only if the pool has all its threads and they are busy.
  fn push(self: &Arc<Self>, task: Task) {
    let mut state = self.lock();
    state.tasks.push_back(task);
    if state.tasks.len() <= state.n_idle {
      drop(state);
      self.work.notify_one();
    } else if state.n_threads < self.config.max_threads {
      state.n_threads += 1;
      drop(state);
      let pool = self.clone();
      if let Err(e) = self.config.threads.spawn(move || pool.run()) {
        let mut state = self.lock();
        state.n_threads -= 1;
        // Else one of the others takes the closure.
        assert!(state.n_threads > 0, "cannot start a thread for blocking closures: {e}");
      }
    }
  }

  /// One thread. The closures do not panic: `Shared::run` catches it.
  fn run(&self) {
    let mut state = self.lock();
    loop {
      while let Some(task) = state.tasks.pop_front() {
        drop(state);
        task();
        state = self.lock();
      }
      state.n_idle += 1;
      let (woken, wait) = self
        .work
        .wait_timeout_while(state, self.config.keep_alive, |state| state.tasks.is_empty())
        .unwrap_or_else(PoisonError::into_inner);
      state = woken;
      state.n_idle -= 1;
      if wait.timed_out() {
        state.n_threads -= 1;
        return;
      }
    }
  }
}
