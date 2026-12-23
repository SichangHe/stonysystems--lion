//! Runs closures that block, on threads that all runtimes share.

use std::collections::VecDeque;
use std::sync::{Condvar, Mutex, MutexGuard, OnceLock, PoisonError};
use std::time::Duration;
use crate::types::join_handle::{JoinHandle, Shared};

type Task = Box<dyn FnOnce() + Send>;

/// As Tokio's.
const MAX_THREADS: usize = 512;
const IDLE: Duration = Duration::from_secs(10);

struct Pool {
  state: Mutex<State>,
  work: Condvar,
  max_threads: usize,
}

#[derive(Default)]
struct State {
  tasks: VecDeque<Task>,
  n_threads: usize,
  /// Waiting. Each of them can take one of `tasks`.
  n_idle: usize,
}

static POOL: OnceLock<Pool> = OnceLock::new();

/// Of `LION_BLOCKING_THREADS`, if set.
fn pool() -> &'static Pool {
  POOL.get_or_init(|| Pool {
    state: Mutex::default(),
    work: Condvar::new(),
    max_threads: std::env::var("LION_BLOCKING_THREADS")
      .ok()
      .and_then(|s| s.parse().ok())
      .filter(|n| *n > 0)
      .unwrap_or(MAX_THREADS),
  })
}

impl Pool {
  fn lock(&self) -> MutexGuard<'_, State> {
    self.state.lock().unwrap_or_else(PoisonError::into_inner)
  }

  /// A closure waits only if the pool has all its threads and they are busy.
  fn push(&'static self, task: Task) {
    let mut state = self.lock();
    state.tasks.push_back(task);
    if state.tasks.len() <= state.n_idle {
      drop(state);
      self.work.notify_one();
    } else if state.n_threads < self.max_threads {
      state.n_threads += 1;
      drop(state);
      let thread = std::thread::Builder::new().name("lion-blocking".into());
      if let Err(e) = thread.spawn(move || self.run()) {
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
        .wait_timeout_while(state, IDLE, |state| state.tasks.is_empty())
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

/// With no current runtime inside `f`.
pub(crate) fn spawn<F, R>(f: F) -> JoinHandle<R>
where
  F: FnOnce() -> R + Send + 'static,
  R: Send + 'static,
{
  let shared = Shared::new();
  let handle = shared.clone().handle(None);
  pool().push(Box::new(move || shared.run(f)));
  handle
}
