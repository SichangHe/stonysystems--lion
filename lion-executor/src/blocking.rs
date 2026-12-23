#![cfg_attr(verus_keep_ghost, verus::trusted)]
//! Runs closures that block on threads of a pool. Runtimes share one, unless given another.
//!
//! More threads than cores mostly get in each other's way, but a closure may wait for a later one,
//! so each must start at some time, whatever the others do. So a closure gets a thread at once, an idle or
//! a new one, only if fewer than one per core are active, or if there can be no spare. Beyond that, a spare
//! thread runs nothing and watches the queue: if no thread became free for `PATIENCE`, those that run
//! closures count as blocked until they end them, not as active. The spare then wakes idle threads, or
//! starts its successor and becomes a worker itself.
//!
//! Invariant, whenever the lock is free: for each waiting closure there is a worker that was started or
//! woken and is not here yet, or the spare watches, or no thread could be started. In the last case, each
//! thread that becomes free or takes a closure tries again. If all are blocked by then, the closure waits for
//! the next push, as in Tokio's pool.

use std::collections::VecDeque;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, OnceLock, PoisonError};
use std::time::Duration;
use crate::types::join_handle::{contain, JoinHandle, Shared};

type Task = Box<dyn FnOnce() + Send>;

/// As Tokio's.
const MAX_THREADS: usize = 512;
const IDLE: Duration = Duration::from_secs(10);
/// How long the queue may stand still.
const PATIENCE: Duration = Duration::from_micros(200);
const MAX_PATIENCE: Duration = Duration::from_millis(5);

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

  /// A panic in `name` is an error. One in a hook is only printed, and the thread goes on: others
  /// count on it.
  pub fn spawn(&self, f: impl FnOnce() + Send + 'static) -> std::io::Result<std::thread::JoinHandle<()>> {
    let spawned = catch_unwind(AssertUnwindSafe(|| self.try_spawn(f)));
    spawned.unwrap_or_else(|payload| {
      std::mem::forget(payload);
      Err(std::io::Error::other("cannot name the thread"))
    })
  }

  fn try_spawn(&self, f: impl FnOnce() + Send + 'static) -> std::io::Result<std::thread::JoinHandle<()>> {
    let mut thread = std::thread::Builder::new().name((self.name)());
    if let Some(size) = self.stack_size {
      thread = thread.stack_size(size);
    }
    let (on_start, on_stop) = (self.on_start.clone(), self.on_stop.clone());
    thread.spawn(move || {
      if let Some(on_start) = on_start {
        contain(|| on_start());
      }
      f();
      if let Some(on_stop) = on_stop {
        contain(|| on_stop());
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
  /// How many workers are active without waiting for the spare.
  pub n_eager: usize,
}

impl Default for PoolConfig {
  fn default() -> Self {
    let n_eager = std::thread::available_parallelism().map_or(1, |n| n.get());
    PoolConfig { threads: ThreadConfig::named("lion-blocking"), max_threads: MAX_THREADS, keep_alive: IDLE, n_eager }
  }
}

/// What runtimes have of a pool. Once the last clone is gone, threads end as soon as nothing waits.
/// A closure that comes even later, from a handle, still gets a thread.
#[derive(Clone)]
pub struct BlockingPool(Arc<Owner>);

struct Owner(Arc<Pool>);

impl Drop for Owner {
  fn drop(&mut self) {
    let mut state = self.0.lock();
    state.is_closed = true;
    let idle = std::mem::take(&mut state.idle);
    state.n_coming += idle.len();
    drop(state);
    idle.iter().for_each(|worker| worker.notify_one());
    self.0.watch.notify_all();
  }
}

pub(crate) struct Pool {
  state: Mutex<State>,
  /// For the spare. Notified only while it is `Resting`, or when the pool closes.
  watch: Condvar,
  config: PoolConfig,
  /// So many starts of threads fail.
  #[cfg(test)]
  n_failing: std::sync::atomic::AtomicUsize,
}

#[derive(Default)]
struct State {
  tasks: VecDeque<Task>,
  /// With the spare and those that start.
  n_threads: usize,
  /// The idle workers. The last one is woken first: its cache is warm, and those that are too many
  /// wait long enough to end. Whoever wakes one takes it out and counts it in `n_coming`.
  idle: Vec<Arc<Condvar>>,
  /// Started or woken, but not here yet. Each of them can take one of `tasks`.
  n_coming: usize,
  /// Workers inside a closure.
  n_running: usize,
  /// Those that were so already when the queue last stood still.
  n_blocked: usize,
  /// How often the queue stood still.
  n_stops: u64,
  spare: Spare,
  /// How often a worker took a task after another one, or after it was idle.
  n_moves: u64,
  /// How many threads the spare starts next, at least 1. Doubles while the queue stands still.
  n_grow: usize,
  /// Threads do not wait for more.
  is_closed: bool,
}

#[derive(Clone, Copy, Default, PartialEq, Eq)]
enum Spare {
  /// There is none.
  #[default]
  Gone,
  /// Until the next task that needs it.
  Resting,
  /// Started, or in a timed wait.
  Watching,
}

/// To be done without the lock.
enum Step {
  Start(Role),
  /// It is not in `idle` any more.
  Wake(Arc<Condvar>),
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Role {
  Worker,
  Spare,
}

static SHARED: OnceLock<BlockingPool> = OnceLock::new();

impl State {
  /// The caller has to notify it.
  fn wake_one(&mut self) -> Option<Arc<Condvar>> {
    let worker = self.idle.pop()?;
    self.n_coming += 1;
    Some(worker)
  }
}

impl BlockingPool {
  pub fn new(config: PoolConfig) -> Self {
    BlockingPool(Arc::new(Owner(Arc::new(Pool {
      state: Mutex::default(),
      watch: Condvar::new(),
      config,
      #[cfg(test)]
      n_failing: Default::default(),
    }))))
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

  pub(crate) fn pool(&self) -> &Arc<Pool> {
    &self.0.0
  }
}

impl Pool {
  /// Drops `keep` after the handle has the result. There is no current runtime inside `f`.
  pub(crate) fn spawn<F, R>(self: &Arc<Self>, keep: impl Send + 'static, f: F) -> JoinHandle<R>
  where
    F: FnOnce() -> R + Send + 'static,
    R: Send + 'static,
  {
    let shared = Shared::new();
    let handle = shared.clone().handle(None);
    self.push(Box::new(move || {
      shared.run(f);
      drop(keep);
    }));
    handle
  }

  fn lock(&self) -> MutexGuard<'_, State> {
    self.state.lock().unwrap_or_else(PoisonError::into_inner)
  }

  fn push(self: &Arc<Self>, task: Task) {
    let mut state = self.lock();
    state.tasks.push_back(task);
    let step = self.missing(&mut state);
    drop(state);
    self.take(step);
  }

  /// What to do so that the invariant holds. Counts it already.
  fn missing(&self, state: &mut State) -> Option<Step> {
    if state.tasks.len() <= state.n_coming {
      return None;
    }
    let has_room = state.n_threads < self.config.max_threads;
    let n_active = state.n_running - state.n_blocked + state.n_coming;
    if n_active < self.config.n_eager {
      if let Some(worker) = state.wake_one() {
        return Some(Step::Wake(worker));
      }
      if has_room {
        state.n_threads += 1;
        state.n_coming += 1;
        return Some(Step::Start(Role::Worker));
      }
    }
    match state.spare {
      Spare::Watching => None,
      Spare::Resting => {
        state.spare = Spare::Watching;
        self.watch.notify_one();
        None
      }
      Spare::Gone if has_room => {
        state.n_threads += 1;
        state.spare = Spare::Watching;
        state.n_grow = 1;
        Some(Step::Start(Role::Spare))
      }
      Spare::Gone => state.wake_one().map(Step::Wake),
    }
  }

  /// Not under the lock. If no thread starts, an idle one, the spare or those that are busy go on without.
  fn take(self: &Arc<Self>, step: Option<Step>) {
    let role = match step {
      None => return,
      Some(Step::Wake(worker)) => return worker.notify_one(),
      Some(Step::Start(role)) => role,
    };
    let pool = self.clone();
    let Err(e) = self.spawn_thread(move || pool.run(role)) else { return };
    let mut state = self.lock();
    state.n_threads -= 1;
    match role {
      Role::Worker => state.n_coming -= 1,
      Role::Spare => state.spare = Spare::Gone,
    }
    assert!(state.n_threads > 0, "cannot start a thread for blocking closures: {e}");
    let idle = state.wake_one();
    if idle.is_none() && state.spare == Spare::Resting && !state.tasks.is_empty() {
      state.spare = Spare::Watching;
      self.watch.notify_one();
    }
    drop(state);
    if let Some(idle) = idle {
      idle.notify_one();
    }
  }

  fn spawn_thread(&self, f: impl FnOnce() + Send + 'static) -> std::io::Result<()> {
    #[cfg(test)]
    {
      use std::sync::atomic::Ordering::SeqCst;
      if self.n_failing.fetch_update(SeqCst, SeqCst, |n| n.checked_sub(1)).is_ok() {
        return Err(std::io::ErrorKind::WouldBlock.into());
      }
    }
    self.config.threads.spawn(f).map(drop)
  }

  /// One thread. The closures do not panic: `Shared::run` catches it.
  fn run(self: &Arc<Self>, role: Role) {
    let work = Arc::new(Condvar::new());
    let mut state = self.lock();
    if role == Role::Spare {
      match self.watch(state) {
        Some(guard) => state = guard,
        None => return,
      }
    } else {
      state.n_coming -= 1;
    }
    let mut is_first = true;
    loop {
      while let Some(task) = state.tasks.pop_front() {
        state.n_moves += u64::from(!is_first);
        is_first = false;
        state.n_running += 1;
        let n_stops = state.n_stops;
        let step = self.missing(&mut state);
        drop(state);
        self.take(step);
        task();
        state = self.lock();
        state.n_running -= 1;
        state.n_blocked -= usize::from(n_stops != state.n_stops);
      }
      is_first = false;
      if state.is_closed {
        state.n_threads -= 1;
        return;
      }
      let is_idle = |state: &State| state.idle.iter().rposition(|worker| Arc::ptr_eq(worker, &work));
      state.idle.push(work.clone());
      (state, _) = work
        .wait_timeout_while(state, self.config.keep_alive, |state| is_idle(state).is_some())
        .unwrap_or_else(PoisonError::into_inner);
      match is_idle(&state) {
        None => state.n_coming -= 1,
        Some(i) => {
          state.idle.remove(i);
          if state.tasks.is_empty() {
            state.n_threads -= 1;
            return;
          }
        }
      }
    }
  }

  /// The spare. Returns once it is a worker and there is a task, or with `None` if it should end.
  fn watch<'a>(self: &'a Arc<Self>, mut state: MutexGuard<'a, State>) -> Option<MutexGuard<'a, State>> {
    let mut patience = PATIENCE;
    loop {
      if state.tasks.is_empty() {
        state.spare = Spare::Resting;
        state.n_grow = 1;
        let (woken, _) = self
          .watch
          .wait_timeout_while(state, self.config.keep_alive, |state| state.spare == Spare::Resting && !state.is_closed)
          .unwrap_or_else(PoisonError::into_inner);
        state = woken;
        if state.spare == Spare::Resting {
          state.spare = Spare::Gone;
          state.n_threads -= 1;
          return None;
        }
      }
      let n_moves = state.n_moves;
      let (woken, _) = self
        .watch
        .wait_timeout_while(state, patience, |_| true)
        .unwrap_or_else(PoisonError::into_inner);
      state = woken;
      let last_patience = std::mem::replace(&mut patience, PATIENCE);
      if state.tasks.is_empty() || state.n_moves != n_moves {
        state.n_grow = 1;
        continue;
      }
      state.n_stops += 1;
      state.n_blocked = state.n_running;
      let n_wanted = state.tasks.len().saturating_sub(state.n_coming).min(state.n_grow);
      if n_wanted == 0 {
        // Those that are coming need more time. Not without limit: a push does not end this wait.
        patience = (2 * last_patience).min(MAX_PATIENCE);
        continue;
      }
      if !state.idle.is_empty() {
        let n_kept = state.idle.len().saturating_sub(n_wanted);
        let woken = state.idle.split_off(n_kept);
        state.n_coming += woken.len();
        state.n_grow = (2 * state.n_grow).min(self.config.max_threads);
        woken.iter().for_each(|worker| worker.notify_one());
        continue;
      }
      // One task is for this thread, and one of the new ones is the next spare.
      let n_room = self.config.max_threads - state.n_threads;
      let has_spare = n_room > 0;
      let n_workers = (n_wanted - 1).min(n_room.saturating_sub(1));
      state.n_grow = (2 * state.n_grow).min(self.config.max_threads);
      state.n_threads += usize::from(has_spare) + n_workers;
      state.n_coming += n_workers;
      state.spare = if has_spare { Spare::Watching } else { Spare::Gone };
      drop(state);
      self.take(has_spare.then_some(Step::Start(Role::Spare)));
      for _ in 0..n_workers {
        self.take(Some(Step::Start(Role::Worker)));
      }
      return Some(self.lock());
    }
  }
}

#[cfg(test)]
mod tests {
  use super::*;
  use std::sync::atomic::Ordering::SeqCst;
  use std::sync::mpsc::{channel, Receiver, Sender};

  struct Owned(BlockingPool);

  impl std::ops::Deref for Owned {
    type Target = Arc<Pool>;

    fn deref(&self) -> &Arc<Pool> {
      self.0.pool()
    }
  }

  const LONG: Duration = Duration::from_secs(if cfg!(miri) { 100 } else { 10 });

  fn pool(n_eager: usize, max_threads: usize, keep_alive: Duration) -> Owned {
    Owned(BlockingPool::new(PoolConfig { n_eager, max_threads, keep_alive, ..PoolConfig::default() }))
  }

  /// `n` closures that each wait for the next one. The last one waits for the sender. The
  /// receiver hears when the first has ended.
  fn push_chain(pool: &Owned, n: usize) -> (Sender<()>, Receiver<()>) {
    let (first, ended) = channel();
    let mut done = first;
    for _ in 0..n {
      let (next, wait) = channel();
      pool.push(Box::new(move || {
        let _ = wait.recv();
        let _ = done.send(());
      }));
      done = next;
    }
    (done, ended)
  }

  fn until(what: impl Fn() -> bool) {
    let start = std::time::Instant::now();
    while !what() {
      assert!(start.elapsed() < LONG);
      std::thread::sleep(Duration::from_millis(1));
    }
  }

  #[test]
  fn a_chain_ends_without_another_push() {
    for n_eager in [1, 3] {
      let pool = pool(n_eager, 100, IDLE);
      let (last, ended) = push_chain(&pool, 40);
      until(|| pool.lock().tasks.is_empty());
      last.send(()).unwrap();
      ended.recv_timeout(LONG).unwrap();
    }
  }

  #[test]
  fn at_the_limit_closures_wait_for_a_free_thread() {
    let pool = pool(1, 4, IDLE);
    let (last, ended) = push_chain(&pool, 4);
    until(|| pool.lock().tasks.is_empty());
    assert_eq!(pool.lock().n_threads, 4);
    let (tx, rx) = channel();
    for i in 0..10 {
      let tx = tx.clone();
      pool.push(Box::new(move || tx.send(i).unwrap()));
    }
    std::thread::sleep(20 * PATIENCE);
    let state = pool.lock();
    assert_eq!((state.tasks.len(), state.n_threads), (10, 4));
    drop(state);
    last.send(()).unwrap();
    ended.recv_timeout(LONG).unwrap();
    let mut got: Vec<_> = (0..10).map(|_| rx.recv_timeout(LONG).unwrap()).collect();
    got.sort();
    assert_eq!(got, Vec::from_iter(0..10));
    // The threads are free again, so a chain as long as there are threads still ends.
    let (last, ended) = push_chain(&pool, 4);
    last.send(()).unwrap();
    ended.recv_timeout(LONG).unwrap();
  }

  /// The spare is lost when its successor cannot start. The thread that is free next makes
  /// another, else the chain would never end.
  #[test]
  fn a_free_thread_replaces_a_lost_spare() {
    let pool = pool(1, 100, IDLE);
    let (first, first_ended) = push_chain(&pool, 1);
    until(|| pool.lock().tasks.is_empty());
    pool.n_failing.store(1, SeqCst);
    // The push cannot start a spare.
    let (last, ended) = push_chain(&pool, 1);
    assert_eq!(pool.n_failing.load(SeqCst), 0);
    // The next push can. Then its successor fails, twice.
    pool.n_failing.store(0, SeqCst);
    let (last_2, ended_2) = push_chain(&pool, 1);
    until(|| pool.lock().n_threads >= 2);
    pool.n_failing.store(1000, SeqCst);
    until(|| pool.lock().spare == Spare::Gone);
    let (last_3, ended_3) = push_chain(&pool, 10);
    pool.n_failing.store(0, SeqCst);
    assert!(!pool.lock().tasks.is_empty());
    // One thread becomes free, and nothing is pushed any more.
    first.send(()).unwrap();
    first_ended.recv_timeout(LONG).unwrap();
    until(|| pool.lock().tasks.is_empty());
    for (last, ended) in [(last, ended), (last_2, ended_2), (last_3, ended_3)] {
      last.send(()).unwrap();
      ended.recv_timeout(LONG).unwrap();
    }
  }

  /// Two threads wait for the last closure, for which no worker can start, and nobody pushes any more.
  #[test]
  fn a_resting_spare_replaces_a_worker_that_does_not_start() {
    let pool = pool(2, 100, Duration::from_secs(3600));
    let (last, ended) = push_chain(&pool, 2);
    until(|| pool.lock().tasks.is_empty());
    let (last_2, ended_2) = push_chain(&pool, 1);
    until(|| pool.lock().tasks.is_empty());
    last_2.send(()).unwrap();
    ended_2.recv_timeout(LONG).unwrap();
    // The two are blocked, and the third is free.
    until(|| pool.lock().idle.len() == 1 && pool.lock().spare == Spare::Resting);
    let (last_2, ended_2) = push_chain(&pool, 1);
    until(|| pool.lock().n_running == 3);
    pool.n_failing.store(1, SeqCst);
    pool.push(Box::new(move || {
      last.send(()).unwrap();
      last_2.send(()).unwrap();
    }));
    ended.recv_timeout(LONG / 4).unwrap();
    ended_2.recv_timeout(LONG / 4).unwrap();
    assert_eq!(pool.n_failing.load(SeqCst), 0);
  }

  #[test]
  #[should_panic(expected = "cannot start a thread")]
  fn a_pool_without_any_thread_panics() {
    let pool = pool(1, 4, IDLE);
    pool.n_failing.store(1, SeqCst);
    pool.push(Box::new(|| ()));
  }

  #[test]
  fn panics_in_hooks_and_names_lose_no_closure() {
    let n_names = std::sync::atomic::AtomicUsize::new(0);
    let threads = ThreadConfig {
      // Only the first works.
      name: Arc::new(move || {
        assert_eq!(n_names.fetch_add(1, SeqCst), 0, "a name");
        String::new()
      }),
      on_start: Some(Arc::new(|| panic!("a hook"))),
      ..ThreadConfig::named("")
    };
    let pool = Owned(BlockingPool::new(PoolConfig { threads, n_eager: 4, ..PoolConfig::default() }));
    let (first, first_ended) = push_chain(&pool, 1);
    let (second, second_ended) = push_chain(&pool, 1);
    // Once each failed start is counted back.
    until(|| {
      let state = pool.lock();
      (state.tasks.len(), state.n_threads, state.n_coming) == (1, 1, 0)
    });
    first.send(()).unwrap();
    first_ended.recv_timeout(LONG).unwrap();
    second.send(()).unwrap();
    second_ended.recv_timeout(LONG).unwrap();
  }

  #[test]
  fn all_threads_end_when_idle_and_come_back() {
    let pool = pool(2, 100, Duration::from_millis(5));
    for _ in 0..3 {
      let (last, ended) = push_chain(&pool, 10);
      until(|| pool.lock().tasks.is_empty());
      last.send(()).unwrap();
      ended.recv_timeout(LONG).unwrap();
      until(|| pool.lock().n_threads == 0);
      assert!(pool.lock().spare == Spare::Gone);
    }
  }

  #[test]
  fn threads_end_when_nobody_has_the_pool() {
    for n_eager in [1, 3] {
      let owner = pool(n_eager, 100, Duration::from_secs(3600));
      let pool = Arc::clone(&owner);
      let (last, ended) = push_chain(&owner, 10);
      until(|| pool.lock().tasks.is_empty());
      drop(owner);
      // What came before still ends.
      last.send(()).unwrap();
      ended.recv_timeout(LONG).unwrap();
      until(|| pool.lock().n_threads == 0);
      // So does what comes later.
      let (tx, rx) = channel();
      pool.push(Box::new(move || tx.send(()).unwrap()));
      rx.recv_timeout(LONG).unwrap();
      until(|| pool.lock().n_threads == 0);
    }
  }

  fn nop() -> Task {
    Box::new(|| ())
  }

  /// Else the threads of one burst would take turns for ever, and slow each other down.
  #[test]
  fn a_burst_wakes_no_more_idle_threads_than_may_be_active() {
    let n = if cfg!(miri) { 6 } else { 40 };
    let pool = pool(3, 100, Duration::from_secs(3600));
    let (last, ended) = push_chain(&pool, n);
    until(|| pool.lock().tasks.is_empty());
    last.send(()).unwrap();
    ended.recv_timeout(LONG).unwrap();
    until(|| pool.lock().idle.len() >= n);
    let mut state = pool.lock();
    state.tasks.extend((0..20).map(|_| nop()));
    let mut steps = Vec::new();
    while let Some(step) = pool.missing(&mut state) {
      steps.push(step);
    }
    assert!(state.spare == Spare::Watching);
    drop(state);
    assert!(steps.len() == 3 && steps.iter().all(|step| matches!(step, Step::Wake(_))));
    steps.into_iter().for_each(|step| pool.take(Some(step)));
    until(|| pool.lock().tasks.is_empty());
  }

  #[test]
  fn blocked_threads_do_not_count_as_active() {
    let pool = pool(2, 100, Duration::from_secs(3600));
    let (last, ended) = push_chain(&pool, 2);
    until(|| pool.lock().tasks.is_empty());
    // This one waits for the spare, which finds the two.
    let (tx, rx) = channel();
    pool.push(Box::new(move || tx.send(()).unwrap()));
    rx.recv_timeout(LONG).unwrap();
    until(|| !pool.lock().idle.is_empty());
    let mut state = pool.lock();
    assert_eq!((state.n_running, state.n_blocked), (2, 2));
    state.tasks.push_back(nop());
    let step = pool.missing(&mut state);
    drop(state);
    assert!(matches!(step, Some(Step::Wake(_))));
    pool.take(step);
    last.send(()).unwrap();
    ended.recv_timeout(LONG).unwrap();
    until(|| {
      let state = pool.lock();
      (state.n_running, state.n_blocked, state.n_coming) == (0, 0, 0)
    });
  }

  /// Many short closures from many threads, with some that wait for later ones in between.
  #[test]
  fn nothing_is_lost_under_load() {
    let pool = pool(2, 20, Duration::from_micros(300));
    let n = if cfg!(miri) { 30 } else { 5000 };
    let (tx, rx) = channel();
    std::thread::scope(|s| {
      for _ in 0..4 {
        let (tx, pool) = (tx.clone(), &pool);
        s.spawn(move || {
          for i in 0..n {
            let tx = tx.clone();
            if i % 10 == 0 {
              let (later, wait) = channel();
              pool.push(Box::new(move || {
                wait.recv().unwrap();
                tx.send(()).unwrap();
              }));
              pool.push(Box::new(move || later.send(()).unwrap()));
            } else {
              pool.push(Box::new(move || tx.send(()).unwrap()));
            }
          }
        });
      }
    });
    for _ in 0..4 * n {
      rx.recv_timeout(LONG).unwrap();
    }
  }
}
