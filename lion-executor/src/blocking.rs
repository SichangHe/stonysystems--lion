#![cfg_attr(verus_keep_ghost, verus::trusted)]
//! Runs closures that block on threads of a pool. Runtimes share one, unless given another.
//!
//! More threads than cores only help if closures wait: for a disk, a lock, or a later closure. So the pool
//! lets about cores * (1 + time waited / CPU time) threads be active, as measured on some closures, but at least
//! one more than cores: it takes over when another one ends. While fewer are active, a new closure gets an idle
//! or a new thread at once. Else it waits.
//!
//! But each closure must start at some time, whatever the others do. So while closures wait, a spare thread
//! runs nothing and watches. It asks the OS about threads that run the same closure for long, or for
//! `PATIENCE` if no closure ends at all. One that sleeps counts as blocked, not as active, until its closure
//! ends. One that computes, or waits for a core, counts so only after `MAX_TURN`. If no closure ends, and all
//! threads sleep, more and more are added. If no more may start, the spare runs closures itself.
//!
//! What this costs, against one thread for each closure or a fixed number of threads:
//! - Each closure takes the lock and some bookkeeping, so empty ones are about a tenth slower.
//!   TODO: a queue without a lock, or one for each core.
//! - It takes some 20 ms until enough threads run for closures that sleep.
//!   TODO: remember how many were useful before.
//! - If other programs compete for the cores, few threads get a smaller part of them than many would. So then
//!   there are up to `MAX_CROWD` threads for each core, but only after some `CROWD_TIME`s. Not where `/proc` or
//!   the CPU time of the process cannot be read.
//! - This can happen without other programs, too. If closures take turns between short computing and short sleep,
//!   it helps, as the measurement sees too little of their sleep. TODO: measure that sleep better instead.
//!   If `n_eager` is more than the cores that the process may use, it only costs threads.
//!   So it does if Linux first divides the CPU time between groups of programs, and the others are in another
//!   group: this is reasoned, not tested.
//! - Closures that sleep on the same lock get many threads, too, which does no good. Tokio's pool does the same.
//! - If more closures than cores compute for `MAX_TURN` or longer, the next one waits so long.
//!
//! Invariant, whenever the lock is free: for each waiting closure there is a worker that was started or
//! woken and is not here yet, or the spare watches, or there can be no spare. In the last case no worker is
//! idle, unless a thread could not be started. Then each push, and each worker that takes a closure, tries again; if all
//! are blocked, the closure waits for that, as in Tokio's pool.

use std::cell::Cell;
use std::collections::{hash_map::RandomState, VecDeque};
use std::hash::BuildHasher;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, OnceLock, PoisonError};
use std::time::{Duration, Instant};
use crate::current::WorksFor;
use crate::types::join_handle::{contain, JoinHandle, Shared};

type Task = Box<dyn FnOnce() + Send>;

/// As Tokio's.
const MAX_THREADS: usize = 512;
const IDLE: Duration = Duration::from_secs(10);
/// How long the queue may stand still.
const PATIENCE: Duration = Duration::from_micros(200);
/// The spare looks less and less often while closures start: each look takes a core from a worker.
const MAX_PATIENCE: Duration = Duration::from_micros(1600);
/// If closures end, the spare asks only about those that run for one to two of these.
const EPOCH: Duration = Duration::from_millis(5);
/// In epochs. A closure that computes for longer lets another one start beside it, as that may be short, or this
/// may spin until that has run.
const MAX_TURN: u64 = 20;
/// About how many threads the spare asks the OS at once. That takes some microseconds for each.
const MAX_ASKED: usize = 32;
/// If closures wait for so long, but the process does not get most of the cores, other programs seem to compete.
/// Far longer than the steps in which the OS counts the time of threads that run, up to 4 ms.
const CROWD_TIME: Duration = Duration::from_millis(20);
/// The process gets less than this part of the cores if some three other threads compete for four cores. A server
/// that alone fills its cores can fall below for a moment, if its workers sleep. So it only counts if as many
/// closures as cores run, and three quarters of those, or of the first `MAX_ASKED`, do not sleep.
const MIN_SHARE: f64 = 0.65;
/// More than it gets on four cores with `MAX_CROWD` threads for each beside two others. On many cores, so few others
/// are no reason for more threads.
const ALONE_SHARE: f64 = 0.95;
/// Threads for each core.
const MAX_CROWD: usize = 4;
/// On average. To ask the OS takes about 1 us, or 10 us if exactly.
const MEASURE_EVERY: u32 = 64;
/// While some waited, but not yet `MIN_WAITS`.
const MEASURE_EVERY_IN_DOUBT: u32 = 8;
const N_AVERAGED: f64 = 64.0;
/// Of so many. If fewer wait, that may be chance, and the spare still adds threads if closures wait for them.
const MIN_WAITS: f64 = 2.0;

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
  /// How many workers are active at least before closures have to wait. The pool takes it for the number of
  /// cores.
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
  /// The lowest bit is whether the next start of a thread fails, and so on. So with -1, all do.
  #[cfg(test)]
  failing: std::sync::atomic::AtomicI64,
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
  /// Of each worker, at a place that it keeps. `None` if free for a new one.
  workers: Vec<Option<Worker>>,
  /// Workers that run a closure and do not count as blocked.
  n_running: usize,
  /// That started.
  n_closures: u64,
  /// Goes on only while closures wait.
  epoch: u64,
  time: TimeSpent,
  /// How many of the last closures that were measured waited, about.
  n_waits: f64,
  /// By `time`, or 0.
  n_useful: usize,
  spare: Spare,
  /// How often a worker took a task after another one, or after it was idle.
  n_moves: u64,
  /// So many are active in any case. Doubles while the queue stands still.
  n_grow: usize,
  /// As `n_grow`, but doubles while other programs seem to compete for the cores.
  n_crowd: usize,
  /// Threads do not wait for more.
  is_closed: bool,
}

struct Worker {
  /// Where the OS tells what the thread does.
  stat: Arc<str>,
  /// Of its last closure, of all that started. So no other one has it.
  closure: u64,
  /// When its last closure started.
  epoch: u64,
  does: Does,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Does {
  /// It is idle, or about to take a closure.
  Nothing,
  Run,
  /// It runs a closure that sleeps, or computes for very long.
  Block,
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
  /// Workers that run a closure and are not known to be blocked, or are about to.
  fn n_active(&self) -> usize {
    self.n_running + self.n_coming
  }

  /// Returns its place in `workers`.
  fn add_worker(&mut self, stat: Arc<str>) -> usize {
    let new = Some(Worker { stat, closure: 0, epoch: 0, does: Does::Nothing });
    let place = self.workers.iter().position(|worker| worker.is_none()).unwrap_or(self.workers.len());
    if place == self.workers.len() {
      self.workers.push(new);
    } else {
      self.workers[place] = new;
    }
    place
  }

  fn worker(&mut self, place: usize) -> &mut Worker {
    self.workers[place].as_mut().expect("no worker there")
  }

  fn start_closure(&mut self, place: usize) {
    self.n_closures += 1;
    let (epoch, closure) = (self.epoch, self.n_closures);
    let worker = self.worker(place);
    (worker.does, worker.epoch, worker.closure) = (Does::Run, epoch, closure);
    self.n_running += 1;
  }

  fn end_closure(&mut self, place: usize) {
    let does = std::mem::replace(&mut self.worker(place).does, Does::Nothing);
    self.n_running -= usize::from(does == Does::Run);
  }

  fn note(&mut self, new: TimeSpent, is_exact: bool, n_cores: usize) {
    // Longer ones count as if they took an epoch, so that one alone does not decide for long.
    let weight = (EPOCH.as_secs_f64() / (new.waited + new.on_cpu)).min(1.0);
    // A closure that waits a moment for a lock may then wait far longer for a core. So the time counts only if
    // measured exactly, which starts now.
    let waited = if is_exact { new.waited } else { 0.0 };
    let sum = &mut self.time;
    sum.waited += waited * weight - sum.waited / N_AVERAGED;
    sum.on_cpu += new.on_cpu * weight - sum.on_cpu / N_AVERAGED;
    self.n_waits += f64::from(new.waited > 0.0) - self.n_waits / N_AVERAGED;
    let share = if self.n_waits > MIN_WAITS { sum.waited / sum.on_cpu } else { 0.0 };
    self.n_useful = (n_cores as f64 * (1.0 + share)) as usize;
  }

  /// The caller has to notify it.
  fn wake_one(&mut self) -> Option<Arc<Condvar>> {
    let worker = self.idle.pop()?;
    self.n_coming += 1;
    Some(worker)
  }
}

/// Runs `f`, which may block, on a thread of the pool. A panic of `f` goes to the handle.
pub fn spawn_blocking<F, R>(f: F) -> JoinHandle<R>
where
  F: FnOnce() -> R + Send + 'static,
  R: Send + 'static,
{
  let works_for = WorksFor::here();
  BlockingPool::shared().pool().spawn((), || works_for.run(f))
}

impl BlockingPool {
  pub fn new(config: PoolConfig) -> Self {
    BlockingPool(Arc::new(Owner(Arc::new(Pool {
      state: Mutex::default(),
      watch: Condvar::new(),
      config,
      #[cfg(test)]
      failing: Default::default(),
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
      shared.run(|| measured(f));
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

  fn n_allowed(&self, state: &State) -> usize {
    (self.config.n_eager + 1).max(state.n_useful).max(state.n_grow).max(state.n_crowd)
  }

  /// What to do so that the invariant holds. Counts it already.
  fn missing(&self, state: &mut State) -> Option<Step> {
    if state.tasks.len() <= state.n_coming {
      return None;
    }
    let has_room = state.n_threads < self.config.max_threads;
    if state.n_active() < self.n_allowed(state) {
      if let Some(worker) = state.wake_one() {
        return Some(Step::Wake(worker));
      }
      // The last thread is for the spare, which can still become a worker.
      if state.n_threads + usize::from(state.spare == Spare::Gone && state.n_threads > 0) < self.config.max_threads {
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
      if self.failing.fetch_update(SeqCst, SeqCst, |bits| Some(bits >> 1)).unwrap() & 1 == 1 {
        return Err(std::io::ErrorKind::WouldBlock.into());
      }
    }
    self.config.threads.spawn(f).map(drop)
  }

  /// One thread. The closures do not panic: `Shared::run` catches it.
  fn run(self: &Arc<Self>, role: Role) {
    let work = Arc::new(Condvar::new());
    let stat = own_stat();
    let mut state = self.lock();
    if role == Role::Spare {
      match self.watch(state) {
        Some(guard) => state = guard,
        None => return,
      }
    } else {
      state.n_coming -= 1;
    }
    let mut place = state.add_worker(stat.clone());
    let mut is_first = true;
    let mut is_new = true;
    loop {
      while let Some(task) = state.tasks.pop_front() {
        state.n_moves += u64::from(!is_first);
        is_first = false;
        state.start_closure(place);
        let is_exact = state.n_waits > 0.5;
        let every = if is_exact && state.n_waits <= MIN_WAITS { MEASURE_EVERY_IN_DOUBT } else { MEASURE_EVERY };
        let step = self.missing(&mut state);
        drop(state);
        self.take(step);
        // Not the thread's first: nothing is in memory yet, so it may wait far longer than all others.
        MEASURE.set((!is_new && is_picked(every)).then_some(is_exact));
        is_new = false;
        task();
        MEASURE.set(None);
        let time = TIME.take();
        state = self.lock();
        state.end_closure(place);
        if let Some(time) = time {
          state.note(time, is_exact, self.config.n_eager);
        }
        let is_too_many = state.n_active() >= self.n_allowed(&state) && !state.is_closed;
        if is_too_many && state.spare == Spare::Gone && !state.tasks.is_empty() {
          // It became a worker when all were blocked, and no more could start. Or it never started.
          state.spare = Spare::Watching;
          state.workers[place] = None;
          match self.watch(state) {
            Some(guard) => state = guard,
            None => return,
          }
          place = state.add_worker(stat.clone());
          continue;
        }
        // Enough others are active, and the spare watches them.
        if is_too_many && state.spare != Spare::Gone {
          if state.spare == Spare::Resting && !state.tasks.is_empty() {
            state.spare = Spare::Watching;
            self.watch.notify_one();
          }
          break;
        }
      }
      is_first = false;
      if state.tasks.is_empty() {
        (state.n_grow, state.n_crowd) = (1, 0);
      }
      if state.is_closed {
        state.n_threads -= 1;
        state.workers[place] = None;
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
            state.workers[place] = None;
            return;
          }
        }
      }
    }
  }

  /// The spare. Returns once it is a worker and there is a task, or with `None` if it should end.
  fn watch<'a>(self: &'a Arc<Self>, mut state: MutexGuard<'a, State>) -> Option<MutexGuard<'a, State>> {
    let mut patience = PATIENCE;
    let mut in_epoch = Duration::ZERO;
    let mut crowd_time = (Instant::now(), cpu_time(OfWhom::Process));
    state.n_grow = 1;
    loop {
      if state.tasks.is_empty() {
        state.spare = Spare::Resting;
        state.n_grow = 1;
        (state, _) = self
          .watch
          .wait_timeout_while(state, self.config.keep_alive, |state| state.spare == Spare::Resting && !state.is_closed)
          .unwrap_or_else(PoisonError::into_inner);
        if state.spare == Spare::Resting {
          state.spare = Spare::Gone;
          state.n_threads -= 1;
          return None;
        }
        patience = PATIENCE;
        crowd_time = (Instant::now(), cpu_time(OfWhom::Process));
      }
      let n_moves = state.n_moves;
      (state, _) = self
        .watch
        .wait_timeout_while(state, patience, |_| true)
        .unwrap_or_else(PoisonError::into_inner);
      if state.tasks.is_empty() {
        continue;
      }
      in_epoch += patience;
      let last_patience = patience;
      if in_epoch >= EPOCH {
        in_epoch = Duration::ZERO;
        state.epoch += 1;
      }
      let stands_still = state.n_moves == n_moves;
      state = self.find_blocked(state, if stands_still { 0 } else { 2 });
      if state.n_moves == n_moves && state.n_active() == 0 {
        patience = PATIENCE;
        state.n_grow = (2 * state.n_grow).min(self.config.max_threads);
      } else {
        patience = (2 * patience).min(MAX_PATIENCE);
        state.n_grow = 1;
      }
      let (start, cpu_start) = crowd_time;
      let elapsed = start.elapsed();
      if elapsed >= CROWD_TIME {
        crowd_time = (Instant::now(), cpu_time(OfWhom::Process));
        let n_cores = self.config.n_eager;
        let share = (crowd_time.1 - cpu_start) / elapsed.as_secs_f64() / n_cores as f64;
        // 0 where the OS does not tell.
        if share > 0.0 && share < MIN_SHARE && state.n_running >= n_cores {
          let running = state.workers.iter().flatten().filter(|worker| worker.does == Does::Run);
          let stats: Vec<_> = running.map(|worker| worker.stat.clone()).take(MAX_ASKED).collect();
          drop(state);
          let n_awake = stats.iter().filter(|stat| !is_sleeping(stat)).count();
          state = self.lock();
          if 4 * n_awake >= 3 * n_cores.min(MAX_ASKED) && !state.tasks.is_empty() {
            state.n_crowd = (2 * state.n_crowd.max(n_cores)).min(MAX_CROWD * n_cores);
          }
        } else if share > ALONE_SHARE {
          state.n_crowd = 0;
        }
      }
      let mut steps = Vec::new();
      while let Some(step) = self.missing(&mut state) {
        steps.push(step);
      }
      if steps.is_empty() && state.n_coming > 0 {
        // Those that are coming need more time.
        patience = (2 * last_patience).min(EPOCH);
      }
      if !steps.is_empty() {
        drop(state);
        steps.into_iter().for_each(|step| self.take(Some(step)));
        state = self.lock();
      }
      if state.n_active() == 0 && !state.tasks.is_empty() {
        // All are blocked, and no more may start, or the OS refuses.
        state.spare = Spare::Gone;
        state.n_grow = 1;
        return Some(state);
      }
    }
  }
}

impl Pool {
  /// Has those workers count as blocked that sleep in a closure that is at least `min_age` epochs old.
  fn find_blocked<'a>(&'a self, mut state: MutexGuard<'a, State>, min_age: u64) -> MutexGuard<'a, State> {
    let epoch = state.epoch;
    let mut asked = Vec::new();
    let mut n_running = 0;
    for (place, worker) in state.workers.iter_mut().enumerate() {
      let Some(worker) = worker.as_mut().filter(|w| w.does == Does::Run) else { continue };
      let age = epoch - worker.epoch;
      if age >= MAX_TURN {
        worker.does = Does::Block;
        n_running += 1;
      } else if age >= min_age {
        asked.push((place, worker.closure, worker.stat.clone()));
      }
    }
    state.n_running -= n_running;
    if asked.is_empty() {
      return state;
    }
    drop(state);
    // Of many, about every n-th. If all of those sleep, so do the others, or nearly all.
    let step = asked.len().div_ceil(MAX_ASKED);
    // Others in each epoch.
    let sleeping: Vec<_> = asked.iter().skip(epoch as usize % step).step_by(step).filter(|(.., stat)| is_sleeping(stat)).collect();
    let all_sleep = sleeping.len() == (asked.len() - epoch as usize % step).div_ceil(step);
    let sleeping = if all_sleep { asked.iter().collect() } else { sleeping };
    let mut state = self.lock();
    for &&(place, closure, _) in &sleeping {
      let worker = state.workers[place].as_mut();
      if let Some(worker) = worker.filter(|w| w.does == Does::Run && w.closure == closure) {
        worker.does = Does::Block;
        state.n_running -= 1;
      }
    }
    state
  }
}

/// The file in which the OS tells what this thread does.
fn own_stat() -> Arc<str> {
  let thread = if cfg!(all(target_os = "linux", not(miri))) {
    std::fs::read_link("/proc/thread-self").ok()
  } else {
    None
  };
  thread.map_or("".into(), |thread| format!("/proc/{}/stat", thread.display()).into())
}

/// Whether the thread of `stat` neither has a core nor waits for one. Where the OS does not tell, all seem to
/// sleep: then more threads start than are useful, but none too few.
fn is_sleeping(stat: &str) -> bool {
  use std::io::Read;
  if stat.is_empty() {
    return true;
  }
  let mut text = [0; 64];
  let n = std::fs::File::open(stat).and_then(|mut file| file.read(&mut text)).unwrap_or(0);
  // Such as "123 (name) S ...". The name has at most 15 bytes, any of them.
  let end_of_name = text[..n].iter().rposition(|byte| *byte == b')');
  end_of_name.and_then(|i| text.get(i + 2)) != Some(&b'R')
}

thread_local! {
  /// Whether the closure that this thread runs is to be measured, and then whether exactly.
  static MEASURE: Cell<Option<bool>> = const { Cell::new(None) };
  /// The result.
  static TIME: Cell<Option<TimeSpent>> = const { Cell::new(None) };
}

/// True for one of `every`, without a pattern that the program's closures could follow, too.
fn is_picked(every: u32) -> bool {
  thread_local! {
    static RANDOM: Cell<u32> = Cell::new(RandomState::new().hash_one(0) as u32 | 1);
  }
  // Marsaglia's xorshift.
  let mut x = RANDOM.get();
  x ^= x << 13;
  x ^= x >> 17;
  x ^= x << 5;
  RANDOM.set(x);
  x < u32::MAX / every
}

/// In seconds.
#[derive(Clone, Copy, Default)]
struct TimeSpent {
  /// Without a core, except, if measured exactly and the OS tells, for the time it waited for one. Else, 0 if the thread never
  /// gave its own up.
  waited: f64,
  on_cpu: f64,
}

/// Runs `f`, the closure itself: what the pool does around it says nothing about how long that waits.
fn measured<R>(f: impl FnOnce() -> R) -> R {
  let Some(is_exact) = MEASURE.take() else { return f() };
  let queued_before = if is_exact { time_queued() } else { None };
  let (n_waits, start, cpu_start) = (n_waits(), Instant::now(), cpu_time(OfWhom::Thread));
  let result = f();
  let on_cpu = cpu_time(OfWhom::Thread) - cpu_start;
  let elapsed = start.elapsed().as_secs_f64();
  let mut waited = if self::n_waits() > n_waits { elapsed - on_cpu } else { 0.0 };
  if let (Some(before), Some(after)) = (queued_before, queued_before.and_then(|_| time_queued())) {
    waited -= after - before;
  }
  // Where the OS does not tell, closures seem not to wait.
  TIME.set((on_cpu > 0.0).then_some(TimeSpent { waited: waited.max(0.0), on_cpu }));
  result
}

/// How long this thread had something to do, but no core, in its life.
///
/// TODO: slow, about 5 us, as it opens and reads a file each time. A file kept open for each thread would
/// be faster, but use up to 512 descriptors.
#[cfg(all(target_os = "linux", not(miri)))]
fn time_queued() -> Option<f64> {
  use std::io::Read;
  let mut text = [0; 80];
  let n = std::fs::File::open("/proc/thread-self/schedstat").ok()?.read(&mut text).ok()?;
  let nanos: u64 = std::str::from_utf8(&text[..n]).ok()?.split(' ').nth(1)?.parse().ok()?;
  Some(nanos as f64 * 1e-9)
}

#[derive(Clone, Copy)]
enum OfWhom {
  Thread,
  Process,
}

/// In seconds.
#[cfg(all(target_os = "linux", not(miri)))]
fn cpu_time(of: OfWhom) -> f64 {
  let clock = match of {
    OfWhom::Thread => libc::CLOCK_THREAD_CPUTIME_ID,
    OfWhom::Process => libc::CLOCK_PROCESS_CPUTIME_ID,
  };
  let mut time = libc::timespec { tv_sec: 0, tv_nsec: 0 };
  // SAFETY: it only writes to `time`.
  unsafe { libc::clock_gettime(clock, &mut time) };
  time.tv_sec as f64 + time.tv_nsec as f64 * 1e-9
}

/// How often this thread gave up its core to wait.
#[cfg(all(target_os = "linux", not(miri)))]
fn n_waits() -> i64 {
  let mut usage = std::mem::MaybeUninit::<libc::rusage>::zeroed();
  // SAFETY: it only writes to `usage`, for which all zeros is a value.
  unsafe {
    libc::getrusage(libc::RUSAGE_THREAD, usage.as_mut_ptr());
    usage.assume_init().ru_nvcsw as i64
  }
}

#[cfg(not(all(target_os = "linux", not(miri))))]
fn time_queued() -> Option<f64> {
  None
}

#[cfg(not(all(target_os = "linux", not(miri))))]
fn cpu_time(_: OfWhom) -> f64 {
  0.0
}

#[cfg(not(all(target_os = "linux", not(miri))))]
fn n_waits() -> i64 {
  0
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
    pool.failing.store(1, SeqCst);
    // The push cannot start a second worker.
    let (last, ended) = push_chain(&pool, 1);
    assert_eq!(pool.failing.load(SeqCst), 0);
    // The next push can, but then this cannot start a spare, and nobody can.
    pool.failing.store(-2, SeqCst);
    let (last_2, ended_2) = push_chain(&pool, 1);
    until(|| pool.lock().tasks.len() == 1);
    until(|| pool.lock().spare == Spare::Gone);
    let (last_3, ended_3) = push_chain(&pool, 10);
    pool.failing.store(0, SeqCst);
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
    let pool = pool(1, 100, Duration::from_secs(3600));
    let (last, ended) = push_chain(&pool, 2);
    until(|| pool.lock().tasks.is_empty());
    let (last_2, ended_2) = push_chain(&pool, 1);
    until(|| pool.lock().tasks.is_empty());
    last_2.send(()).unwrap();
    ended_2.recv_timeout(LONG).unwrap();
    // The two are blocked, and the third is free.
    until(|| pool.lock().idle.len() == 1 && pool.lock().spare == Spare::Resting);
    let (last_2, ended_2) = push_chain(&pool, 1);
    until(|| pool.lock().tasks.is_empty());
    pool.failing.store(1, SeqCst);
    pool.push(Box::new(move || {
      last.send(()).unwrap();
      last_2.send(()).unwrap();
    }));
    ended.recv_timeout(LONG / 4).unwrap();
    ended_2.recv_timeout(LONG / 4).unwrap();
    assert_eq!(pool.failing.load(SeqCst), 0);
  }

  #[test]
  #[should_panic(expected = "cannot start a thread")]
  fn a_pool_without_any_thread_panics() {
    let pool = pool(1, 4, IDLE);
    pool.failing.store(1, SeqCst);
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

  fn n_blocked(state: &State) -> usize {
    state.workers.iter().flatten().filter(|worker| worker.does == Does::Block).count()
  }

  /// More of them would only take turns on the cores, unless other programs compete for these.
  #[test]
  #[cfg_attr(not(target_os = "linux"), ignore)]
  #[cfg_attr(miri, ignore)]
  fn closures_that_compute_get_few_threads() {
    let pool = pool(2, 100, IDLE);
    let (tx, rx) = channel();
    for _ in 0..200 {
      let tx = tx.clone();
      pool.push(Box::new(move || {
        let start = cpu_time(OfWhom::Thread);
        while cpu_time(OfWhom::Thread) - start < 2e-3 {}
        tx.send(()).unwrap();
      }));
    }
    (0..200).for_each(|_| rx.recv_timeout(LONG).unwrap());
    // The spare and 3 workers, or 8 if other programs keep the machine busy, and some that finish a closure.
    let n_threads = pool.lock().n_threads;
    assert!(n_threads <= 16, "{n_threads} threads");
  }

  /// As many as may be there at once, first blocked, then with closures that compute.
  #[test]
  fn few_threads_are_active_after_all_were_blocked() {
    let n = if cfg!(miri) { 6 } else { 40 };
    let pool = pool(2, n, IDLE);
    let (last, ended) = push_chain(&pool, n);
    until(|| pool.lock().tasks.is_empty());
    assert!(pool.lock().spare == Spare::Gone);
    let n_active = Arc::new(std::sync::atomic::AtomicUsize::new(0));
    let (tx, rx) = channel();
    let n_closures = if cfg!(miri) { 50 } else { 2000 };
    for _ in 0..n_closures {
      let (n_active, tx) = (n_active.clone(), tx.clone());
      pool.push(Box::new(move || {
        let n = n_active.fetch_add(1, SeqCst) + 1;
        let start = cpu_time(OfWhom::Thread);
        while !cfg!(miri) && cpu_time(OfWhom::Thread) - start < 2e-4 {}
        n_active.fetch_sub(1, SeqCst);
        tx.send(n).unwrap();
      }));
    }
    last.send(()).unwrap();
    ended.recv_timeout(LONG).unwrap();
    let most: Vec<_> = (0..n_closures).map(|_| rx.recv_timeout(LONG).unwrap()).skip(n_closures / 2).collect();
    let most = most.into_iter().max().unwrap();
    assert!(cfg!(any(miri, not(target_os = "linux"))) || most <= 16, "{most} at once");
  }

  /// Threads that start slowly are no reason to start more.
  #[test]
  #[cfg_attr(not(target_os = "linux"), ignore)]
  #[cfg_attr(miri, ignore)]
  fn slow_starts_of_threads_add_no_more() {
    let n_started = std::sync::atomic::AtomicUsize::new(0);
    // All but the spare, which is the fourth.
    let on_start = move || {
      if n_started.fetch_add(1, SeqCst) != 3 {
        std::thread::sleep(Duration::from_millis(50));
      }
    };
    let threads = ThreadConfig { on_start: Some(Arc::new(on_start)), ..ThreadConfig::named("") };
    let pool = Owned(BlockingPool::new(PoolConfig { threads, n_eager: 2, ..PoolConfig::default() }));
    let (tx, rx) = channel();
    for _ in 0..200 {
      let tx = tx.clone();
      pool.push(Box::new(move || {
        let start = cpu_time(OfWhom::Thread);
        while cpu_time(OfWhom::Thread) - start < 1e-3 {}
        tx.send(()).unwrap();
      }));
    }
    (0..200).for_each(|_| rx.recv_timeout(LONG).unwrap());
    let n_threads = pool.lock().n_threads;
    assert!(n_threads <= 16, "{n_threads} threads");
  }

  /// Also if the queue never empties. Real competition would need other programs on the same cores.
  #[test]
  #[cfg_attr(not(target_os = "linux"), ignore)]
  #[cfg_attr(miri, ignore)]
  fn threads_against_other_programs_go_once_those_are_gone() {
    if std::thread::available_parallelism().unwrap().get() < 2 {
      return;
    }
    let pool = pool(2, 100, IDLE);
    let stop = Arc::new(std::sync::atomic::AtomicBool::new(false));
    fn work(pool: Arc<Pool>, stop: Arc<std::sync::atomic::AtomicBool>) {
      let start = Instant::now();
      while start.elapsed() < Duration::from_micros(500) {}
      if !stop.load(SeqCst) {
        let next = pool.clone();
        pool.push(Box::new(move || work(next, stop)));
      }
    }
    for _ in 0..200 {
      let (next, stop) = (Arc::clone(&pool), stop.clone());
      pool.push(Box::new(move || work(next, stop)));
    }
    pool.lock().n_crowd = MAX_CROWD * 2;
    // If other programs do keep the machine busy, it may rightly stay. So this fails only if the process had the
    // two cores for itself for some time.
    let mut n_alone = 0;
    let start = Instant::now();
    while pool.lock().n_crowd != 0 && start.elapsed() < LONG {
      let (window, cpu_start) = (Instant::now(), cpu_time(OfWhom::Process));
      while pool.lock().n_crowd != 0 && window.elapsed() < Duration::from_millis(200) {
        std::thread::sleep(Duration::from_millis(1));
      }
      let share = (cpu_time(OfWhom::Process) - cpu_start) / window.elapsed().as_secs_f64() / 2.0;
      n_alone += usize::from(share > 0.98);
      assert!(n_alone < 5 || pool.lock().n_crowd == 0, "too many threads for a second");
    }
    assert!(!pool.lock().tasks.is_empty());
    stop.store(true, SeqCst);
  }

  /// Else a closure that waits so for a later one would hang.
  #[test]
  #[cfg_attr(miri, ignore)]
  fn closures_that_spin_do_not_hold_up_others_for_ever() {
    let pool = pool(1, 100, IDLE);
    let has_run = Arc::new(std::sync::atomic::AtomicBool::new(false));
    let (tx, rx) = channel();
    for _ in 0..4 {
      let (has_run, tx) = (has_run.clone(), tx.clone());
      pool.push(Box::new(move || {
        while !has_run.load(SeqCst) {
          std::hint::spin_loop();
        }
        tx.send(()).unwrap();
      }));
    }
    pool.push(Box::new(move || has_run.store(true, SeqCst)));
    (0..4).for_each(|_| rx.recv_timeout(LONG).unwrap());
  }

  fn nop() -> Task {
    Box::new(|| ())
  }

  /// Else the threads of one burst would take turns for ever, and slow each other down. One more than cores.
  #[test]
  fn a_burst_wakes_no_more_idle_threads_than_may_be_active() {
    let n = if cfg!(miri) { 6 } else { 40 };
    let pool = pool(2, 100, Duration::from_secs(3600));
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
  fn more_threads_are_active_if_closures_wait() {
    let mut state = State::default();
    let mut useful = |n, waited, on_cpu| {
      (0..n).for_each(|_| state.note(TimeSpent { waited, on_cpu }, true, 4));
      state.n_useful
    };
    assert_eq!(useful(1, 0.0, 1e-5), 4);
    // They wait nine tenths of their time.
    assert!((38..=40).contains(&useful(3000, 9e-5, 1e-5)));
    // One long closure changes little.
    assert!(useful(1, 0.0, 10.0) >= 5);
    // Few that wait for long matter as much as many that wait for short.
    (0..300).for_each(|_| {
      useful(9, 0.0, 1e-5);
      useful(1, 3e-3, 1e-5);
    });
    assert!(useful(1, 0.0, 1e-5) > 80);
    assert_eq!(useful(5000, 0.0, 1e-5), 4);
    // Two that wait may be chance.
    assert_eq!(useful(2, 1e-3, 1e-5), 4);
    assert!(useful(1, 1e-3, 1e-5) > 4);
    // How long they waited for a core as well is not known.
    let mut state = State::default();
    (0..100).for_each(|_| state.note(TimeSpent { waited: 1e-3, on_cpu: 1e-5 }, false, 4));
    assert_eq!(state.n_useful, 4);
  }

  #[test]
  fn blocked_threads_do_not_count_as_active() {
    let pool = pool(1, 100, Duration::from_secs(3600));
    let (last, ended) = push_chain(&pool, 2);
    until(|| pool.lock().tasks.is_empty());
    // This one waits for the spare, which finds the two.
    let (tx, rx) = channel();
    pool.push(Box::new(move || tx.send(()).unwrap()));
    rx.recv_timeout(LONG).unwrap();
    until(|| !pool.lock().idle.is_empty());
    let mut state = pool.lock();
    assert_eq!((state.n_active(), n_blocked(&state)), (0, 2));
    state.tasks.push_back(nop());
    let step = pool.missing(&mut state);
    drop(state);
    assert!(matches!(step, Some(Step::Wake(_))));
    pool.take(step);
    last.send(()).unwrap();
    ended.recv_timeout(LONG).unwrap();
    until(|| {
      let state = pool.lock();
      (state.n_active(), n_blocked(&state)) == (0, 0)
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
