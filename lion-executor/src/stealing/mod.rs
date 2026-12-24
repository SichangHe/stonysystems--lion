//! A runtime with several worker threads that take tasks from each other. Nothing here is
//! proven, except the kernels that sockets and timers share with the other runtimes.
//!
//! Each worker has a queue and a reactor. A task woken or spawned on a worker goes to the back
//! of that worker's queue, otherwise to the back of the shared one. A worker without tasks takes
//! a batch from the front of the shared queue, else of another worker's, and starts its first
//! task at once. So being moved never puts more tasks ahead of a task.
//!
//! A task that yields goes to the back of its worker's queue, too. If that is empty, the worker first takes
//! a batch as one without tasks does, and the task goes behind it. So a task that yields for ever keeps no
//! worker from helping the others.
//!
//! A worker with tasks also takes one from the shared queue at its regular look at the reactor. But it never
//! runs two from there in a row while its own queue has one.
//!
//! A socket or timer stays with the reactor of the worker that registered it. That worker's
//! thread then wakes the task, wherever it is. A socket of `block_on`'s thread moves to the first worker that
//! waits for it. But if that has clearly more sockets than the others, it first hands the task over to another
//! worker, a few times at most. Else few workers get most sockets, for as long as those live: the move wakes its
//! task, so a worker whose only task is a new connection looks for work and takes more new connections.
//!
//! While the worker is inside a long poll, its
//! sockets and timers wait: others can take its tasks, but not its reactor.

mod task;

pub(crate) use task::{current_poll, current_task_id, yield_current};
pub use task::yield_to_all;

use crate::blocking::{BlockingPool, ThreadConfig};
use crate::handle::Host;
use crate::types::join_handle::contain;
use crate::types::{Duration, Reactor, WakeCtx};
use crate::{tls, EnterGuard, ExecutorHandle};
use lion_reactor::clock::Clock;
use lion_reactor::{Group, InterruptHandle, IoResult, SocketCount};
use std::cell::{Cell, RefCell};
use std::collections::VecDeque;
use std::future::Future;
use std::panic::{catch_unwind, resume_unwind, AssertUnwindSafe};
use std::pin::pin;
use std::rc::Rc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::{Relaxed, SeqCst}};
use std::sync::{mpsc, Arc, Mutex, MutexGuard};
use std::task::{Poll, Wake, Waker};
use std::thread;
use task::{with_context, AfterPoll, TaskRef, Yielded};

/// As Tokio's rule.
const BLOCKS_A_WORKER: &str = "cannot start a runtime inside a task of another one: `block_on` \
  would keep the thread from its other tasks. Call it inside `block_in_place`";

/// Panics if this thread polls something of a stealing runtime, unless inside `block_in_place`.
#[track_caller]
pub(crate) fn assert_may_block() {
  assert!(tls::stealing_poll_may_block(), "{BLOCKS_A_WORKER}");
}

/// A worker with tasks looks at its reactor and at the shared queue once in so many polls, unless
/// told otherwise, or after `MAX_WAIT`.
const EVENT_INTERVAL: usize = 128;
const MAX_WAIT: u64 = 1000 * TICKS_PER_US;

/// Polls between two reads of the clock, unless they take longer than `LONG_POLL` on average.
const CLOCK_INTERVAL: usize = 4;
const LONG_POLL: u64 = 2 * TICKS_PER_US;

/// Roughly: common CPUs count 2000 to 5000 per microsecond, so `MAX_WAIT` is 0.4 to 1 ms.
#[cfg(all(target_arch = "x86_64", not(miri)))]
const TICKS_PER_US: u64 = 2048;
#[cfg(not(all(target_arch = "x86_64", not(miri))))]
const TICKS_PER_US: u64 = 1000;

/// The CPU's cycle counter, which is much cheaper to read than the clock. It may jump, also
/// backwards, when the thread moves to another CPU. Only for `EventTimer`: nothing that has to be
/// right may use it.
#[cfg(all(target_arch = "x86_64", not(miri)))]
fn ticks() -> u64 {
  // SAFETY: every x86-64 CPU has this instruction, and it touches no memory.
  unsafe { std::arch::x86_64::_rdtsc() }
}

/// Nanoseconds.
#[cfg(not(all(target_arch = "x86_64", not(miri))))]
fn ticks() -> u64 {
  static START: std::sync::OnceLock<std::time::Instant> = std::sync::OnceLock::new();
  START.get_or_init(std::time::Instant::now).elapsed().as_nanos() as u64
}

/// No code that may panic halfway through a change runs under these locks.
fn lock<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
  mutex.lock().unwrap_or_else(|e| e.into_inner())
}

/// First in, first out. On its own cache lines.
#[derive(Default)]
#[repr(align(128))]
struct Queue {
  queued: Mutex<Queued>,
  /// `queued.tasks.len()`, to look at without the lock.
  len: AtomicUsize,
}

#[derive(Default)]
struct Queued {
  tasks: VecDeque<TaskRef>,
  closed: bool,
}

impl Queue {
  fn push(&self, task: TaskRef) {
    let mut queued = lock(&self.queued);
    if queued.closed {
      // The runtime is gone and has finished the task.
      drop(queued);
      return;
    }
    queued.tasks.push_back(task);
    self.len.store(queued.tasks.len(), SeqCst);
  }

  fn pop(&self) -> Option<TaskRef> {
    if self.len.load(SeqCst) == 0 {
      return None;
    }
    let mut queued = lock(&self.queued);
    let task = queued.tasks.pop_front();
    self.len.store(queued.tasks.len(), SeqCst);
    task
  }

  fn close(&self) {
    let mut queued = lock(&self.queued);
    queued.closed = true;
    let tasks = std::mem::take(&mut queued.tasks);
    drop(queued);
    drop(tasks);
  }
}

/// One part of the unfinished tasks. Holds a reference to each, so that shutdown finds the idle
/// ones. A task stays in its part for life, also when it is stolen.
#[derive(Default)]
struct Live {
  tasks: Vec<TaskRef>,
  closed: bool,
}

#[derive(Default)]
#[repr(align(128))]
struct LivePart(Mutex<Live>);

#[derive(Default)]
struct Idle {
  /// The workers that sleep or are about to.
  sleeping: Vec<usize>,
  /// How many were woken to look for tasks and have neither found one nor gone back to sleep.
  n_searching: usize,
}

pub(crate) struct Shared {
  /// Each worker's, then the shared one. Two are locked at once only in this order.
  queues: Box<[Queue]>,
  interrupts: Box<[InterruptHandle]>,
  /// As many parts as workers, each with its own lock: every spawn and every end of a task
  /// changes one.
  live: Box<[LivePart]>,
  idle: Mutex<Idle>,
  /// Someone sleeps and nobody searches. Changed only with `idle` locked.
  wants_wake: AtomicBool,
  shuts_down: AtomicBool,
  /// Workers that have not ended.
  n_running: AtomicUsize,
  /// Nobody waits for the workers to end, so the last one finishes the tasks. Set before `shuts_down`.
  is_orphaned: AtomicBool,
}

thread_local! {
  /// The worker that this thread is.
  static WORKER: Cell<Option<(*const Shared, usize)>> = const { Cell::new(None) };
}

impl Shared {
  fn n_workers(&self) -> usize {
    self.interrupts.len()
  }

  fn injected(&self) -> &Queue {
    &self.queues[self.n_workers()]
  }

  /// Returns the task's waker. `note` gets it before the task can run.
  pub(crate) fn spawn(self: &Arc<Self>, future: impl Future<Output = ()> + Send + 'static, note: impl FnOnce(&Waker)) -> Waker {
    // The tasks that a worker spawns mostly end there, too. The others are spread.
    static N_FROM_OUTSIDE: AtomicUsize = AtomicUsize::new(0);
    let part = self
      .current_worker()
      .unwrap_or_else(|| N_FROM_OUTSIDE.fetch_add(1, Relaxed) % self.n_workers());
    let task = task::new(future, self.clone(), part);
    let waker = task.waker();
    note(&waker);
    let mut live = lock(&self.live[part].0);
    if live.closed {
      drop(live);
      task.finish();
      return waker;
    }
    task.live_idx.store(live.tasks.len(), SeqCst);
    live.tasks.push(task.clone());
    drop(live);
    Self::queue(task);
    waker
  }

  /// The index of the worker that this thread is, if it is one of this runtime.
  fn current_worker(&self) -> Option<usize> {
    WORKER.get().filter(|(shared, _)| std::ptr::eq(*shared, self)).map(|(_, idx)| idx)
  }

  /// Queues a task whose ticket the caller has.
  fn queue(task: TaskRef) {
    match task.shared.current_worker() {
      Some(idx) => {
        // SAFETY: the worker's thread keeps its `Shared`.
        let shared = unsafe { &*Arc::as_ptr(&task.shared) };
        shared.queues[idx].push(task);
        shared.wake_a_worker();
      }
      _ => {
        // Once queued, the task may finish and be freed at any time.
        let shared = task.shared.clone();
        shared.injected().push(task);
        shared.wake_a_worker();
      }
    }
  }

  fn remove_live(&self, task: &TaskRef) {
    let mut live = lock(&self.live[task.live_part as usize].0);
    let idx = task.live_idx.load(SeqCst);
    let ours = live.tasks.swap_remove(idx);
    if let Some(moved) = live.tasks.get(idx) {
      moved.live_idx.store(idx, SeqCst);
    }
    drop(live);
    drop(ours);
  }

  /// Takes the first half of the tasks of `queues[from]`, or this worker's share if that is the
  /// shared queue. Returns the first, to start at once. The others keep their order in this
  /// worker's queue, which must be empty: only its own thread fills it.
  fn take_batch(&self, from: usize, worker: usize) -> Option<TaskRef> {
    if self.queues[from].len.load(SeqCst) == 0 {
      return None;
    }
    let (theirs, ours) = (&self.queues[from], &self.queues[worker]);
    let (mut their_tasks, mut our_tasks);
    if from < worker {
      their_tasks = lock(&theirs.queued);
      our_tasks = lock(&ours.queued);
    } else {
      our_tasks = lock(&ours.queued);
      their_tasks = lock(&theirs.queued);
    }
    debug_assert!(our_tasks.tasks.is_empty());
    let n_sharing = if from == self.n_workers() { self.n_workers() } else { 2 };
    let n = their_tasks.tasks.len().div_ceil(n_sharing);
    // The atomic step: with both locks held, the tickets of the batch go from their `TaskSet`
    // to ours. A log for the liveness proof must note this at the `len.store`s, as others read
    // `len` without the lock; so also in `push` and `pop`. The first one stays in ours while the task is polled.
    let mut batch = their_tasks.tasks.drain(..n);
    let first = batch.next();
    our_tasks.tasks.extend(batch);
    theirs.len.store(their_tasks.tasks.len(), SeqCst);
    ours.len.store(our_tasks.tasks.len(), SeqCst);
    drop((their_tasks, our_tasks));
    // Whoever looked at the queues in the meantime may have seen the batch in neither.
    self.wake_a_worker();
    first
  }

  fn has_queued(&self) -> bool {
    self.queues.iter().any(|q| q.len.load(SeqCst) > 0)
  }

  /// Changes who sleeps and who searches.
  fn with_idle<R>(&self, f: impl FnOnce(&mut Idle) -> R) -> R {
    let mut idle = lock(&self.idle);
    let result = f(&mut idle);
    self.wants_wake.store(!idle.sleeping.is_empty() && idle.n_searching == 0, SeqCst);
    result
  }

  /// To be called after a task was queued or moved. No task is left while a worker sleeps:
  ///
  /// A caller stores the queue's new `len`, then reads `wants_wake`. A worker that goes to sleep, or stops searching
  /// because it found a task, updates `wants_wake`, then looks at all queues. All of these are
  /// `SeqCst`, so in their one order either the caller's read comes after the update, or the
  /// worker's look comes after the store. In the first case the caller wakes a worker, unless
  /// another one searches: that one will stop in one of these two ways, and look. In the second
  /// case the worker sees the task: it does not sleep, or wakes another worker. There is one exception, where
  /// another worker searches: see `Worker::sleep`.
  ///
  /// An interrupt that comes before the sleep keeps the reactor from sleeping, since the event
  /// stays there. `sleep` resets the interrupt before the worker is listed as sleeping.
  fn wake_a_worker(&self) {
    if !self.wants_wake.load(SeqCst) {
      return;
    }
    let worker = self.with_idle(|idle| {
      if idle.n_searching > 0 {
        return None;
      }
      let worker = idle.sleeping.pop()?;
      idle.n_searching = 1;
      Some(worker)
    });
    if let Some(worker) = worker {
      self.interrupts[worker].wake();
    }
  }

  /// Queues a task for any other worker. Returns whether one was woken, or searches already: it will look at
  /// all queues. Else all are busy, and the caller may take the task again.
  fn hand_over(&self, task: TaskRef) -> bool {
    self.injected().push(task);
    self.wake_a_worker();
    self.with_idle(|idle| idle.n_searching > 0)
  }

  /// Drops all tasks. Only once nothing polls any more. The current runtime must be this one, so
  /// that a spawn in a destructor is refused.
  fn finish_tasks(&self) {
    // All parts are closed before the first destructor.
    let mut tasks = Vec::new();
    for part in &self.live {
      let mut live = lock(&part.0);
      live.closed = true;
      tasks.append(&mut live.tasks);
    }
    for task in &tasks {
      task.finish();
    }
    // After that, no wake finds an idle task. One that found it before may still be about to
    // queue it, which a closed queue refuses. A queued task would keep `Shared` alive for good.
    for queue in &self.queues {
      queue.close();
    }
  }

  fn stop_searching(&self) {
    self.with_idle(|idle| idle.n_searching -= 1);
    if self.has_queued() {
      self.wake_a_worker();
    }
  }
}

/// A reactor for the thread that has this.
struct Driver {
  reactor: Reactor,
  interrupt: InterruptHandle,
  group: Group,
}

/// SAFETY: moved only between threads that wait for each other, while nothing else has the `Rc` in
/// `reactor`: a worker's before its first `enter`, that of `block_on` once `is_unshared`. The other parts
/// are not bound to a thread.
unsafe impl Send for Driver {}

impl Driver {
  fn new(group: Group, is_worker: bool) -> std::io::Result<Self> {
    match lion_reactor::Reactor::new() {
      IoResult::Ok((reactor, interrupt)) => {
        reactor.join_group(group, is_worker);
        reactor.accept_returned_timers();
        Ok(Driver { reactor: Reactor::new(reactor), interrupt, group })
      }
      IoResult::Err(e) => Err(std::io::Error::other(format!("{e:?}"))),
    }
  }

  /// Makes this the current thread's reactor, and the runtime of `handle` the current one. A `block_on`
  /// inside then parks this reactor.
  fn enter<'a>(&self, handle: &'a ExecutorHandle) -> EnterGuard<'a> {
    let ctx = Arc::new(WakeCtx::new(self.interrupt.clone()).0);
    handle.enter_with(Some(Host { ctx, group: Some(self.group), reactor: self.reactor.shared().clone() }))
  }

  /// Whether no guard that was made inside `enter` is left. Safe code can keep one.
  fn is_unshared(&self) -> bool {
    Rc::strong_count(self.reactor.shared()) == 1
  }

  /// Handles events, and sleeps until there is one if `may_sleep`.
  fn park(&mut self, may_sleep: bool) {
    let timeout = if may_sleep { None } else { Some(Duration::zero()) };
    // Our wakers do not panic, but a future may give a timer one of its own that does, when woken
    // or dropped. The panic belongs to no task, and its message was printed.
    contain(|| self.reactor.flush_pending_deregister());
    contain(|| self.reactor.park(timeout));
  }
}

/// Tells when a worker with tasks is to look at its reactor. Even `ticks` costs something next to a
/// short poll, so it is read at each poll only if the polls since the last look were long. When they
/// become long, the next look may come only after `CLOCK_INTERVAL` of them.
struct EventTimer {
  /// Rounded up to a multiple of `CLOCK_INTERVAL` while the polls are short.
  event_interval: usize,
  n_polls: usize,
  last_look: u64,
  polls_are_long: bool,
}

impl EventTimer {
  fn new(now: u64, event_interval: usize) -> Self {
    EventTimer { event_interval, n_polls: 0, last_look: now, polls_are_long: false }
  }

  /// To be called before each poll. `ticks` is a parameter for the tests.
  fn is_due(&mut self, ticks: impl FnOnce() -> u64) -> bool {
    self.n_polls += 1;
    // Never twice in a row: each time may put a shared task ahead of the worker's own, which would
    // starve. So with polls above `MAX_WAIT`, the reactor's turn comes at every second one.
    if self.n_polls < 2 || !self.polls_are_long && self.n_polls % CLOCK_INTERVAL != 0 {
      return false;
    }
    let now = ticks();
    // `None`: the counter went backwards. That says nothing about the time, so look now.
    let elapsed = now.checked_sub(self.last_look);
    if self.n_polls < self.event_interval && elapsed.is_some_and(|e| e < MAX_WAIT) {
      return false;
    }
    if let Some(elapsed) = elapsed {
      self.polls_are_long = elapsed > LONG_POLL * self.n_polls as u64;
    }
    self.n_polls = 0;
    self.last_look = now;
    true
  }

  /// The worker slept, and has looked at its reactor.
  fn restart(&mut self, now: u64) {
    self.n_polls = 0;
    self.last_look = now;
  }
}

struct Worker {
  shared: Arc<Shared>,
  handle: ExecutorHandle,
  idx: usize,
  driver: Driver,
  event_interval: usize,
}

impl Worker {
  fn run(mut self) {
    WORKER.set(Some((Arc::as_ptr(&self.shared), self.idx)));
    let handle = self.handle.clone();
    // Dropped before the reactor goes away.
    let _guard = self.driver.enter(&handle);
    let mut event_timer = EventTimer::new(ticks(), self.event_interval);
    // Whether `Idle::n_searching` counts this worker.
    let mut is_searching = false;
    // The last task, if it yielded or was woken in its poll while the own queue was empty. In no queue, so
    // that a batch can go there first.
    let mut yielding = None;
    // Whether the last task came from the shared queue.
    let mut was_shared = false;
    // Whether another worker is to take the last task, so that this one must leave the shared queue alone.
    let mut has_handed_over = false;
    while !self.shared.shuts_down.load(SeqCst) {
      let is_due = event_timer.is_due(ticks);
      if is_due {
        self.driver.park(false);
      }
      // One task of the shared queue then goes ahead of those in the own queue, so that none waits forever.
      // `was_shared` may skip that, which delays nobody: the shared queue had its turn one poll earlier.
      let shared_first = is_due && !(was_shared && self.has_own());
      let hands_over = std::mem::take(&mut has_handed_over);
      let next = if hands_over { self.next_private_task() } else { self.next_task(yielding.take(), shared_first) };
      let Some((task, is_shared)) = next else {
        is_searching = self.sleep(is_searching, hands_over);
        event_timer.restart(ticks());
        continue;
      };
      if is_searching {
        is_searching = false;
        self.shared.stop_searching();
      }
      was_shared = is_shared;
      match task.poll() {
        AfterPoll::Idle => {}
        AfterPoll::Queue(task) => {
          if self.has_own() {
            Shared::queue(task);
          } else {
            yielding = Some(task);
          }
        }
        AfterPoll::Share(task) => has_handed_over = self.shared.hand_over(task),
        AfterPoll::Finished(task) => self.shared.remove_live(&task),
      }
    }
    // As a queued one, it is in `Shared::live`, where the shutdown finds it.
    drop(yielding);
    if self.shared.n_running.fetch_sub(1, SeqCst) == 1 && self.shared.is_orphaned.load(SeqCst) {
      self.shared.finish_tasks();
    }
    WORKER.set(None);
  }

  /// Without a lock: only this thread fills the own queue.
  fn has_own(&self) -> bool {
    self.shared.queues[self.idx].len.load(SeqCst) > 0
  }

  /// And whether it is from the shared queue. `yielding` is no longer alone if the reactor has woken a task
  /// since.
  fn next_task(&self, yielding: Option<TaskRef>, shared_first: bool) -> Option<(TaskRef, bool)> {
    let shared = &self.shared;
    if let Some(yielding) = yielding {
      if !self.has_own() {
        let Some(found) = self.take_from_others() else {
          return Some((yielding, false));
        };
        Shared::queue(yielding);
        return Some(found);
      }
      Shared::queue(yielding);
    }
    let one = if shared_first { shared.injected().pop() } else { None };
    one.map(|task| (task, true))
      .or_else(|| Some((shared.queues[self.idx].pop()?, false)))
      .or_else(|| self.take_from_others())
  }

  /// The own queue must be empty.
  fn take_from_others(&self) -> Option<(TaskRef, bool)> {
    let (shared, idx) = (&self.shared, self.idx);
    let n = shared.n_workers();
    let batch = shared.take_batch(n, idx).map(|task| (task, true));
    batch.or_else(|| self.steal())
  }

  /// The own queue must be empty.
  fn steal(&self) -> Option<(TaskRef, bool)> {
    let (shared, idx) = (&self.shared, self.idx);
    let n = shared.n_workers();
    Some(((1..n).find_map(|i| shared.take_batch((idx + i) % n, idx))?, false))
  }

  /// As `next_task`, but not from the shared queue.
  fn next_private_task(&self) -> Option<(TaskRef, bool)> {
    self.shared.queues[self.idx].pop().map(|task| (task, false)).or_else(|| self.steal())
  }

  /// Sleeps until there may be something to do. Returns whether this worker is counted as
  /// searching now. See `Shared::wake_a_worker`.
  ///
  /// After it handed a task over, this one sleeps although that is still queued, if another worker searches
  /// once this one is listed: that will stop in one of the two ways, and look. This is then listed first, so
  /// woken after most others, and a task that goes on to be handed over mostly gets to one that had it not yet.
  fn sleep(&mut self, is_searching: bool, has_handed_over: bool) -> bool {
    let (shared, idx) = (&self.shared, self.idx);
    self.driver.interrupt.reset();
    let others_look = shared.with_idle(|idle| {
      idle.n_searching -= is_searching as usize;
      let place = if has_handed_over { 0 } else { idle.sleeping.len() };
      idle.sleeping.insert(place, idx);
      has_handed_over && idle.n_searching > 0
    });
    let may_sleep = (others_look || !shared.has_queued()) && !shared.shuts_down.load(SeqCst);
    self.driver.park(may_sleep);
    self.shared.with_idle(|idle| {
      match idle.sleeping.iter().position(|w| *w == idx) {
        // An event ended the sleep, or there was none.
        Some(i) => {
          idle.sleeping.swap_remove(i);
          false
        }
        // Whoever took it out counted it.
        None => true,
      }
    })
  }
}

struct BlockOnWaker {
  is_woken: AtomicBool,
  interrupt: InterruptHandle,
}

impl Wake for BlockOnWaker {
  fn wake(self: Arc<Self>) {
    self.wake_by_ref();
  }

  fn wake_by_ref(self: &Arc<Self>) {
    self.is_woken.store(true, SeqCst);
    self.interrupt.wake();
  }
}

/// The reactor of `block_on`'s future.
enum Guest {
  Here(Driver),
  /// Between two calls of `block_on`, a thread runs the reactor if sockets or timers were left
  /// there: tasks may use them.
  Away { stop: Arc<AtomicBool>, interrupt: InterruptHandle, thread: thread::JoinHandle<Driver> },
}

impl Guest {
  fn send_away(mut driver: Driver) -> Self {
    // Frees sockets that are gone.
    driver.park(false);
    if !driver.reactor.shared().borrow().is_in_use() {
      return Guest::Here(driver);
    }
    let stop = Arc::new(AtomicBool::new(false));
    let (stopped, interrupt) = (stop.clone(), driver.interrupt.clone());
    let thread = thread::spawn(move || {
      loop {
        driver.interrupt.reset();
        if stopped.load(SeqCst) {
          return driver;
        }
        driver.park(true);
      }
    });
    Guest::Away { stop, interrupt, thread }
  }

  fn call_back(self) -> Driver {
    match self {
      Guest::Here(driver) => driver,
      Guest::Away { stop, interrupt, thread } => {
        stop.store(true, SeqCst);
        interrupt.wake();
        thread.join().expect("the thread only parks")
      }
    }
  }
}

/// A runtime whose workers take tasks from each other. The thread in `block_on` is not one of
/// them: it runs only the future given to it.
pub struct StealingRuntime {
  handle: ExecutorHandle,
  shared: Arc<Shared>,
  workers: Vec<thread::JoinHandle<()>>,
  /// Each worker has a sender until it is done. Nothing is sent.
  workers_gone: mpsc::Receiver<()>,
  /// `None` during `block_on`, or for good if a guard of `enter` outlived it.
  guest: RefCell<Option<Guest>>,
  _pool: BlockingPool,
}

impl StealingRuntime {
  pub fn new(n_workers: usize) -> std::io::Result<Self> {
    Self::with_config(n_workers, None, &ThreadConfig::named("lion-worker"), None)
  }

  /// `threads` is for the workers. Without `pool`, runtimes share one.
  pub fn with_config(
    n_workers: usize,
    event_interval: Option<usize>,
    threads: &ThreadConfig,
    pool: Option<BlockingPool>,
  ) -> std::io::Result<Self> {
    assert!(n_workers >= 1, "need at least 1 worker");
    let group = Group::new();
    let drivers = (0..n_workers).map(|_| Driver::new(group, true)).collect::<std::io::Result<Vec<_>>>()?;
    let sockets = SocketCount::new(n_workers);
    for driver in &drivers {
      driver.reactor.shared().borrow().count_sockets(sockets.clone());
    }
    let guest = Guest::Here(Driver::new(group, false)?);
    let pool = pool.unwrap_or_else(BlockingPool::shared);
    let event_interval = event_interval.unwrap_or(EVENT_INTERVAL);
    let shared = Arc::new(Shared {
      queues: (0..=n_workers).map(|_| Queue::default()).collect(),
      interrupts: drivers.iter().map(|d| d.interrupt.clone()).collect(),
      live: (0..n_workers).map(|_| LivePart::default()).collect(),
      idle: Mutex::default(),
      wants_wake: AtomicBool::new(false),
      shuts_down: AtomicBool::new(false),
      n_running: AtomicUsize::new(n_workers),
      is_orphaned: AtomicBool::new(false),
    });
    let (running, workers_gone) = mpsc::channel();
    let mut runtime = StealingRuntime {
      handle: ExecutorHandle::stealing(shared.clone(), Clock::new(false, false), pool.pool().clone(), group),
      shared,
      workers: Vec::new(),
      workers_gone,
      guest: RefCell::new(Some(guest)),
      _pool: pool,
    };
    for (idx, driver) in drivers.into_iter().enumerate() {
      let worker = Worker { shared: runtime.shared.clone(), handle: runtime.handle.clone(), idx, driver, event_interval };
      let running = running.clone();
      // On an error, dropping `runtime` stops the others.
      runtime.workers.push(threads.spawn(move || {
        let _running = running;
        worker.run()
      })?);
    }
    Ok(runtime)
  }

  pub fn handle(&self) -> &ExecutorHandle {
    &self.handle
  }

  pub fn n_workers(&self) -> usize {
    self.shared.n_workers()
  }

  /// Runs `future` on this thread. Tasks run also when no call of this does. Panics in a task of
  /// any runtime, unless inside `block_in_place`.
  pub fn block_on<F: Future>(&self, future: F) -> F::Output {
    assert!(tls::may_block(), "{BLOCKS_A_WORKER}");
    let guest = self.guest.take()
      .expect("this runtime is in `block_on` already, or a guard of `enter` outlived one");
    let mut driver = guest.call_back();
    let guard = driver.enter(&self.handle);
    let result = catch_unwind(AssertUnwindSafe(|| Self::drive(&mut driver, future)));
    drop(guard);
    // Otherwise the reactor has to stay on this thread, so the runtime gives it up. The guard's wrong order
    // panics, but not while the thread panics already.
    if driver.is_unshared() {
      self.guest.replace(Some(Guest::send_away(driver)));
    }
    result.unwrap_or_else(|panic| resume_unwind(panic))
  }

  fn drive<F: Future>(driver: &mut Driver, future: F) -> F::Output {
    let state =
      Arc::new(BlockOnWaker { is_woken: AtomicBool::new(false), interrupt: driver.interrupt.clone() });
    let waker = Waker::from(state.clone());
    let mut future = pin!(future);
    loop {
      state.is_woken.swap(false, SeqCst);
      let (result, yielded) = with_context(&waker, |cx| future.as_mut().poll(cx));
      if let Poll::Ready(output) = result {
        return output;
      }
      loop {
        // Before the look at `is_woken`: a wake sets that, then interrupts.
        driver.interrupt.reset();
        let is_due = yielded != Yielded::No || state.is_woken.load(SeqCst);
        driver.park(!is_due);
        if is_due {
          break;
        }
      }
    }
  }
}

impl StealingRuntime {
  /// Each worker ends once its current poll does.
  fn tell_workers(&self) {
    self.shared.shuts_down.store(true, SeqCst);
    for interrupt in &self.shared.interrupts {
      interrupt.wake();
    }
  }

  /// As dropping it, but waits for the workers' current polls only as long as `limit`, and works also in
  /// one of the runtime's own tasks. The tasks may be dropped later, by the last worker.
  pub fn shutdown_timeout(self, limit: std::time::Duration) {
    self.shared.is_orphaned.store(true, SeqCst);
    self.tell_workers();
    let _ = self.workers_gone.recv_timeout(limit);
  }
}

impl Drop for StealingRuntime {
  /// Waits for the polls that are running, then drops all tasks. In one of the runtime's own tasks,
  /// it cannot wait for itself: it panics, as Tokio's, and the last worker drops the tasks.
  fn drop(&mut self) {
    let was_orphaned = self.shared.is_orphaned.load(SeqCst);
    let is_worker = self.shared.current_worker().is_some();
    if !was_orphaned {
      self.shared.is_orphaned.store(is_worker, SeqCst);
      self.tell_workers();
      if !is_worker {
        for worker in self.workers.drain(..) {
          let _ = worker.join();
        }
        // Nothing polls any more. A spawn from now on, or from a destructor below, is refused.
        let _guard = self.handle.enter();
        self.shared.finish_tasks();
      }
    }
    if let Some(guest) = self.guest.take() {
      drop(guest.call_back());
    }
    if is_worker && !was_orphaned && !thread::panicking() {
      panic!("cannot drop a runtime in one of its own tasks: that would wait for itself");
    }
  }
}

#[cfg(test)]
mod tests {
  use super::*;

  /// After how many polls each look comes, if the counter reads `at(i)` before poll `i`.
  fn looks(n_polls: u64, at: impl Fn(u64) -> u64) -> Vec<u64> {
    let mut timer = EventTimer::new(at(0), EVENT_INTERVAL);
    let mut last = 0;
    let due = (1..=n_polls).filter(|i| timer.is_due(|| at(*i)));
    due.map(|i| i - std::mem::replace(&mut last, i)).collect()
  }

  #[test]
  fn event_timer_looks_in_time_whatever_the_counter_does() {
    const START: u64 = 1 << 40;
    // Short polls, or a counter that stands still: only the number of polls counts.
    assert_eq!(looks(512, |i| START + i), [128; 4]);
    assert_eq!(looks(512, |_| START), [128; 4]);
    // Long ones: first after `CLOCK_INTERVAL`, then never at two polls in a row.
    assert_eq!(looks(10, |i| START + i * 2 * MAX_WAIT), [4, 2, 2, 2]);
    // A step back, however large, is due at the next read, once, and so is a step ahead.
    for after in [0, START - 1, START + 2 * MAX_WAIT, u64::MAX - 1000] {
      let steps = looks(300, |i| if i < 10 { START } else { after + i / 100 });
      assert_eq!(steps[0], 12, "to {after}");
      assert!(steps[1..].iter().all(|n| (2..=128).contains(n)) && steps.len() >= 3, "{steps:?}");
    }
    // It goes backwards all the time.
    assert!(looks(512, |i| START - i).iter().all(|n| *n <= 4));
  }

  /// A wake takes the ticket of an idle task, and queues it only after the runtime is gone.
  #[test]
  fn a_task_queued_after_shutdown_frees_everything() {
    let runtime = StealingRuntime::new(1).unwrap();
    runtime.shared.spawn(std::future::pending(), |_| ());
    let task = lock(&runtime.shared.live[0].0).tasks[0].clone();
    // If the task was not idle, this has it polled once more.
    while !task.note_wake() {
      thread::yield_now();
    }
    let shared = Arc::downgrade(&runtime.shared);
    drop(runtime);
    Shared::queue(task);
    assert_eq!(shared.strong_count(), 0);
  }
}
