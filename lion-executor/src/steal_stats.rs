//! Only for measurements: how long thieves hold the locks of others. Each worker writes to memory of its own. Printed as the process exits.

use std::cell::Cell;
use std::io::Write;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
use std::sync::Mutex;
use std::time::Instant;

const N: usize = 40;

#[repr(align(128))]
struct Stats {
  worker: u16,
  robberies: Holds,
  /// The looks before a sleep, which take nothing.
  looks: Holds,
  /// It asked all others, and none had a task.
  searches_in_vain: AtomicU64,
  /// Of tasks. Not of `block_on`'s future.
  polls: AtomicU64,
  /// By a worker that is not the one whose queue the task joined first.
  polls_elsewhere: AtomicU64,
  /// Looks into the queues right before a poll, and how long all of them took.
  looks_before_poll: AtomicU64,
  looks_before_poll_ns: AtomicU64,
}

/// By all threads: a worker other than the one that has the task was woken.
static WAKES_OF_SLEEPERS: AtomicU64 = AtomicU64::new(0);
static TASKS_FROM_WORKERS: AtomicU64 = AtomicU64::new(0);
static TASKS_FROM_OTHER_THREADS: AtomicU64 = AtomicU64::new(0);

struct Holds {
  n: AtomicU64,
  n_empty: AtomicU64,
  n_tasks: AtomicU64,
  longest_ns: AtomicU64,
  tasks_of_longest: AtomicU64,
  /// Entry i: of 2^(i-1) ns up to below 2^i.
  by_length: [AtomicU64; N],
}

/// How many tasks waited in the queue of a worker when one joined it, that one included. One of these for each thread that sends tasks.
/// Entry i up to 16: exactly i. Entry 16 + i: up to 16 * 2^i, and more than the entry before.
struct Lengths([AtomicU64; N]);

static ALL_LENGTHS: Mutex<Vec<&'static Lengths>> = Mutex::new(Vec::new());

fn length_entry(n: usize) -> usize {
  if n <= 16 { n } else { (16 + ((n - 1) / 16).ilog2() as usize + 1).min(N - 1) }
}

fn longest_in(entry: usize) -> u64 {
  if entry <= 16 { entry as u64 } else { 16 << (entry - 16) }
}

pub(crate) fn joined(n_waiting: usize) {
  // Not while the thread ends.
  let _ = MY_LENGTHS.try_with(|mine| {
    let lengths = mine.get().unwrap_or_else(|| {
      let new: &'static Lengths = Box::leak(Box::new(Lengths([const { AtomicU64::new(0) }; N])));
      ALL_LENGTHS.lock().unwrap().push(new);
      mine.set(Some(new));
      new
    });
    add(&lengths.0[length_entry(n_waiting)], 1);
  });
}

/// With p50 and p99: the longest length of the entry in which they lie.
fn lengths_text() -> String {
  let Ok(all) = ALL_LENGTHS.lock() else { return String::new() };
  let counts: Vec<u64> = (0..N).map(|i| all.iter().map(|lengths| lengths.0[i].load(Relaxed)).sum()).collect();
  let n: u64 = counts.iter().sum();
  let percentile = |p: u64| {
    let mut below = 0;
    let entry = counts.iter().position(|count| { below += count; below * 100 >= n * p });
    longest_in(entry.unwrap_or(0))
  };
  let text: Vec<_> = counts.iter().enumerate().filter(|(_, &count)| count > 0).map(|(i, count)| {
    format!("{}{}:{count}", if i > 16 { "<=" } else { "" }, longest_in(i))
  }).collect();
  format!("joined={n} waiting_p50={} waiting_p99={} waiting=[{}]", percentile(50), percentile(99), text.join(" "))
}

static ALL: Mutex<Vec<&'static Stats>> = Mutex::new(Vec::new());

thread_local! {
  static MY_LENGTHS: Cell<Option<&'static Lengths>> = const { Cell::new(None) };
  static MINE: Cell<Option<&'static Stats>> = const { Cell::new(None) };
}

extern "C" {
  fn atexit(f: extern "C" fn()) -> i32;
}

/// Only its worker writes.
fn add(to: &AtomicU64, n: u64) {
  to.store(to.load(Relaxed) + n, Relaxed);
}

impl Holds {
  const fn new() -> Self {
    Holds {
      n: AtomicU64::new(0), n_empty: AtomicU64::new(0), n_tasks: AtomicU64::new(0), longest_ns: AtomicU64::new(0),
      tasks_of_longest: AtomicU64::new(0), by_length: [const { AtomicU64::new(0) }; N],
    }
  }

  fn note(&self, ns: u64, tasks: u64) {
    add(&self.n, 1);
    add(&self.n_empty, u64::from(tasks == 0));
    add(&self.n_tasks, tasks);
    if ns > self.longest_ns.load(Relaxed) {
      self.longest_ns.store(ns, Relaxed);
      self.tasks_of_longest.store(tasks, Relaxed);
    }
    add(&self.by_length[((64 - ns.leading_zeros()) as usize).min(N - 1)], 1);
  }

  fn text(&self) -> String {
    let get = |x: &AtomicU64| x.load(Relaxed);
    let by_length: Vec<_> = self.by_length.iter().enumerate().filter(|(_, n)| get(n) > 0).map(|(i, n)| format!("<{}:{}", 1u64 << i, get(n))).collect();
    format!("n={} empty={} tasks={} longest_ns={} tasks_of_longest={} holds_ns=[{}]", get(&self.n), get(&self.n_empty), get(&self.n_tasks),
      get(&self.longest_ns), get(&self.tasks_of_longest), by_length.join(" "))
  }
}

fn mine(worker: u16) -> &'static Stats {
  if let Some(stats) = MINE.get() { return stats; }
  let stats: &'static Stats = Box::leak(Box::new(Stats { worker, robberies: Holds::new(), looks: Holds::new(), searches_in_vain: AtomicU64::new(0),
    polls: AtomicU64::new(0), polls_elsewhere: AtomicU64::new(0), looks_before_poll: AtomicU64::new(0), looks_before_poll_ns: AtomicU64::new(0) }));
  let mut all = ALL.lock().unwrap();
  // SAFETY: `print` takes nothing and does not unwind.
  if all.is_empty() { unsafe { atexit(print); } }
  all.push(stats);
  MINE.set(Some(stats));
  stats
}

/// `start`: right after the thief got the lock. To be called right before it lets go.
pub(crate) fn robbed(worker: u16, start: Instant, tasks: usize) {
  let ns = start.elapsed().as_nanos() as u64;
  mine(worker).robberies.note(ns, tasks as u64);
}

/// The same for a look. `has_task`: whether it saw one.
pub(crate) fn looked(worker: u16, start: Instant, has_task: bool) {
  let ns = start.elapsed().as_nanos() as u64;
  mine(worker).looks.note(ns, u64::from(has_task));
}

pub(crate) fn woke_a_sleeper() {
  WAKES_OF_SLEEPERS.fetch_add(1, Relaxed);
}

pub(crate) fn searched_in_vain(worker: u16) {
  add(&mine(worker).searches_in_vain, 1);
}

pub(crate) fn spawned(by_worker: bool) {
  if by_worker { &TASKS_FROM_WORKERS } else { &TASKS_FROM_OTHER_THREADS }.fetch_add(1, Relaxed);
}

/// `worker`: this one. `born`: whose queue the task joined first.
pub(crate) fn polled(worker: u16, born: u16) {
  let mine = mine(worker);
  add(&mine.polls, 1);
  add(&mine.polls_elsewhere, u64::from(worker != born));
}

/// It has looked before, or has polled nothing yet. Then the look is not counted.
pub(crate) fn looked_before_poll(start: Instant) {
  let ns = start.elapsed().as_nanos() as u64;
  let Some(mine) = MINE.get() else { return };
  add(&mine.looks_before_poll, 1);
  add(&mine.looks_before_poll_ns, ns);
}

extern "C" fn print() {
  let Ok(all) = ALL.lock() else { return };
  let mut err = std::io::stderr();
  let sum = |f: fn(&Stats) -> &AtomicU64| all.iter().map(|stats| f(stats).load(Relaxed)).sum::<u64>();
  let _ = writeln!(err, "steal-stats all: wakes_of_sleepers={} steals={} stolen_tasks={} searches_in_vain={} polls={} polls_elsewhere={} \
    tasks_from_workers={} tasks_from_other_threads={} looks_before_poll={} looks_before_poll_ns={} {}", WAKES_OF_SLEEPERS.load(Relaxed),
    sum(|s| &s.robberies.n) - sum(|s| &s.robberies.n_empty), sum(|s| &s.robberies.n_tasks), sum(|s| &s.searches_in_vain),
    sum(|s| &s.polls), sum(|s| &s.polls_elsewhere), TASKS_FROM_WORKERS.load(Relaxed), TASKS_FROM_OTHER_THREADS.load(Relaxed),
    sum(|s| &s.looks_before_poll), sum(|s| &s.looks_before_poll_ns), lengths_text());
  for stats in all.iter() {
    let _ = writeln!(err, "steal-stats worker={} robberies: {} | looks: {}", stats.worker, stats.robberies.text(), stats.looks.text());
  }
}

#[cfg(test)]
#[test]
fn lengths_go_to_their_entries() {
  for (n, longest) in [(0, 0), (1, 1), (16, 16), (17, 32), (32, 32), (33, 64), (64, 64), (65, 128), (1000, 1024), (1024, 1024), (1025, 2048)] {
    assert_eq!(longest_in(length_entry(n)), longest);
  }
}
