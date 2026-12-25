//! TRIAL, ONLY TO MEASURE. NOTHING HERE IS PROVEN, and with it the crate does not verify.
//!
//! Two choices of Tokio for a task that is woken, each off unless its environment variable is `1`:
//! - `LION_TRIAL_WAKERS_QUEUE`: a worker that wakes an idle task of another worker takes it over, as if it stole it, into its own queue.
//!   Other threads still send it to its last worker.
//! - `LION_TRIAL_SLOT`: a task that a worker wakes or spawns into its own queue runs next. No other worker can steal it. The one that was to run next
//!   goes to the back. After `MAX_RUNS` such runs in a row, tasks go to the back until one from the queue has run.
//!
//! The slot is the front of the queue plus a mark, both under the lock of the queue. So it costs no lock of its own, unlike a queue
//! beside it, and Lion's worker still finds each task in one place.

use std::sync::atomic::{AtomicBool, AtomicU8, Ordering::Relaxed};
use std::sync::OnceLock;
use super::*;
use crate::tls;
use crate::types::table::Table;

/// Tokio's `MAX_LIFO_POLLS_PER_TICK`.
const MAX_RUNS: u8 = 3;

#[derive(Clone, Copy)]
struct Choices {
  wakers_queue: bool,
  slot: bool,
}

#[inline(always)]
fn choices() -> Choices {
  static CHOICES: OnceLock<Choices> = OnceLock::new();
  *CHOICES.get_or_init(|| {
    let on = |name| match std::env::var(name).as_deref() {
      Err(_) | Ok("0") => false,
      Ok("1") => true,
      Ok(other) => panic!("{name} must be 0 or 1, not {other}"),
    };
    Choices { wakers_queue: on("LION_TRIAL_WAKERS_QUEUE"), slot: on("LION_TRIAL_SLOT") }
  })
}

/// For a line at the start of a program, so that a measurement can check what it measures.
pub fn describe_trial() -> &'static str {
  match choices() {
    Choices { wakers_queue: false, slot: false } => "last worker's queue, no slot",
    Choices { wakers_queue: false, slot: true } => "last worker's queue, slot",
    Choices { wakers_queue: true, slot: false } => "waker's queue, no slot",
    Choices { wakers_queue: true, slot: true } => "waker's queue, slot",
  }
}

/// Changes only under the lock of its queue.
pub struct Slot {
  is_full: AtomicBool,
  n_runs: AtomicU8,
}

impl Slot {
  pub const fn new() -> Self {
    Slot { is_full: AtomicBool::new(false), n_runs: AtomicU8::new(0) }
  }
}

impl Locked<'_> {
  fn ptrs(&mut self) -> &mut VecDeque<TaskPtr> {
    self.queue.ptrs.borrow_mut(Tracked::assume_new())
  }

  /// How many others may steal.
  #[inline(always)]
  pub fn n_stealable(&self) -> usize {
    self.len() - self.queue.slot.is_full.load(Relaxed) as usize
  }

  /// A task has just joined at the back. If this thread is the worker, it goes to the slot instead. Returns how many wait there of which a sleeping worker
  /// should know: none if only the slot got a task, as in Tokio.
  #[inline(always)]
  pub(super) fn after_push(&mut self) -> usize {
    let slot = &self.queue.slot;
    if !choices().slot || slot.n_runs.load(Relaxed) >= MAX_RUNS || !self.is_worker_here() { return self.n_stealable(); }
    let was_full = slot.is_full.swap_relaxed(true);
    let ptrs = self.ptrs();
    let new = ptrs.pop_back().expect("a task has just joined");
    if was_full {
      let old = ptrs.pop_front().expect("the slot is full");
      ptrs.push_back(old);
    }
    ptrs.push_front(new);
    if was_full { self.n_stealable() } else { 0 }
  }

  /// Whether this thread is the worker of the queue, whose last task has just joined.
  fn is_worker_here(&mut self) -> bool {
    let TaskPtr { ptr } = *self.ptrs().back().expect("a task has just joined");
    // SAFETY: the live task list has a reference, and nothing leaves it while this thread has the lock.
    let table = unsafe { &(*ptr).ctx };
    tls::worker_here(table) == Some(self.queue.worker)
  }

  /// The worker is about to take the first task.
  #[inline(always)]
  pub(super) fn before_pop(&mut self) {
    let slot = &self.queue.slot;
    if slot.is_full.load(Relaxed) {
      slot.is_full.store(false, Relaxed);
      slot.n_runs.store(slot.n_runs.load(Relaxed) + 1, Relaxed);
    } else if slot.n_runs.load(Relaxed) != 0 {
      slot.n_runs.store(0, Relaxed);
    }
  }

  /// Before a theft. Give the result to `show_slot` before the lock is free.
  pub(super) fn hide_slot(&mut self) -> Option<TaskPtr> {
    if self.queue.slot.is_full.load(Relaxed) { self.ptrs().pop_front() } else { None }
  }

  pub(super) fn show_slot(&mut self, hidden: Option<TaskPtr>) {
    if let Some(ptr) = hidden { self.ptrs().push_front(ptr); }
  }
}

trait SwapRelaxed {
  fn swap_relaxed(&self, to: bool) -> bool;
}

impl SwapRelaxed for AtomicBool {
  /// Not atomic as a whole, which the lock makes good.
  #[inline(always)]
  fn swap_relaxed(&self, to: bool) -> bool {
    let was = self.load(Relaxed);
    self.store(to, Relaxed);
    was
  }
}

/// The worker on this thread that takes over what it wakes, if the task's worker, `owner`, is another one of the same runtime.
#[inline(always)]
pub(in crate::types) fn takes_over(table: &Table, owner: u16) -> Option<u16> {
  if !choices().wakers_queue { return None; }
  tls::worker_here(table).filter(|&here| here != owner)
}

/// `WokenQueue::wake` for a task of `owner` that goes to `here`, the worker on this thread. Two holds, one for each queue, as in a theft: in between the
/// task's word has the mark, so that other wakes find that it is on its way.
pub(in crate::types) fn take_over(table: &Table, owner: u16, here: u16, task: &TaskRef) -> Woken {
  let header = task.header();
  let ptr = task.raw();
  let mut from = table.worker(owner).queue().lock();
  let now = header.word.load(Tracked::assume_new());
  if !has_place(now) || (owner_in(now) == owner && is_moving(now)) {
    from.unlock();
    return Woken::Already(Tracked::assume_new());
  }
  if owner_in(now) != owner {
    from.unlock();
    return Woken::Elsewhere(now, Tracked::assume_new(), Tracked::assume_new());
  }
  match header.flags.read(Tracked::assume_new()) {
    Flags::Idle => {}
    flags => {
      if let Flags::Running = flags { header.flags.write(Tracked::assume_new(), Flags::RunningWoken); }
      from.unlock();
      return Woken::Already(Tracked::assume_new());
    }
  }
  header.flags.write(Tracked::assume_new(), Flags::Queued);
  header.word.store(Tracked::assume_new(), stolen_word(now, here).expect("moved too often"));
  // The list's reference to the task goes with it.
  let _ = from.unlist(ptr, Ghost::assume_new());
  from.unlock();

  let mut to = table.worker(here).queue().lock();
  // `shut_down` says first that no worker is here any more.
  assert!(!to.is_closed(), "a worker that is gone takes over a task");
  to.enlist(ptr, Ghost::assume_new(), Tracked::assume_new());
  let joined = to.push(TaskPtr { ptr }, Ghost::assume_new(), Tracked::assume_new());
  let n_waiting = to.after_push();
  to.unlock();
  Woken::Joined(joined, n_waiting)
}
