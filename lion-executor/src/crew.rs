#![cfg_attr(verus_keep_ghost, verus::trusted)]
//! Which workers of a runtime sleep, so that a task at a busy worker gets another one woken, which steals it.
//!
//! A worker that sleeps is in the list. Who gives a task to a worker that does not sleep wakes one from the list, unless a woken one still
//! searches. Then it only leaves a mark (`LEFT`). The woken one finds the task, or finds another one. In the second case, if it is the last that searches and the
//! mark is there, it wakes the next. So tasks that come in a burst wake one worker after the other, until one finds nothing.
//!
//! The woken one may take a task of its own first. Then the mark must be there, so that it wakes the next. If its own task came before it was chosen, whoever
//! chose it leaves the mark. If it came after that, its sender does, as the chosen one counts as busy.
//! Not right would be to choose another one instead: a sender may be slow to say so, and then a worker counts as busy that has done its task and sleeps again.
//!
//! Without the mark, workers would chase a single task that yields for ever: each that steals it would wake the next.
//!
//! **Why no task is overlooked.** A worker enters the list, and leaves the count of those that search, before it looks at each queue under
//! its lock. The task joins under the same lock before whoever sent it reads the counts here. So if the worker looked too early for the task, the sender
//! sees it in the list, or somebody who searches, for whom the same holds. That is why `Relaxed` is enough for that read.
//!
//! Nothing here is proven. A mistake loses no task: each worker looks at all queues every 100 ms, and the wake of a task's own worker
//! does not depend on this. But it can also cost a CPU: workers without tasks could wake each other in a ring. The crew has only numbers of workers, counts and interrupts. It runs no code of the user. Nobody may call it
//! with the lock of a queue.
//!
//! Why no verified atomics with two counts: the list and its lock are needed to choose who is woken, and verified code cannot call an interrupt without a new
//! trusted function.

use std::cell::{Cell, OnceCell};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex, MutexGuard};
use lion_reactor::InterruptHandle;

pub(crate) struct Crew {
  /// All workers, by their number.
  workers: Vec<OneOfAll>,
  idle: Mutex<Idle>,
  /// What `idle` says, to read without the lock: how many sleep, times 2^32, and how many search, times 2. And `LEFT`.
  counts: AtomicU64,
}

/// Somebody has left a task to those who search. Goes only when the last of them has nothing, before its last look.
const LEFT: u64 = 1;

fn n_searching(counts: u64) -> u32 {
  counts as u32 >> 1
}

struct OneOfAll {
  interrupt: InterruptHandle,
  /// It is awake, or since it entered the list somebody has sent it a task, or has chosen it to steal one. So it has something to do, and further tasks are for others.
  is_busy: AtomicBool,
}

struct Idle {
  /// The last to fall asleep is woken first: most of what it needs is still in the caches.
  sleepers: Vec<u16>,
  n_searching: u32,
}

/// One worker, as its `WakeCtx` knows it.
pub(crate) struct Member {
  crew: Arc<Crew>,
  me: u16,
}

thread_local! {
  /// This worker entered the list, and has not left it itself. Others may have taken it out since.
  static LISTED: Cell<bool> = const { Cell::new(false) };
  static SEARCHES: Cell<bool> = const { Cell::new(false) };
  /// This worker took `LEFT` away as it entered the list.
  static TOOK_LEFT: Cell<bool> = const { Cell::new(false) };
  /// Set while this thread is a worker.
  static LEAVES: OnceCell<Leaves> = const { OnceCell::new() };
}

/// A worker's thread ends, also by a panic. Else others could wait for it to search.
struct Leaves(Member);

impl Drop for Leaves {
  fn drop(&mut self) {
    self.0.leave_list(false);
    if SEARCHES.get() {
      self.0.end_search();
      // Somebody chose it for a task, which it will not take.
      self.0.crew.wake_one();
    }
  }
}

impl Crew {
  pub(crate) fn new(interrupts: Vec<InterruptHandle>) -> Arc<Self> {
    let idle = Mutex::new(Idle { sleepers: Vec::with_capacity(interrupts.len()), n_searching: 0 });
    let workers = interrupts.into_iter().map(|interrupt| OneOfAll { interrupt, is_busy: AtomicBool::new(true) }).collect();
    Arc::new(Crew { workers, idle, counts: AtomicU64::new(0) })
  }

  /// Then `LEFT` is as `left` makes it from what it was. Gives that, too.
  fn change<R>(&self, f: impl FnOnce(&mut Idle) -> R, left: impl Fn(&Idle, bool) -> bool) -> (R, bool) {
    // Nothing in here panics.
    let mut idle: MutexGuard<'_, Idle> = self.idle.lock().unwrap_or_else(|e| e.into_inner());
    let r = f(&mut idle);
    let new = (idle.sleepers.len() as u64) << 32 | u64::from(idle.n_searching) << 1;
    let mut old = self.counts.load(Ordering::Relaxed);
    // Others may set `LEFT` meanwhile.
    while let Err(now) = self.counts.compare_exchange_weak(old, new | u64::from(left(&idle, old & LEFT != 0)), Ordering::Relaxed, Ordering::Relaxed) {
      old = now;
    }
    (r, old & LEFT != 0)
  }

  /// A task waits at a worker that is busy. The caller has let go of the lock of that queue.
  fn wake_one(&self) {
    loop {
      let counts = self.counts.load(Ordering::Relaxed);
      if counts >> 32 == 0 { return; }
      if n_searching(counts) > 0 {
        if counts & LEFT != 0 || self.counts.compare_exchange(counts, counts | LEFT, Ordering::Relaxed, Ordering::Relaxed).is_ok() { return; }
        // One of them may have been the last, and be done. So again.
        continue;
      }
      let has_own = Cell::new(false);
      let (one, _) = self.change(|idle| {
        let one = if idle.n_searching == 0 { idle.sleepers.pop() } else { None };
        idle.n_searching += u32::from(one.is_some());
        has_own.set(one.is_some_and(|one| self.workers[one as usize].is_busy.swap(true, Ordering::Relaxed)));
        one
      }, |_, left| left || has_own.get());
      // Else somebody was faster.
      if let Some(one) = one {
        #[cfg(feature = "steal-stats")]
        crate::steal_stats::woke_a_sleeper();
        return self.workers[one as usize].interrupt.wake();
      }
    }
  }
}

impl Member {
  pub(crate) fn new(crew: Arc<Crew>, me: u16) -> Self {
    Member { crew, me }
  }

  fn is_busy(&self) -> &AtomicBool {
    &self.crew.workers[self.me as usize].is_busy
  }

  /// The worker found nothing to do for itself and will sleep, unless it now finds a task at another worker.
  pub(crate) fn enter_list(&self) {
    let Ok(()) = LEAVES.try_with(|leaves| { leaves.get_or_init(|| Leaves(Member { crew: self.crew.clone(), me: self.me })); }) else { return };
    self.is_busy().store(false, Ordering::Relaxed);
    LISTED.set(true);
    let searched = SEARCHES.replace(false);
    let (_, left) = self.crew.change(|idle| {
      idle.n_searching -= u32::from(searched);
      idle.sleepers.push(self.me);
    }, |idle, left| left && idle.n_searching > 0);
    TOOK_LEFT.set(left);
  }

  /// The worker is awake. `saw_task`: it saw one at another worker, and will search for it.
  pub(crate) fn leave_list(&self, saw_task: bool) {
    if !LISTED.replace(false) { return; }
    self.is_busy().store(true, Ordering::Relaxed);
    let took_left = TOOK_LEFT.replace(false);
    let (searches, _) = self.crew.change(|idle| {
      match idle.sleepers.iter().position(|&one| one == self.me) {
        Some(i) => {
          idle.sleepers.remove(i);
          idle.n_searching += u32::from(saw_task);
          saw_task
        },
        // `wake_one` has counted it already.
        None => true,
      }
    // It saw one of the tasks, and there may be more.
    }, |_, left| left || took_left && saw_task);
    SEARCHES.set(searches);
  }

  /// It has a task, or ends. If nobody else searches, somebody must look for the rest.
  fn end_search(&self) {
    if SEARCHES.replace(false) {
      let (is_last, left) = self.crew.change(|idle| { idle.n_searching -= 1; idle.n_searching == 0 }, |_, left| left);
      if is_last && left { self.crew.wake_one(); }
    }
  }

  /// A task joined the queue of this worker, whose sleep the caller has ended. The first task after a sleep is for the worker itself.
  pub(crate) fn has_task(&self, on_own_thread: bool) {
    let was_busy = self.is_busy().load(Ordering::Relaxed) || self.is_busy().swap(true, Ordering::Relaxed);
    // Its reactor has called the waker, so it is awake.
    if on_own_thread { self.leave_list(false); }
    if was_busy { self.crew.wake_one(); }
  }
}

/// This thread is about to poll a task. If it is a worker that searched, it has found something. Not to be called without a task: then workers that find
/// nothing would wake each other for ever.
#[inline(always)]
pub(crate) fn before_poll() {
  if SEARCHES.get() { found_task(); }
}

#[cold]
fn found_task() {
  // Not while the thread ends: then `Leaves` does it.
  let _ = LEAVES.try_with(|leaves| leaves.get().map(|leaves| leaves.0.end_search()));
}

#[cfg(test)]
mod tests {
  use super::*;
  use crate::new_reactor;
  use lion_reactor::Reactor;
  use std::sync::Barrier;

  /// A worker without the executor: takes one task at a time from a queue that is not its own, and polls it. No sleep has a limit, so a wake
  /// that is missing hangs the test, and under Miri is reported as a deadlock.
  fn work(me: &Member, mut reactor: Reactor, queue: &Mutex<Vec<Task>>) {
    let interrupt = me.crew.workers[me.me as usize].interrupt.clone();
    loop {
      let task = queue.lock().unwrap().pop();
      if let Some(task) = task {
        before_poll();
        match task {
          Task::WaitsForAll(all) => { all.wait(); },
          Task::Ends => return,
        }
        continue;
      }
      interrupt.will_sleep();
      me.enter_list();
      let sees_task = !queue.lock().unwrap().is_empty();
      if !sees_task { reactor.park(None); }
      interrupt.awake();
      me.leave_list(sees_task);
    }
  }

  enum Task {
    /// Until as many run at once.
    WaitsForAll(Arc<Barrier>),
    Ends,
  }

  /// All tasks come to worker 0, which never takes one. Each needs a worker of its own.
  #[test]
  fn each_task_of_a_burst_gets_a_sleeper() {
    let (n_thieves, n_rounds) = if cfg!(miri) { (2, 3) } else { (4, 20_000) };
    let (mut reactors, interrupts): (Vec<_>, Vec<_>) = (0..=n_thieves).map(|_| new_reactor().unwrap()).unzip();
    let crew = Crew::new(interrupts);
    let queue = Mutex::new(Vec::new());
    let busy = Member::new(crew.clone(), 0);
    let push = |task| {
      queue.lock().unwrap().push(task);
      busy.has_task(false);
    };
    std::thread::scope(|scope| {
      for (i, reactor) in reactors.drain(1..).enumerate() {
        let (me, queue) = (Member::new(crew.clone(), i as u16 + 1), &queue);
        let reactor = Moves(reactor);
        scope.spawn(move || {
          let reactor = reactor;
          work(&me, reactor.0, queue)
        });
      }
      for i in 0..n_rounds {
        let all = Arc::new(Barrier::new(n_thieves + 1));
        for _ in 0..n_thieves {
          for _ in 0..i % 50 { std::hint::spin_loop(); }
          push(Task::WaitsForAll(all.clone()));
        }
        all.wait();
      }
      for _ in 0..n_thieves { push(Task::Ends); }
    });
    // They left when their threads ended.
    let idle = crew.idle.lock().unwrap();
    assert!(idle.sleepers.is_empty() && idle.n_searching == 0);
  }

  /// Two workers sleep, and two tasks come: then none may sleep on. The one that would be woken first may get a task of its own,
  /// or end.
  #[test]
  fn a_task_does_not_wait_for_one_that_has_its_own() {
    type Case = (&'static str, fn(&Member, &Member));
    let cases: [Case; 5] = [
      ("its own first", |last, busy| { last.has_task(false); busy.has_task(false); }),
      ("its own second", |last, busy| { busy.has_task(false); last.has_task(false); }),
      ("its own second, from its reactor", |last, busy| { busy.has_task(false); last.has_task(true); }),
      ("both its own", |last, _| { last.has_task(false); last.has_task(false); }),
      ("it ends", |_, busy| busy.has_task(false)),
    ];
    for (name, tasks_come) in cases {
      let (_reactors, interrupts): (Vec<_>, Vec<_>) = (0..3).map(|_| new_reactor().unwrap()).unzip();
      let crew = Crew::new(interrupts);
      let (busy, last) = (Member::new(crew.clone(), 0), Member::new(crew.clone(), 2));
      // Worker 1 has no thread here, so it sleeps until somebody takes it out.
      crew.workers[1].is_busy.store(false, Ordering::Relaxed);
      crew.change(|idle| idle.sleepers.push(1), |_, left| left);
      std::thread::scope(|scope| {
        scope.spawn(|| {
          last.enter_list();
          tasks_come(&last, &busy);
          if name != "it ends" {
            last.leave_list(false);
            // It takes its own task.
            before_poll();
          }
        }).join().unwrap();
      });
      assert!(crew.idle.lock().unwrap().sleepers.is_empty(), "{name}: nobody comes for the other task");
    }
  }

  /// A sender was slow: when it says that it gave a task, the worker has done it and sleeps again. It is still good for other tasks.
  #[test]
  fn a_late_word_of_a_task_does_not_hide_a_sleeper() {
    let (_reactors, interrupts): (Vec<_>, Vec<_>) = (0..2).map(|_| new_reactor().unwrap()).unzip();
    let crew = Crew::new(interrupts);
    let (busy, sleeper) = (Member::new(crew.clone(), 0), Member::new(crew.clone(), 1));
    std::thread::scope(|scope| {
      scope.spawn(|| {
        sleeper.enter_list();
        sleeper.has_task(false);
        busy.has_task(false);
        assert!(crew.idle.lock().unwrap().sleepers.is_empty(), "nobody comes");
      }).join().unwrap();
    });
  }

  struct Moves(Reactor);
  // SAFETY: only its thread uses it.
  unsafe impl Send for Moves {}
}
