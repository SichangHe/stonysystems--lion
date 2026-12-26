#![cfg_attr(verus_keep_ghost, verus::trusted)]
//! Which workers of a runtime sleep, so that a task at a busy worker gets another one woken, which steals it.
//!
//! This remembers only who sleeps, and nothing about tasks: for those, workers look into the queues, which are always right. The rules:
//!
//! 1. **A task comes** (`has_task`) to a worker in the list of sleepers: whoever sent it takes that worker out, *then* ends its sleep. Is the worker not
//!    in the list, then any other one from the list, but only if more than `limit` tasks wait there now, the new one included. Always in this order, also if the sleep was ended before: a sender may be slow, and the worker sleep again.
//! 2. **A worker that somebody took out of the list, or that is about to steal**, looks into all queues, its own too, right before its next poll
//!    (`before_poll`). If a task waits, it takes the next one out of the list and wakes it. What it stole is in its own queue by then.
//! 3. **Before a sleep** a worker enters the list, and then looks into the queues of all others (`Executor::park`). If it sees a task, it does not sleep.
//! 4. **A worker steals** only as its first turn after such a look that saw a task, and once (`Executor::may_steal`). So rule 2 holds for each thief. Else nobody
//!    would hear of the tasks that it had in its hands, between two locks, while another one looked.
//!
//! **The limit** keeps tasks that wake each other in turn on one worker. It counts all tasks that wait at the busy worker, wherever they came from. Up to `limit` of
//! them may wait there, while others sleep, until the poll ends or a sleeper looks by itself, up to 100 ms. Rules 2 and 3 have no limit: once a worker is awake, it
//! may steal a single task. So a task that came to a sleeper always ends that one's sleep.
//!
//! **Why no task is overlooked** (limit 0)**.** Whoever sends a task takes a worker out of the list, unless the list is empty. Who enters later looks after that, and sees the
//! task. Who was taken out either takes the task, or sees it in the look of rule 2, or somebody has taken it. All orders of these
//! steps were tried with a program, for 2 and 3 workers. Each rule is needed, as is each half of rule 1.
//!
//! **Why nobody wakes others for ever.** Rule 2 wakes only for a task that it saw.
//!
//! **Memory order.** A worker enters the list before it looks at a queue under its lock. A task joins under the same lock before its sender reads
//! `n_sleepers`. So if the worker looked too early for the task, the sender sees it in the list. That is why `Relaxed` is enough.
//!
//! Nothing here is proven. A mistake loses no task: each worker looks at all queues every 100 ms, and the wake of a task's own worker
//! does not depend on this. But a task can wait that long, or workers could use a CPU for nothing. It runs no code of the user. Nobody may call it with the
//! lock of a queue.

use std::cell::{Cell, OnceCell};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use lion_reactor::InterruptHandle;

pub(crate) struct Crew {
  /// Of all workers, by their number.
  interrupts: Vec<InterruptHandle>,
  /// The last to fall asleep is woken first: most of what it needs is still in the caches.
  sleepers: Mutex<Vec<u16>>,
  /// The length of `sleepers`, to read without the lock.
  n_sleepers: AtomicUsize,
  /// See rule 1. 0: none.
  limit: usize,
}

/// One worker, as its `WakeCtx` knows it.
pub(crate) struct Member {
  crew: Arc<Crew>,
  me: u16,
}

thread_local! {
  /// This worker entered the list, and has not left it itself. Others may have taken it out since.
  static LISTED: Cell<bool> = const { Cell::new(false) };
  /// Rule 2.
  static MUST_LOOK: Cell<bool> = const { Cell::new(false) };
  /// Set while this thread is a worker.
  static LEAVES: OnceCell<Leaves> = const { OnceCell::new() };
}

/// A worker's thread ends, also by a panic. Then nobody may wake it in vain.
struct Leaves(Member);

impl Drop for Leaves {
  fn drop(&mut self) {
    self.0.leave_list(false);
    // Somebody chose it for a task, which it will not take. The next one looks for it.
    if MUST_LOOK.get() { self.0.crew.wake_any(); }
  }
}

impl Crew {
  pub(crate) fn new(interrupts: Vec<InterruptHandle>, limit: usize) -> Arc<Self> {
    let sleepers = Mutex::new(Vec::with_capacity(interrupts.len()));
    Arc::new(Crew { interrupts, sleepers, n_sleepers: AtomicUsize::new(0), limit })
  }

  fn change<R>(&self, f: impl FnOnce(&mut Vec<u16>) -> R) -> R {
    // Nothing in here panics.
    let mut sleepers = self.sleepers.lock().unwrap_or_else(|e| e.into_inner());
    let r = f(&mut sleepers);
    self.n_sleepers.store(sleepers.len(), Ordering::Relaxed);
    r
  }

  fn nobody_sleeps(&self) -> bool {
    self.n_sleepers.load(Ordering::Relaxed) == 0
  }

  /// Whoever is taken out will look into all queues.
  fn wake_any(&self) {
    if self.nobody_sleeps() { return; }
    if let Some(one) = self.change(|sleepers| sleepers.pop()) { self.interrupts[one as usize].wake(); }
  }
}

impl Member {
  pub(crate) fn new(crew: Arc<Crew>, me: u16) -> Self {
    Member { crew, me }
  }

  /// The worker found nothing to do for itself and will sleep, unless it now finds a task at another worker.
  pub(crate) fn enter_list(&self) {
    let Ok(()) = LEAVES.try_with(|leaves| { leaves.get_or_init(|| Leaves(Member { crew: self.crew.clone(), me: self.me })); }) else { return };
    LISTED.set(true);
    // It will look now.
    MUST_LOOK.set(false);
    self.crew.change(|sleepers| sleepers.push(self.me));
  }

  /// The worker is awake. `saw_task`: it saw one at another worker, and may steal it.
  pub(crate) fn leave_list(&self, saw_task: bool) {
    if !LISTED.replace(false) { return; }
    let was_in = self.crew.change(|sleepers| {
      let at = sleepers.iter().position(|&one| one == self.me);
      if let Some(i) = at { sleepers.remove(i); }
      at.is_some()
    });
    MUST_LOOK.set(saw_task || !was_in);
  }

  /// Rule 1: a task joined the queue of this worker, whose sleep the caller has ended. `n_waiting`: how many wait there now.
  pub(crate) fn has_task(&self, on_own_thread: bool, n_waiting: usize) {
    if self.crew.nobody_sleeps() { return; }
    let may_wake_any = n_waiting > self.crew.limit;
    // It is awake and in no list, so there is nobody to wake.
    if !may_wake_any && on_own_thread && !LISTED.get() { return; }
    let one = self.crew.change(|sleepers| match sleepers.iter().position(|&one| one == self.me) {
      Some(i) => Some(sleepers.remove(i)),
      None if may_wake_any => sleepers.pop(),
      None => None,
    });
    let Some(one) = one else { return };
    // Its reactor has called the waker, so it is awake, and has left the list by this.
    if on_own_thread && one == self.me { return LISTED.set(false); }
    self.crew.interrupts[one as usize].wake();
  }
}

/// Rule 2. This thread is about to poll a task. `task_waits`: whether one waits in any queue of this runtime. That is asked only of a worker that must look.
#[inline(always)]
pub(crate) fn before_poll(task_waits: impl FnOnce() -> bool) {
  if MUST_LOOK.get() { look(task_waits); }
}

#[cold]
fn look(task_waits: impl FnOnce() -> bool) {
  MUST_LOOK.set(false);
  // Not while the thread ends: then `Leaves` does it.
  let _ = LEAVES.try_with(|leaves| {
    let Some(Leaves(Member { crew, .. })) = leaves.get() else { return };
    // Who enters the list from now on sees all that waits.
    if !crew.nobody_sleeps() && task_waits() { crew.wake_any(); }
  });
}

#[cfg(test)]
impl Crew {
  /// As if that worker had a thread of its own, and slept.
  pub(crate) fn sleeps_elsewhere(&self, worker: u16) {
    self.change(|sleepers| sleepers.push(worker));
  }

  pub(crate) fn sleepers(&self) -> Vec<u16> {
    self.sleepers.lock().unwrap().clone()
  }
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
    let interrupt = me.crew.interrupts[me.me as usize].clone();
    loop {
      let task = queue.lock().unwrap().pop();
      if let Some(task) = task {
        before_poll(|| !queue.lock().unwrap().is_empty());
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
    let crew = Crew::new(interrupts, 0);
    let queue = Mutex::new(Vec::new());
    let busy = Member::new(crew.clone(), 0);
    let push = |task| {
      queue.lock().unwrap().push(task);
      busy.has_task(false, 1);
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
    assert!(crew.sleepers().is_empty());
  }

  /// Two workers sleep, and two tasks come: then none may sleep on. The one that would be woken first may get a task of its own,
  /// or end.
  #[test]
  fn a_task_does_not_wait_for_one_that_has_its_own() {
    type Case = (&'static str, fn(&Member, &Member));
    let cases: [Case; 5] = [
      ("its own first", |last, busy| { last.has_task(false, 1); busy.has_task(false, 1); }),
      ("its own second", |last, busy| { busy.has_task(false, 1); last.has_task(false, 1); }),
      ("its own second, from its reactor", |last, busy| { busy.has_task(false, 1); last.has_task(true, 1); }),
      ("both its own", |last, _| { last.has_task(false, 1); last.has_task(false, 1); }),
      ("it ends", |_, busy| busy.has_task(false, 1)),
    ];
    for (name, tasks_come) in cases {
      let (_reactors, interrupts): (Vec<_>, Vec<_>) = (0..3).map(|_| new_reactor().unwrap()).unzip();
      let crew = Crew::new(interrupts, 0);
      let (busy, last) = (Member::new(crew.clone(), 0), Member::new(crew.clone(), 2));
      crew.sleeps_elsewhere(1);
      std::thread::scope(|scope| {
        scope.spawn(|| {
          last.enter_list();
          tasks_come(&last, &busy);
          if name != "it ends" {
            last.leave_list(false);
            // It takes one, and the other waits.
            before_poll(|| true);
            // Before the thread ends, as that wakes one, too.
            assert!(crew.sleepers().is_empty(), "{name}: nobody comes for the other task");
          }
        }).join().unwrap();
      });
      assert!(crew.sleepers().is_empty(), "{name}: nobody comes for the other task");
    }
  }

  /// A worker that was woken and sees no task wakes nobody.
  #[test]
  fn no_task_no_wake() {
    let (_reactors, interrupts): (Vec<_>, Vec<_>) = (0..3).map(|_| new_reactor().unwrap()).unzip();
    let crew = Crew::new(interrupts, 0);
    let (busy, last) = (Member::new(crew.clone(), 0), Member::new(crew.clone(), 2));
    crew.sleeps_elsewhere(1);
    std::thread::scope(|scope| {
      scope.spawn(|| {
        last.enter_list();
        busy.has_task(false, 1);
        last.leave_list(false);
        before_poll(|| false);
        assert_eq!(crew.sleepers(), [1]);
        // It looks once.
        before_poll(|| panic!("looks again"));
        last.enter_list();
        last.leave_list(false);
        before_poll(|| panic!("looks, though nobody took it out"));
      }).join().unwrap();
    });
  }

  /// A sender is slow: when it says that it gave a task, the worker has done it and sleeps again. It is taken out of the list, so it must wake. Else it would
  /// sleep on, and nobody would find it. No sleep has a limit here.
  #[test]
  fn a_late_word_of_a_task_ends_the_next_sleep() {
    let (mut reactors, interrupts): (Vec<_>, Vec<_>) = (0..2).map(|_| new_reactor().unwrap()).unzip();
    let (interrupt, crew) = (interrupts[1].clone(), Crew::new(interrupts, 0));
    let sleeper = Member::new(crew.clone(), 1);
    let reactor = Moves(reactors.pop().unwrap());
    std::thread::scope(|scope| {
      let late = Member::new(crew.clone(), 1);
      scope.spawn(move || {
        let mut reactor = reactor;
        interrupt.will_sleep();
        sleeper.enter_list();
        reactor.0.park(None);
        interrupt.awake();
        sleeper.leave_list(false);
      });
      while crew.sleepers().is_empty() { std::thread::yield_now(); }
      late.has_task(false, 1);
    });
    assert!(crew.sleepers().is_empty());
  }

  /// Up to the limit, a task wakes only its own worker.
  #[test]
  fn a_limit_lets_sleepers_sleep() {
    for limit in [0, 1, 8] {
      let (_reactors, interrupts): (Vec<_>, Vec<_>) = (0..4).map(|_| new_reactor().unwrap()).unzip();
      let crew = Crew::new(interrupts, limit);
      let (busy, sleeper) = (Member::new(crew.clone(), 0), Member::new(crew.clone(), 1));
      for one in 1..4 { crew.sleeps_elsewhere(one); }
      for on_own_thread in [true, false] { for n in 1..=limit { busy.has_task(on_own_thread, n); } }
      assert_eq!(crew.sleepers(), [1, 2, 3]);
      busy.has_task(true, limit + 1);
      busy.has_task(false, limit + 1);
      assert_eq!(crew.sleepers(), [1]);
      sleeper.has_task(false, 1);
      assert!(crew.sleepers().is_empty(), "its own task must end its sleep");
    }
  }

  struct Moves(Reactor);
  // SAFETY: only its thread uses it.
  unsafe impl Send for Moves {}
}
