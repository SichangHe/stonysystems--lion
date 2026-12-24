//! Each worker must have its own interrupt, which ends its sleep. No proof shows that.

use lion::runtime::MultiRuntime;
use std::future::{poll_fn, Future};
use std::sync::{mpsc, Arc, Barrier, Mutex};
use std::task::{Poll, Waker};
use std::thread::{self, ThreadId};
use std::time::{Duration, Instant};

/// Tasks given before a worker's first sleep, and wakes of each worker while it sleeps: none waits for the 100 ms.
#[test]
fn nobody_waits_for_the_end_of_a_sleep() {
  let rounds = if cfg!(miri) { 2 } else { 20 };
  let mut worst = [Duration::ZERO; 2];
  for round in 0..rounds {
    let runtime = MultiRuntime::new(4).unwrap();
    let (tx, rx) = mpsc::channel();
    for late in [0, 1] {
      if late == 1 { std::thread::sleep(Duration::from_millis(if round == 0 { 5 } else { 1 })); }
      for _ in 0..4 {
        let (tx, start) = (tx.clone(), Instant::now());
        drop(runtime.handle().spawn(async move { tx.send(start.elapsed()).unwrap() }));
        worst[late] = worst[late].max(rx.recv().unwrap());
      }
    }
  }
  println!("worst: before the first sleep {:?}, asleep {:?}", worst[0], worst[1]);
  if !cfg!(miri) { assert!(worst.iter().all(|&worst| worst < Duration::from_millis(60)), "{worst:?}"); }
}

/// Tasks that come to a busy worker wake others, one after the other, until each task has a worker of its own.
#[test]
fn sleepers_come_for_the_tasks_of_a_busy_worker() {
  const N: usize = 4;
  let rounds = if cfg!(miri) { 2 } else { 30 };
  let runtime = MultiRuntime::new(N).unwrap();
  let mut worst = Duration::ZERO;
  for _ in 0..rounds {
    // Let all fall asleep.
    std::thread::sleep(Duration::from_millis(3));
    let start = Instant::now();
    runtime.block_on(runtime.handle().spawn(async {
      let all = Arc::new(Barrier::new(N));
      for _ in 1..N {
        let all = all.clone();
        drop(lion::spawn(async move { all.wait(); }));
      }
      // This worker stands still until all others have a task.
      all.wait();
    })).unwrap();
    worst = worst.max(start.elapsed());
  }
  println!("worst: {worst:?}");
  if !cfg!(miri) { assert!(worst < Duration::from_millis(60), "{worst:?}"); }
}

/// A task waits here until it is open.
#[derive(Default)]
struct Gate(Mutex<(bool, Option<(ThreadId, Waker)>)>);

impl Gate {
  fn wait(self: Arc<Self>) -> impl Future<Output = ()> + Send + 'static {
    poll_fn(move |cx| {
      let mut gate = self.0.lock().unwrap();
      if gate.0 { return Poll::Ready(()); }
      gate.1 = Some((thread::current().id(), cx.waker().clone()));
      Poll::Pending
    })
  }

  /// At which worker the task waits.
  fn place(&self) -> ThreadId {
    loop {
      if let Some((place, _)) = &self.0.lock().unwrap().1 { return *place; }
      thread::yield_now();
    }
  }

  fn open(&self) {
    let waiting = {
      let mut gate = self.0.lock().unwrap();
      gate.0 = true;
      gate.1.take()
    };
    if let Some((_, waker)) = waiting { waker.wake(); }
  }
}

fn check(times: &[Duration]) {
  let worst = times.iter().max().unwrap();
  let n_late = times.iter().filter(|time| **time >= Duration::from_millis(60)).count();
  println!("{n_late} of {} rounds late, worst: {worst:?}", times.len());
  if !cfg!(miri) { assert_eq!(n_late, 0, "worst: {worst:?}"); }
}

/// Two tasks of one worker are woken while all sleep. The worker takes one, and another worker must come for the second.
#[test]
fn two_wakes_of_one_sleeper_wake_two() {
  const N: usize = 3;
  let runtime = MultiRuntime::new(N).unwrap();
  let times: Vec<_> = (0..if cfg!(miri) { 2 } else { 50 }).map(|_| {
    let gates: Vec<_> = (0..=N).map(|_| Arc::new(Gate::default())).collect();
    let both = Arc::new(Barrier::new(3));
    let pair = Arc::new(Mutex::new([usize::MAX; 2]));
    let tasks: Vec<_> = gates.iter().cloned().enumerate().map(|(i, gate)| {
      let (both, pair) = (both.clone(), pair.clone());
      runtime.handle().spawn(async move {
        gate.wait().await;
        let is_one = pair.lock().unwrap().contains(&i);
        if is_one { both.wait(); }
      })
    }).collect();
    let places: Vec<_> = gates.iter().map(|gate| gate.place()).collect();
    // One task more than workers.
    let (a, b) = (0..=N).flat_map(|b| (0..b).map(move |a| (a, b))).find(|&(a, b)| places[a] == places[b]).unwrap();
    *pair.lock().unwrap() = [a, b];
    // Let all fall asleep.
    thread::sleep(Duration::from_millis(3));
    let start = Instant::now();
    gates[a].open();
    gates[b].open();
    both.wait();
    let time = start.elapsed();
    for gate in &gates { gate.open(); }
    runtime.block_on(async { for task in tasks { task.await.unwrap(); } });
    time
  }).collect();
  check(&times);
}

/// A task wakes one of a sleeping worker, spawns another, and keeps its own worker busy until both run.
#[test]
fn a_wake_and_a_spawn_by_a_busy_worker_wake_two() {
  let runtime = MultiRuntime::new(3).unwrap();
  let times: Vec<_> = (0..if cfg!(miri) { 2 } else { 50 }).map(|_| {
    let (gate, all) = (Arc::new(Gate::default()), Arc::new(Barrier::new(3)));
    let (g, a) = (gate.clone(), all.clone());
    let other = runtime.handle().spawn(async move { g.wait().await; a.wait(); });
    gate.place();
    // Let all fall asleep.
    thread::sleep(Duration::from_millis(3));
    let time = runtime.block_on(runtime.handle().spawn(async move {
      let start = Instant::now();
      gate.open();
      let a = all.clone();
      drop(lion::spawn(async move { a.wait(); }));
      all.wait();
      start.elapsed()
    })).unwrap();
    runtime.block_on(other).unwrap();
    time
  }).collect();
  check(&times);
}
