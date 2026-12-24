//! Each worker must have its own interrupt, which ends its sleep. No proof shows that.

use lion::runtime::MultiRuntime;
use std::sync::{mpsc, Arc, Barrier};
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
