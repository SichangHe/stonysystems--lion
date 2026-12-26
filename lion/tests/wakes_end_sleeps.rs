//! Each worker must have its own interrupt, which ends its sleep. No proof shows that.

use lion::runtime::MultiRuntime;
use lion::RuntimeBuilder;
use std::sync::mpsc;
use std::time::{Duration, Instant};

/// Tasks given before a worker's first sleep, and wakes of each worker while it sleeps: none waits for the 100 ms.
#[test]
fn nobody_waits_for_the_end_of_a_sleep() {
  let rounds = if cfg!(miri) { 2 } else { 20 };
  let mut worst = [Duration::ZERO; 2];
  for round in 0..rounds {
    // Else a thief may come before the 100 ms are over, and hide that a wake went to the wrong worker.
    let runtime = MultiRuntime::with_workers(4, RuntimeBuilder::new().never_steal()).unwrap();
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
