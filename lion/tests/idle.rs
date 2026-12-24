//! Alone in its process, as it measures the processor time of all threads.
#![cfg(all(target_os = "linux", not(miri)))]

use lion::runtime::MultiRuntime;
use std::sync::{Arc, Barrier};
use std::time::Duration;

/// Of the whole process, in ticks of 10 ms.
fn cpu_time() -> u64 {
  let stat = std::fs::read_to_string("/proc/self/stat").unwrap();
  let fields: Vec<&str> = stat.rsplit(')').next().unwrap().split_whitespace().collect();
  fields[11].parse::<u64>().unwrap() + fields[12].parse::<u64>().unwrap()
}

/// Workers without tasks sleep, also after a burst for which they woke each other.
#[test]
fn workers_without_tasks_sleep() {
  let mut worst = 0;
  for n_workers in [2, 4, 16] {
    let runtime = MultiRuntime::new(n_workers).unwrap();
    // So many tasks run at once.
    for n in [2, 3, 4, 15, 16].into_iter().filter(|&n| n <= n_workers) {
      runtime.block_on(runtime.handle().spawn(async move {
        let all = Arc::new(Barrier::new(n));
        for _ in 1..n {
          let all = all.clone();
          drop(lion::spawn(async move { all.wait(); }));
        }
        all.wait();
      })).unwrap();
      std::thread::sleep(Duration::from_millis(5));
      let before = cpu_time();
      std::thread::sleep(Duration::from_millis(300));
      let used = cpu_time() - before;
      println!("{n_workers} workers, after {n} at once: {used} of 30 ticks");
      worst = worst.max(used);
    }
  }
  assert!(worst < 8, "{worst} ticks of 10 ms in 300 ms without a task");
}
