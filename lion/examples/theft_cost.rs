//! Only for measurements. One worker is busy in a long poll that has spawned many empty tasks; all others steal them. With `LION_STEAL_LIMIT=1`, each task is one
//! theft: `LION_STEAL_LIMIT=1 cargo run --release --example theft_cost WORKERS`. The time is per task, for all thieves together.

use lion::runtime::MultiRuntime;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;
use std::time::Instant;

fn main() {
  let n_workers = std::env::args().nth(1).map_or(2, |n| n.parse().unwrap());
  let rt = MultiRuntime::new(n_workers).unwrap();
  const N: usize = 100_000;
  let mut all: Vec<u64> = (0..11).map(|_| rt.block_on(rt.handle().spawn(async {
    let done = Arc::new(AtomicUsize::new(0));
    let start = Instant::now();
    for _ in 0..N {
      let done = done.clone();
      lion::spawn(async move { done.fetch_add(1, Ordering::Relaxed); });
    }
    let spawned = start.elapsed();
    let left = N - done.load(Ordering::Relaxed);
    let start = Instant::now();
    while done.load(Ordering::Relaxed) < N { std::hint::spin_loop(); }
    let _ = spawned;
    start.elapsed().as_nanos() as u64 / left.max(1) as u64
  })).unwrap()).collect();
  all.sort();
  println!("{n_workers} workers: {} ns per task, middle of 11 (from {} to {})", all[5], all[0], all[10]);
}
