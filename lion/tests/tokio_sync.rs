//! What `lion::sync` re-exports from Tokio works on Lion without Tokio's runtime. In each test
//! a task waits first, and another thread wakes it.

use lion::sync::{Barrier, OnceCell, RwLock, SetOnce};
use lion::time::{sleep, timeout, Duration};
use std::sync::atomic::{AtomicU32, Ordering};
use std::sync::Arc;

const SHORT: Duration = Duration::from_millis(20);
const LONG: Duration = Duration::from_secs(20);

/// Runs `f` on another thread, once the tasks of this one have gone to sleep.
fn later(f: impl FnOnce() + Send + 'static) {
  std::thread::spawn(move || {
    std::thread::sleep(SHORT);
    f();
  });
}

#[lion::test]
async fn an_rw_lock_wakes_writers_and_readers() {
  let lock = Arc::new(RwLock::new(0));
  let read = lock.clone().read_owned().await;
  assert_eq!(*lock.read().await, 0);
  let writer = lion::spawn({
    let lock = lock.clone();
    async move { *lock.write().await += 1 }
  });
  later(move || drop(read));
  timeout(LONG, writer).await.unwrap().unwrap();
  let write = lock.clone().write_owned().await;
  let readers: Vec<_> = (0..3).map(|_| lion::spawn({ let lock = lock.clone(); async move { *lock.read().await } })).collect();
  later(move || drop(write));
  for reader in readers {
    assert_eq!(timeout(LONG, reader).await.unwrap().unwrap(), 1);
  }
  // More turns than Tokio's budget allows at once.
  for _ in 0..1000 {
    *lock.write().await += 1;
  }
  assert_eq!(*lock.read().await, 1001);
}

#[lion::test]
async fn a_once_cell_is_filled_once() {
  let (cell, n_calls) = (Arc::new(OnceCell::new()), Arc::new(AtomicU32::new(0)));
  let (tx, rx) = lion::sync::oneshot::channel();
  let first = lion::spawn({
    let (cell, n_calls) = (cell.clone(), n_calls.clone());
    async move {
      *cell.get_or_init(|| async { n_calls.fetch_add(1, Ordering::Relaxed); rx.await.unwrap() }).await
    }
  });
  sleep(SHORT).await;
  let second = lion::spawn({
    let (cell, n_calls) = (cell.clone(), n_calls.clone());
    async move { *cell.get_or_init(|| async { n_calls.fetch_add(1, Ordering::Relaxed); 6 }).await }
  });
  later(move || tx.send(5).unwrap());
  assert_eq!(timeout(LONG, async { (first.await.unwrap(), second.await.unwrap()) }).await.unwrap(), (5, 5));
  assert_eq!(n_calls.load(Ordering::Relaxed), 1);
}

#[lion::test]
async fn a_set_once_wakes_all_that_wait() {
  let cell = Arc::new(SetOnce::new());
  let waits: Vec<_> = (0..3).map(|_| lion::spawn({ let cell = cell.clone(); async move { *cell.wait().await } })).collect();
  later(move || cell.set(7).unwrap());
  for task in waits {
    assert_eq!(timeout(LONG, task).await.unwrap().unwrap(), 7);
  }
}

/// The last one to come is on another thread, with a runtime of its own.
#[lion::test]
async fn a_barrier_opens_for_all() {
  let barrier = Arc::new(Barrier::new(3));
  let waits: Vec<_> = (0..2).map(|_| lion::spawn({ let barrier = barrier.clone(); async move { barrier.wait().await.is_leader() } })).collect();
  let last = std::thread::spawn(move || {
    std::thread::sleep(SHORT);
    lion::Runtime::new().unwrap().block_on(async move { barrier.wait().await.is_leader() })
  });
  let mut n_leaders = 0;
  for task in waits {
    n_leaders += timeout(LONG, task).await.unwrap().unwrap() as u32;
  }
  assert_eq!(n_leaders + last.join().unwrap() as u32, 1);
}
