//! What `lion` re-exports from Tokio works without Tokio's runtime, also with wakes from
//! another thread.

use lion::sync::{mpsc, oneshot};
use lion::time::{sleep, Duration};
use std::cell::Cell;

const SHORT: Duration = Duration::from_millis(5);

/// Sends from another thread, after the receiver has gone to sleep.
fn from_a_thread<T: Send + 'static>(value: T) -> oneshot::Receiver<T> {
  let (tx, rx) = oneshot::channel();
  std::thread::spawn(move || {
    std::thread::sleep(SHORT);
    let _ = tx.send(value);
  });
  rx
}

#[lion::test]
async fn select_takes_the_first() {
  let got = lion::select! {
    value = from_a_thread(3) => value.unwrap(),
    _ = sleep(1000 * SHORT) => 0,
  };
  assert_eq!(got, 3);
  let got = lion::select! {
    biased;
    _ = std::future::pending::<()>() => 1,
    _ = sleep(SHORT) => 2,
  };
  assert_eq!(got, 2);
}

/// More turns than Tokio's budget allows without a runtime of its own to refill it.
#[lion::test]
async fn select_goes_on_in_a_long_loop() {
  let (tx, mut rx) = mpsc::channel(1);
  let sender = std::thread::spawn(move || (0..2000).for_each(|i| while tx.try_send(i).is_err() { std::thread::yield_now() }));
  let mut n = 0;
  loop {
    lion::select! {
      Some(i) = rx.recv() => { assert_eq!(i, n); n += 1; }
      else => break,
    }
  }
  assert_eq!(n, 2000);
  sender.join().unwrap();
}

#[lion::test]
async fn join_and_try_join_wait_for_all() {
  assert!(matches!(lion::join!(from_a_thread(1), from_a_thread(2), sleep(SHORT)), (Ok(1), Ok(2), ())));
  let failed: Result<(i32, ()), &str> = lion::try_join!(async { Ok(from_a_thread(1).await.unwrap()) }, async { Err("no") });
  assert_eq!(failed, Err("no"));
}

lion::task_local! {
  static NUMBER: Cell<u32>;
}

#[lion::test]
async fn task_locals_follow_their_task() {
  let task = |n| {
    lion::spawn(NUMBER.scope(Cell::new(n), async move {
      from_a_thread(()).await.unwrap();
      NUMBER.with(|c| c.set(c.get() + 1));
      sleep(SHORT).await;
      NUMBER.with(Cell::get)
    }))
  };
  let (a, b) = (task(1), task(10));
  lion::pin!(a);
  assert_eq!((a.await.unwrap(), b.await.unwrap()), (2, 11));
  assert!(NUMBER.try_with(|_| ()).is_err());
}

#[test]
fn a_local_set_blocks_on_a_built_runtime() {
  let set = lion::task::LocalSet::new();
  let rt = lion::runtime::Builder::new_current_thread().enable_all().build().unwrap();
  let shared = std::rc::Rc::new(5);
  let task = set.spawn_local({ let shared = shared.clone(); async move { *shared } });
  assert_eq!(set.block_on(&rt, async { task.await.unwrap() }), 5);
}
