//! Alone in its file, as it aborts the program where it fails.

use lion::runtime::{Builder, Handle};
use lion::task::{spawn_blocking, spawn_local, LocalSet};
use lion::time::sleep;
use std::time::Duration;

/// All that needs to know which runtime or `LocalSet` is the current one.
fn use_runtimes() {
  let nap = || sleep(Duration::from_millis(1));
  let one = Builder::new_current_thread().enable_all().build().unwrap();
  one.block_on(async {
    nap().await;
    lion::spawn(async move { nap().await }).await.unwrap();
    spawn_blocking(|| Handle::current().spawn(async {})).await.unwrap().await.unwrap();
    Handle::current().block_on(async { nap().await });
  });
  let set = LocalSet::new();
  let early = set.spawn_local(async { spawn_local(async { 1 }).await.unwrap() });
  let sum = set.block_on(&one, async { early.await.unwrap() + spawn_local(async { 2 }).await.unwrap() });
  assert_eq!(sum, 3);
  assert!(Handle::try_current().is_err());
  let many = Builder::new_multi_thread().worker_threads(1).enable_all().build().unwrap();
  many.block_on(many.spawn(async move { nap().await })).unwrap();
  many.handle().block_on(async { nap().await });
}

struct AtExit;

impl Drop for AtExit {
  fn drop(&mut self) {
    use_runtimes();
  }
}

thread_local!(static AT_EXIT: AtExit = const { AtExit });

/// In a thread-local's destructor. Those that Lion uses later go before it. Tokio aborts here.
#[test]
fn runtimes_during_a_threads_exit() {
  std::thread::spawn(|| {
    AT_EXIT.with(|_| {});
    use_runtimes();
  })
  .join()
  .unwrap();
}
