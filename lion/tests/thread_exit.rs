//! Alone in its file, as it aborts the program where it fails.

use lion::runtime::Builder;
use lion::time::sleep;
use std::time::Duration;

/// Not with `lion::spawn` or `LocalSet`: they need thread-locals that may be gone, and panic then.
fn use_runtimes() {
  let nap = || sleep(Duration::from_millis(1));
  Builder::new_current_thread().enable_all().build().unwrap().block_on(async { nap().await });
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

/// In a thread-local's destructor, when Lion's own thread-locals may be gone.
#[test]
fn runtimes_during_a_threads_exit() {
  std::thread::spawn(|| {
    AT_EXIT.with(|_| {});
    use_runtimes();
  })
  .join()
  .unwrap();
}
