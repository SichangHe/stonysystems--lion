//! Alone in its file, as it aborts the program where it fails.

use lion::runtime::Builder;
use lion::time::sleep;
use std::time::Duration;

struct AtExit;

impl Drop for AtExit {
  fn drop(&mut self) {
    Builder::new_current_thread().enable_all().build().unwrap().block_on(sleep(Duration::from_millis(1)));
  }
}

thread_local!(static AT_EXIT: AtExit = const { AtExit });

/// In a thread-local's destructor, when Lion's own thread-locals may be gone.
#[test]
fn a_runtime_during_a_threads_exit() {
  std::thread::spawn(|| {
    AT_EXIT.with(|_| {});
    Builder::new_current_thread().enable_all().build().unwrap().block_on(sleep(Duration::from_millis(1)));
  })
  .join()
  .unwrap();
}
