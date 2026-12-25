//! `spawn_blocking` may be called on any thread. Miri shows a data race if the threads count without a lock.

use std::future::Future;
use std::pin::pin;
use std::sync::Arc;
use std::task::{Context, Poll, Wake, Waker};
use std::thread::{self, Thread};

struct Unpark(Thread);

impl Wake for Unpark {
  fn wake(self: Arc<Self>) {
    self.0.unpark();
  }
}

/// Without a runtime, which Miri cannot run.
fn wait<T>(future: impl Future<Output = T>) -> T {
  let mut future = pin!(future);
  let waker = Waker::from(Arc::new(Unpark(thread::current())));
  loop {
    if let Poll::Ready(output) = future.as_mut().poll(&mut Context::from_waker(&waker)) {
      return output;
    }
    thread::park();
  }
}

#[test]
fn two_threads_spawn_blocking_closures() {
  thread::scope(|s| {
    for _ in 0..2 {
      s.spawn(|| {
        for i in 0..5 {
          assert!(matches!(wait(lion_executor::spawn_blocking(move || i)), Ok(j) if j == i));
        }
      });
    }
  });
}
