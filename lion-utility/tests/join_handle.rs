//! `JoinHandle` with a waker that is not Lion's.

use lion_executor::{JoinHandle, Runtime};
use lion_utility::yield_now;
use std::future::Future;
use std::pin::Pin;
use std::sync::{mpsc, Arc, Mutex};
use std::task::{Context, Poll, Wake, Waker};
use std::time::Duration;

/// Polls the handle inside `wake`, as some executors do.
struct PollsAtOnce {
  handle: Mutex<JoinHandle<u32>>,
  result: mpsc::Sender<u32>,
}

impl PollsAtOnce {
  fn poll(self: &Arc<Self>) {
    let waker = Waker::from(self.clone());
    let mut handle = self.handle.lock().unwrap();
    if let Poll::Ready(result) = Pin::new(&mut *handle).poll(&mut Context::from_waker(&waker)) {
      self.result.send(result.unwrap()).unwrap();
    }
  }
}

impl Wake for PollsAtOnce {
  fn wake(self: Arc<Self>) {
    self.poll();
  }
}

#[test]
fn a_waker_may_poll_the_handle_at_once() {
  let (result, results) = mpsc::channel();
  let thread = std::thread::spawn(move || {
    let rt = Runtime::new().unwrap();
    let handle = rt.handle().spawn(async {
      yield_now().await;
      7
    });
    Arc::new(PollsAtOnce { handle: Mutex::new(handle), result }).poll();
    rt.block_on(async {
      for _ in 0..4 {
        yield_now().await;
      }
    });
  });
  assert_eq!(results.recv_timeout(Duration::from_secs(20)), Ok(7));
  thread.join().unwrap();
}
