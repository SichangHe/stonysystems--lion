use std::future::Future;
use std::pin::Pin;
use std::sync::{Arc, Mutex};
use std::task::{Context, Poll, Waker};

pub struct JoinError;

impl std::fmt::Display for JoinError {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    write!(f, "task failed")
  }
}

impl std::fmt::Debug for JoinError {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    write!(f, "JoinError")
  }
}

impl std::error::Error for JoinError {}

impl From<JoinError> for std::io::Error {
  fn from(e: JoinError) -> Self {
    std::io::Error::other(e)
  }
}

struct JoinState<T> {
  result: Option<T>,
  /// There will be no result: the task panicked or was dropped.
  has_failed: bool,
  waker: Option<Waker>,
}

pub struct JoinHandle<T> {
  state: Arc<Mutex<JoinState<T>>>,
}

impl<T> JoinHandle<T> {
  pub fn abort(&self) {}

  pub fn new() -> (Self, JoinSender<T>) {
    let state = Arc::new(Mutex::new(JoinState {
      result: None,
      has_failed: false,
      waker: None,
    }));
    let handle = JoinHandle { state: state.clone() };
    let sender = JoinSender { state: Some(state) };
    (handle, sender)
  }
}

impl<T> Future for JoinHandle<T> {
  type Output = Result<T, JoinError>;

  fn poll(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Result<T, JoinError>> {
    let mut state = self.state.lock().unwrap();

    if let Some(result) = state.result.take() {
      Poll::Ready(Ok(result))
    } else if state.has_failed {
      Poll::Ready(Err(JoinError))
    } else {
      let old = state.waker.replace(cx.waker().clone());
      drop(state);
      drop(old);
      Poll::Pending
    }
  }
}

pub struct JoinSender<T> {
  /// `None` once complete.
  state: Option<Arc<Mutex<JoinState<T>>>>,
}

impl<T> JoinSender<T> {
  pub fn complete(mut self, result: T) {
    let state = self.state.take().unwrap();
    let mut locked = state.lock().unwrap();
    locked.result = Some(result);
    let waker = locked.waker.take();
    // Before the wake, which can run any code, also the handle's `poll`.
    drop(locked);
    if let Some(waker) = waker {
      waker.wake();
    }
  }
}

impl<T> Drop for JoinSender<T> {
  fn drop(&mut self) {
    let Some(state) = self.state.take() else { return };
    // Poisoned only if the `clone` of a waker panicked in the handle's `poll`.
    let Ok(mut state) = state.lock() else { return };
    state.has_failed = true;
    let waker = state.waker.take();
    drop(state);
    if let Some(waker) = waker {
      waker.wake();
    }
  }
}

unsafe impl<T: Send> Send for JoinSender<T> {}

#[cfg(test)]
mod tests {
  use super::*;
  use std::task::Wake;

  /// Polls the handle in its `wake`, as an executor may that runs what is woken at once.
  #[derive(Default)]
  struct PollsNow {
    handle: Mutex<Option<JoinHandle<i32>>>,
    result: Mutex<Option<Result<i32, JoinError>>>,
  }

  impl Wake for PollsNow {
    fn wake(self: Arc<Self>) {
      let mut handle = self.handle.lock().unwrap().take().unwrap();
      let Poll::Ready(result) = Pin::new(&mut handle).poll(&mut Context::from_waker(Waker::noop()))
      else { panic!("woken too early") };
      *self.result.lock().unwrap() = Some(result);
    }
  }

  #[test]
  fn a_waker_may_poll_the_handle_at_once() {
    for completes in [true, false] {
      let (ended, end) = std::sync::mpsc::channel();
      std::thread::spawn(move || {
        let (mut handle, sender) = JoinHandle::new();
        let polls = Arc::new(PollsNow::default());
        let waker = polls.clone().into();
        assert!(Pin::new(&mut handle).poll(&mut Context::from_waker(&waker)).is_pending());
        *polls.handle.lock().unwrap() = Some(handle);
        if completes { sender.complete(7) } else { drop(sender) }
        let result = polls.result.lock().unwrap().take().unwrap();
        ended.send(result.ok()).unwrap();
      });
      let result = end.recv_timeout(std::time::Duration::from_secs(10)).expect("deadlock or panic");
      assert_eq!(result, completes.then_some(7));
    }
  }
}
