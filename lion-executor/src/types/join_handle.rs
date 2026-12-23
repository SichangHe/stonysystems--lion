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
      state.waker = Some(cx.waker().clone());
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
    let mut state = state.lock().unwrap();
    state.result = Some(result);
    if let Some(waker) = state.waker.take() {
      waker.wake();
    }
  }
}

impl<T> Drop for JoinSender<T> {
  fn drop(&mut self) {
    let Some(state) = self.state.take() else { return };
    // Never poisoned: nothing panics under the lock but a waker, and then there was a result.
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
