//! Races a future against a `Sleep`.

use super::{sleep, Duration, Instant, Sleep};
use std::fmt;
use std::future::{Future, IntoFuture};
use std::pin::Pin;
use std::task::{Context, Poll};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Elapsed;

impl fmt::Display for Elapsed {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    write!(f, "deadline has elapsed")
  }
}

impl std::error::Error for Elapsed {}

pub struct Timeout<F> {
  future: Pin<Box<F>>,
  sleep: Pin<Box<Sleep>>,
}

impl<F: Future> Future for Timeout<F> {
  type Output = Result<F::Output, Elapsed>;

  fn poll(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Self::Output> {
    if let Poll::Ready(output) = self.future.as_mut().poll(cx) {
      return Poll::Ready(Ok(output));
    }
    self.sleep.as_mut().poll(cx).map(|()| Err(Elapsed))
  }
}

pub fn timeout<F: IntoFuture>(duration: Duration, future: F) -> Timeout<F::IntoFuture> {
  Timeout { future: Box::pin(future.into_future()), sleep: Box::pin(sleep(duration)) }
}

pub fn timeout_at<F: IntoFuture>(deadline: Instant, future: F) -> Timeout<F::IntoFuture> {
  Timeout { future: Box::pin(future.into_future()), sleep: Box::pin(Sleep::new(deadline)) }
}

impl From<Elapsed> for std::io::Error {
  fn from(_: Elapsed) -> Self {
    std::io::ErrorKind::TimedOut.into()
  }
}
