//! Waits for any file descriptor that the OS gives events for. As Tokio's `AsyncFd`, and
//! upstream's (3496113, Shuai Mu).
#![cfg_attr(verus_keep_ghost, verus::trusted)]

use crate::net::io::{clear, Io, POLLER};
use crate::net::tcp::method::IoMethod;
use lion_reactor::{FdSource, Kept, Seen};
use std::fmt;
use std::io::{ErrorKind, Result};
use std::os::fd::{AsFd, AsRawFd, BorrowedFd, RawFd};
use std::task::{ready, Context, Poll};
use tokio::io::{Interest, Ready};

/// The descriptor must be non-blocking and stay open as long as this exists.
pub struct AsyncFd<T: AsRawFd> {
  io: Io<FdSource<T>>,
}

impl<T: AsRawFd> AsyncFd<T> {
  pub fn new(inner: T) -> Result<Self> {
    Self::with_interest(inner, Interest::READABLE | Interest::WRITABLE)
  }

  pub fn with_interest(inner: T, interest: Interest) -> Result<Self> {
    Self::try_with_interest(inner, interest).map_err(|e| e.cause)
  }

  /// Gives `inner` back if it fails.
  pub fn try_new(inner: T) -> std::result::Result<Self, AsyncFdRegisterError<T>> {
    Self::try_with_interest(inner, Interest::READABLE | Interest::WRITABLE)
  }

  /// Gives `inner` back if it fails.
  pub fn try_with_interest(inner: T, interest: Interest) -> std::result::Result<Self, AsyncFdRegisterError<T>> {
    match Io::try_new(FdSource::new(inner), interest) {
      Ok(io) => Ok(AsyncFd { io }),
      Err((source, cause)) => Err(AsyncFdRegisterError { inner: source.inner, cause }),
    }
  }

  /// As `try_new`, which Tokio replaced with this.
  ///
  /// # Safety
  ///
  /// The descriptor must stay open and the same as long as this exists.
  pub unsafe fn register(inner: T) -> std::result::Result<Self, AsyncFdRegisterError<T>> {
    Self::try_new(inner)
  }

  /// As `try_with_interest`.
  ///
  /// # Safety
  ///
  /// As `register`.
  pub unsafe fn register_with_interest(
    inner: T,
    interest: Interest,
  ) -> std::result::Result<Self, AsyncFdRegisterError<T>> {
    Self::try_with_interest(inner, interest)
  }

  pub fn get_ref(&self) -> &T {
    &self.io.source().inner
  }

  pub fn get_mut(&mut self) -> &mut T {
    &mut self.io.source_mut().inner
  }

  pub fn into_inner(self) -> T {
    self.io.into_source().0.inner
  }

  /// Waits for one direction of `interest`. Stays ready until the guard clears it.
  pub async fn ready(&self, interest: Interest) -> Result<AsyncFdReadyGuard<'_, T>> {
    let (ready, seen) = self.io.ready(interest).await?;
    Ok(AsyncFdReadyGuard { fd: self, ready, seen })
  }

  pub async fn readable(&self) -> Result<AsyncFdReadyGuard<'_, T>> {
    self.ready(Interest::READABLE).await
  }

  pub async fn writable(&self) -> Result<AsyncFdReadyGuard<'_, T>> {
    self.ready(Interest::WRITABLE).await
  }

  /// Of all that call this, only the last task is woken.
  pub fn poll_read_ready<'a>(&'a self, cx: &mut Context<'_>) -> Poll<Result<AsyncFdReadyGuard<'a, T>>> {
    let seen = ready!(self.io.poll(cx, POLLER, IoMethod::Read, |_, seen| Ok(seen)))?;
    Poll::Ready(Ok(AsyncFdReadyGuard { fd: self, ready: Io::<FdSource<T>>::ready_in(seen, Interest::READABLE), seen }))
  }

  /// Of all that call this, only the last task is woken.
  pub fn poll_write_ready<'a>(&'a self, cx: &mut Context<'_>) -> Poll<Result<AsyncFdReadyGuard<'a, T>>> {
    let seen = ready!(self.io.poll(cx, POLLER, IoMethod::Write, |_, seen| Ok(seen)))?;
    Poll::Ready(Ok(AsyncFdReadyGuard { fd: self, ready: Io::<FdSource<T>>::ready_in(seen, Interest::WRITABLE), seen }))
  }

  /// As `ready`, but the guard also gives the descriptor out as `&mut`.
  pub async fn ready_mut(&mut self, interest: Interest) -> Result<AsyncFdReadyMutGuard<'_, T>> {
    let (ready, seen) = self.io.ready(interest).await?;
    let seen = self.io.keep(seen);
    Ok(AsyncFdReadyMutGuard { fd: self, ready, seen })
  }

  pub async fn readable_mut(&mut self) -> Result<AsyncFdReadyMutGuard<'_, T>> {
    self.ready_mut(Interest::READABLE).await
  }

  pub async fn writable_mut(&mut self) -> Result<AsyncFdReadyMutGuard<'_, T>> {
    self.ready_mut(Interest::WRITABLE).await
  }

  /// As `poll_read_ready`.
  pub fn poll_read_ready_mut<'a>(&'a mut self, cx: &mut Context<'_>) -> Poll<Result<AsyncFdReadyMutGuard<'a, T>>> {
    let AsyncFdReadyGuard { ready, seen, .. } = ready!(self.poll_read_ready(cx))?;
    let seen = self.io.keep(seen);
    Poll::Ready(Ok(AsyncFdReadyMutGuard { fd: self, ready, seen }))
  }

  /// As `poll_write_ready`.
  pub fn poll_write_ready_mut<'a>(&'a mut self, cx: &mut Context<'_>) -> Poll<Result<AsyncFdReadyMutGuard<'a, T>>> {
    let AsyncFdReadyGuard { ready, seen, .. } = ready!(self.poll_write_ready(cx))?;
    let seen = self.io.keep(seen);
    Poll::Ready(Ok(AsyncFdReadyMutGuard { fd: self, ready, seen }))
  }

  /// Runs `f` when the descriptor is ready, until it does not say `WouldBlock`.
  pub async fn async_io<R>(&self, interest: Interest, mut f: impl FnMut(&T) -> Result<R>) -> Result<R> {
    self.io.async_io(interest, |source| f(&source.inner)).await
  }

  pub fn try_io<R>(&self, interest: Interest, f: impl FnOnce(&T) -> Result<R>) -> Result<R> {
    self.io.try_io(interest, |source| f(&source.inner))
  }

  /// As `async_io`.
  pub async fn async_io_mut<R>(&mut self, interest: Interest, mut f: impl FnMut(&mut T) -> Result<R>) -> Result<R> {
    self.io.async_io_mut(interest, |source| f(&mut source.inner)).await
  }

  pub fn try_io_mut<R>(&mut self, interest: Interest, f: impl FnOnce(&mut T) -> Result<R>) -> Result<R> {
    self.io.try_io_mut(interest, |source| f(&mut source.inner))
  }
}

impl<T: AsRawFd> AsRawFd for AsyncFd<T> {
  fn as_raw_fd(&self) -> RawFd {
    self.get_ref().as_raw_fd()
  }
}

impl<T: AsRawFd> AsFd for AsyncFd<T> {
  fn as_fd(&self) -> BorrowedFd<'_> {
    // SAFETY: `T` must keep its descriptor open and the same, as `AsyncFd` asks.
    unsafe { BorrowedFd::borrow_raw(self.as_raw_fd()) }
  }
}

impl<T: AsRawFd + fmt::Debug> fmt::Debug for AsyncFd<T> {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    f.debug_struct("AsyncFd").field("inner", self.get_ref()).finish()
  }
}

/// Notes that what is in both is not ready any more, and returns what still is.
fn clear_matching(ready: Ready, only: Ready, seen: Seen<'_>) -> Ready {
  let cleared = ready & only;
  if cleared.is_readable() {
    clear(IoMethod::Read, seen);
  }
  if cleared.is_writable() {
    clear(IoMethod::Write, seen);
  }
  ready - cleared
}

macro_rules! guard_methods {
  ($Guard:ident) => {
    impl<'a, T: AsRawFd> $Guard<'a, T> {
      /// To be called only after an operation said `WouldBlock`: only then another event comes. Does
      /// nothing if one came since this guard was made.
      pub fn clear_ready(&mut self) {
        self.clear_ready_matching(self.ready);
      }

      /// As `clear_ready`, but only what is in `ready` too.
      pub fn clear_ready_matching(&mut self, ready: Ready) {
        self.ready = clear_matching(self.ready, ready, self.seen());
      }

      pub fn retain_ready(&mut self) {}

      pub fn ready(&self) -> Ready {
        self.ready
      }
    }

    impl<T: AsRawFd + fmt::Debug> fmt::Debug for $Guard<'_, T> {
      fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct(stringify!($Guard)).field("async_fd", &self.fd).finish()
      }
    }
  };
}

#[must_use = "You must explicitly choose whether to clear the readiness state by calling a method on ReadyGuard"]
pub struct AsyncFdReadyGuard<'a, T: AsRawFd> {
  fd: &'a AsyncFd<T>,
  ready: Ready,
  /// From when `ready` was found.
  seen: Seen<'a>,
}

guard_methods!(AsyncFdReadyGuard);

impl<'a, T: AsRawFd> AsyncFdReadyGuard<'a, T> {
  fn seen(&self) -> Seen<'a> {
    self.seen
  }

  /// Clears the readiness if `f` says `WouldBlock`.
  pub fn try_io<R>(
    &mut self,
    f: impl FnOnce(&'a AsyncFd<T>) -> Result<R>,
  ) -> std::result::Result<Result<R>, TryIoError> {
    match f(self.fd) {
      Err(e) if e.kind() == ErrorKind::WouldBlock => {
        self.clear_ready();
        Err(TryIoError(()))
      }
      result => Ok(result),
    }
  }

  pub fn get_ref(&self) -> &'a AsyncFd<T> {
    self.fd
  }

  pub fn get_inner(&self) -> &'a T {
    self.fd.get_ref()
  }
}

/// As `AsyncFdReadyGuard`, but it has the descriptor alone.
#[must_use = "You must explicitly choose whether to clear the readiness state by calling a method on ReadyGuard"]
pub struct AsyncFdReadyMutGuard<'a, T: AsRawFd> {
  fd: &'a mut AsyncFd<T>,
  ready: Ready,
  seen: Kept,
}

guard_methods!(AsyncFdReadyMutGuard);

impl<T: AsRawFd> AsyncFdReadyMutGuard<'_, T> {
  fn seen(&self) -> Seen<'_> {
    self.seen.seen()
  }

  /// Clears the readiness if `f` says `WouldBlock`.
  pub fn try_io<R>(
    &mut self,
    f: impl FnOnce(&mut AsyncFd<T>) -> Result<R>,
  ) -> std::result::Result<Result<R>, TryIoError> {
    match f(self.fd) {
      Err(e) if e.kind() == ErrorKind::WouldBlock => {
        self.clear_ready();
        Err(TryIoError(()))
      }
      result => Ok(result),
    }
  }

  pub fn get_ref(&self) -> &AsyncFd<T> {
    self.fd
  }

  pub fn get_mut(&mut self) -> &mut AsyncFd<T> {
    self.fd
  }

  pub fn get_inner(&self) -> &T {
    self.fd.get_ref()
  }

  pub fn get_inner_mut(&mut self) -> &mut T {
    self.fd.get_mut()
  }
}

/// The descriptor and why it cannot be waited for.
pub struct AsyncFdRegisterError<T> {
  inner: T,
  cause: std::io::Error,
}

/// An older name.
pub type AsyncFdTryNewError<T> = AsyncFdRegisterError<T>;

impl<T> AsyncFdRegisterError<T> {
  pub fn into_parts(self) -> (T, std::io::Error) {
    (self.inner, self.cause)
  }
}

impl<T> fmt::Display for AsyncFdRegisterError<T> {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    self.cause.fmt(f)
  }
}

impl<T> fmt::Debug for AsyncFdRegisterError<T> {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    fmt::Debug::fmt(&self.cause, f)
  }
}

impl<T> std::error::Error for AsyncFdRegisterError<T> {
  fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
    Some(&self.cause)
  }
}

impl<T> From<AsyncFdRegisterError<T>> for std::io::Error {
  fn from(error: AsyncFdRegisterError<T>) -> Self {
    error.cause
  }
}

/// The operation would block.
#[derive(Debug)]
pub struct TryIoError(());
