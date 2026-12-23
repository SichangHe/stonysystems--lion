//! Waits for any file descriptor that the OS gives events for. As Tokio's `AsyncFd`, and
//! upstream's (3496113, Shuai Mu).
#![cfg_attr(verus_keep_ghost, verus::trusted)]

use crate::net::io::Io;
use crate::net::tcp::method::IoMethod;
use lion_reactor::{FdSource, Readiness};
use std::fmt;
use std::io::{ErrorKind, Result};
use std::os::fd::{AsRawFd, RawFd};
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
    Ok(AsyncFd { io: Io::new(FdSource::new(inner), interest)? })
  }

  pub fn get_ref(&self) -> &T {
    &self.io.source().inner
  }

  pub fn get_mut(&mut self) -> &mut T {
    &mut self.io.source_mut().inner
  }

  pub fn into_inner(self) -> T {
    self.io.into_source().inner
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

  /// Runs `f` when the descriptor is ready, until it does not say `WouldBlock`.
  pub async fn async_io<R>(&self, interest: Interest, mut f: impl FnMut(&T) -> Result<R>) -> Result<R> {
    self.io.async_io(interest, |source| f(&source.inner)).await
  }

  pub fn try_io<R>(&self, interest: Interest, f: impl FnOnce(&T) -> Result<R>) -> Result<R> {
    self.io.try_io(interest, |source| f(&source.inner))
  }
}

impl<T: AsRawFd> AsRawFd for AsyncFd<T> {
  fn as_raw_fd(&self) -> RawFd {
    self.get_ref().as_raw_fd()
  }
}

impl<T: AsRawFd + fmt::Debug> fmt::Debug for AsyncFd<T> {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    f.debug_struct("AsyncFd").field("inner", self.get_ref()).finish()
  }
}

#[must_use = "You must explicitly choose whether to clear the readiness state by calling a method on ReadyGuard"]
pub struct AsyncFdReadyGuard<'a, T: AsRawFd> {
  fd: &'a AsyncFd<T>,
  ready: Ready,
  /// From when `ready` was found.
  seen: Readiness,
}

impl<'a, T: AsRawFd> AsyncFdReadyGuard<'a, T> {
  /// To be called only after an operation said `WouldBlock`: only then another event comes. Does
  /// nothing if one came since this guard was made.
  pub fn clear_ready(&mut self) {
    if self.ready.is_readable() {
      self.fd.io.clear(IoMethod::Read, self.seen);
    }
    if self.ready.is_writable() {
      self.fd.io.clear(IoMethod::Write, self.seen);
    }
    self.ready = Ready::EMPTY;
  }

  pub fn retain_ready(&mut self) {}

  pub fn ready(&self) -> Ready {
    self.ready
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

/// The operation would block.
#[derive(Debug)]
pub struct TryIoError(());
