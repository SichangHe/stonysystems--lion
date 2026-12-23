//! What all sockets share: a registered source, and one way to wait for it.
#![cfg_attr(verus_keep_ghost, verus::trusted)]

use crate::net::tcp::kernel::{IoAction, IoKernel};
use crate::net::tcp::method::IoMethod;
use crate::net::waiters::{Waiter, Waiters};
use lion_executor::{coop, reactor_waker};
use lion_reactor::{IoResource, IoResult, OsSource, Readiness, ReactorHandle, Source};
use std::future::poll_fn;
use std::io::{ErrorKind, Result};
use std::sync::{Arc, Mutex, PoisonError};
use std::task::{Context, Poll};
use tokio::io::{Interest, Ready};

/// The key of whoever calls a `poll_*` method of a socket. Only the last one is woken.
pub(crate) const POLLER: usize = 0;

pub(crate) struct Io<S: OsSource> {
  /// `None` only once `into_source` took it.
  source: Option<S>,
  resource: Arc<IoResource>,
  /// Records each poll. Locked so that tasks on different threads may share the socket.
  kernel: Mutex<IoKernel>,
  readers: Arc<Waiters>,
  writers: Arc<Waiters>,
}

/// The reactor waits only for these two. Without this, others would wait for ever.
fn check(interest: Interest) -> Result<()> {
  let known = [Interest::READABLE, Interest::WRITABLE, Interest::READABLE | Interest::WRITABLE];
  if known.contains(&interest) {
    return Ok(());
  }
  Err(std::io::Error::new(ErrorKind::Unsupported, format!("Lion cannot wait for {interest:?}")))
}

impl<S: OsSource> Io<S> {
  /// Also gives back a source that the reactor did not take.
  pub(crate) fn try_new(mut source: S, interest: Interest) -> std::result::Result<Self, (S, std::io::Error)> {
    if let Err(e) = check(interest) {
      return Err((source, e));
    }
    let interest = lion_reactor::Interest { readable: interest.is_readable(), writable: interest.is_writable() };
    match ReactorHandle::new().register_io_resource(&mut Source::new(&mut source), interest) {
      IoResult::Ok(resource) => Ok(Io {
        source: Some(source),
        kernel: Mutex::new(IoKernel::new(resource.id().0)),
        resource,
        readers: Arc::default(),
        writers: Arc::default(),
      }),
      IoResult::Err(e) => Err((source, e.into())),
    }
  }

  pub(crate) fn new(source: S, interest: Interest) -> Result<Self> {
    Self::try_new(source, interest).map_err(|(_, e)| e)
  }

  pub(crate) fn source(&self) -> &S {
    self.source.as_ref().expect("the source is there until `into_source`")
  }

  pub(crate) fn source_mut(&mut self) -> &mut S {
    self.source.as_mut().expect("the source is there until `into_source`")
  }

  pub(crate) fn into_source(mut self) -> S {
    self.deregister();
    self.source.take().expect("the source is there until `into_source`")
  }

  fn deregister(&mut self) {
    if let Some(source) = &mut self.source {
      // SAFETY: `source` was registered with it, and is gone right after this.
      let _ = unsafe { ReactorHandle::new().deregister_io_resource(&self.resource, &mut Source::new(source)) };
      self.kernel.get_mut().unwrap_or_else(PoisonError::into_inner).drop_step();
    }
  }

  /// To be called only after the OS said that there is no more: only then it sends an event.
  /// `seen` must be from before the OS was asked: an event may have come since.
  pub(crate) fn clear(&self, method: IoMethod, seen: Readiness) {
    match method {
      IoMethod::Read | IoMethod::Accept => self.resource.clear_readable(seen),
      IoMethod::Write => self.resource.clear_writable(seen),
    }
  }

  fn waiters(&self, method: IoMethod) -> &Arc<Waiters> {
    match method {
      IoMethod::Read | IoMethod::Accept => &self.readers,
      IoMethod::Write => &self.writers,
    }
  }

  /// The one place where a socket waits. `operation` runs only if the source is ready; if it
  /// would block, or the source is not ready, the waiter `key` is woken at the next event. It gets
  /// the readiness from before it ran, for `clear`.
  pub(crate) fn poll<T>(
    &self,
    cx: &mut Context<'_>,
    key: usize,
    method: IoMethod,
    operation: impl FnOnce(&S, Readiness) -> Result<T>,
  ) -> Poll<Result<T>> {
    let cost = match method {
      // So that a burst of connections is not split over turns.
      IoMethod::Accept => coop::CHEAP,
      IoMethod::Read | IoMethod::Write => coop::SYSTEM_CALL,
    };
    coop::limited(cx, cost, |cx| {
      let seen = self.resource.readiness();
      let was_ready = match method {
        IoMethod::Read | IoMethod::Accept => seen.is_readable(),
        IoMethod::Write => seen.is_writable(),
      };
      let result = was_ready.then(|| operation(self.source(), seen));
      let would_block = matches!(&result, Some(Err(e)) if e.kind() == ErrorKind::WouldBlock);
      if would_block {
        self.clear(method, seen);
      }
      let mut kernel = self.kernel.lock().unwrap_or_else(PoisonError::into_inner);
      let action = kernel.poll_step(method, was_ready, would_block);
      drop(kernel);
      match (action, result) {
        (IoAction::Complete, Some(result)) => Poll::Ready(result),
        _ => {
          let waker = self.waiters(method).wait(key, reactor_waker(cx));
          let interest = match method {
            IoMethod::Read | IoMethod::Accept => lion_reactor::Interest::READABLE,
            IoMethod::Write => lion_reactor::Interest::WRITABLE,
          };
          // Wakes at once if an event came since `seen`, which only another thread can have noted.
          ReactorHandle::new().set_waker(&self.resource, interest, waker);
          Poll::Pending
        }
      }
    })
  }

  pub(crate) fn poll_ready(&self, cx: &mut Context<'_>, key: usize, method: IoMethod) -> Poll<Result<()>> {
    self.poll(cx, key, method, |_, _| Ok(()))
  }

  /// Any number of tasks may wait with this. Cancel safe.
  pub(crate) async fn run<T>(&self, method: IoMethod, mut operation: impl FnMut(&S) -> Result<T>) -> Result<T> {
    let waiter = Waiter(self.waiters(method));
    poll_fn(|cx| self.poll(cx, waiter.key(), method, |source, _| operation(source))).await
  }

  /// Waits until one direction of `interest` is ready. Also returns the readiness that it found.
  pub(crate) async fn ready(&self, interest: Interest) -> Result<(Ready, Readiness)> {
    check(interest)?;
    let (reader, writer) = (Waiter(&self.readers), Waiter(&self.writers));
    let seen = poll_fn(|cx| {
      let mut result = Poll::Pending;
      if interest.is_readable() {
        result = self.poll(cx, reader.key(), IoMethod::Read, |_, seen| Ok(seen));
      }
      if interest.is_writable() && result.is_pending() {
        result = self.poll(cx, writer.key(), IoMethod::Write, |_, seen| Ok(seen));
      }
      result
    })
    .await?;
    Ok((Self::ready_in(seen, interest), seen))
  }

  fn ready_in(seen: Readiness, interest: Interest) -> Ready {
    let states = [
      (interest.is_readable() && seen.is_readable(), Ready::READABLE),
      (interest.is_readable() && seen.is_read_closed(), Ready::READ_CLOSED),
      (interest.is_writable() && seen.is_writable(), Ready::WRITABLE),
      (interest.is_writable() && seen.is_write_closed(), Ready::WRITE_CLOSED),
    ];
    states.into_iter().filter(|(is, _)| *is).fold(Ready::EMPTY, |all, (_, ready)| all | ready)
  }

  /// `WouldBlock` without running `operation` if no direction of `interest` is ready.
  pub(crate) fn try_io<T>(&self, interest: Interest, operation: impl FnOnce(&S) -> Result<T>) -> Result<T> {
    check(interest)?;
    let seen = self.resource.readiness();
    if Self::ready_in(seen, interest).is_empty() {
      return Err(ErrorKind::WouldBlock.into());
    }
    let result = operation(self.source());
    if matches!(&result, Err(e) if e.kind() == ErrorKind::WouldBlock) {
      if interest.is_readable() {
        self.clear(IoMethod::Read, seen);
      }
      if interest.is_writable() {
        self.clear(IoMethod::Write, seen);
      }
    }
    result
  }

  /// Waits for `interest` and runs `operation` until it does not say `WouldBlock`.
  pub(crate) async fn async_io<T>(
    &self,
    interest: Interest,
    mut operation: impl FnMut(&S) -> Result<T>,
  ) -> Result<T> {
    loop {
      self.ready(interest).await?;
      match self.try_io(interest, &mut operation) {
        Err(e) if e.kind() == ErrorKind::WouldBlock => {}
        result => return result,
      }
    }
  }
}

impl<S: OsSource> Drop for Io<S> {
  fn drop(&mut self) {
    self.deregister();
  }
}

/// What Tokio's sockets have in common. `$Socket` has a field `io`.
macro_rules! socket_methods {
  ($Socket:ident, $System:ty, $Std:ty, $Addr:ty) => {
    impl $Socket {
      pub(crate) fn from_system(socket: $System) -> std::io::Result<Self> {
        let interest = tokio::io::Interest::READABLE | tokio::io::Interest::WRITABLE;
        Ok($Socket { io: crate::net::io::Io::new(socket, interest)? })
      }

      /// Makes it non-blocking.
      pub fn from_std(socket: $Std) -> std::io::Result<Self> {
        socket.set_nonblocking(true)?;
        Self::from_system(<$System>::from_std(socket))
      }

      /// The socket stays non-blocking.
      pub fn into_std(self) -> std::io::Result<$Std> {
        Ok(std::os::fd::OwnedFd::from(self.io.into_source()).into())
      }

      pub fn local_addr(&self) -> std::io::Result<$Addr> {
        self.io.source().local_addr()
      }

      pub fn take_error(&self) -> std::io::Result<Option<std::io::Error>> {
        self.io.source().take_error()
      }
    }

    impl std::os::fd::AsRawFd for $Socket {
      fn as_raw_fd(&self) -> std::os::fd::RawFd {
        self.io.source().as_raw_fd()
      }
    }

    impl std::os::fd::AsFd for $Socket {
      fn as_fd(&self) -> std::os::fd::BorrowedFd<'_> {
        self.io.source().as_fd()
      }
    }

    impl std::fmt::Debug for $Socket {
      fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct(stringify!($Socket)).field("fd", &std::os::fd::AsRawFd::as_raw_fd(self)).finish()
      }
    }
  };
}
pub(crate) use socket_methods;

/// What Tokio's streams and datagram sockets have in common.
macro_rules! readiness_methods {
  ($Socket:ident) => {
    impl $Socket {
      /// Waits for one direction of `interest`. It may be wrong: then the operation says
      /// `WouldBlock`, and this waits again.
      pub async fn ready(&self, interest: tokio::io::Interest) -> std::io::Result<tokio::io::Ready> {
        Ok(self.io.ready(interest).await?.0)
      }

      pub async fn readable(&self) -> std::io::Result<()> {
        self.ready(tokio::io::Interest::READABLE).await.map(|_| ())
      }

      pub async fn writable(&self) -> std::io::Result<()> {
        self.ready(tokio::io::Interest::WRITABLE).await.map(|_| ())
      }

      /// `f` must do I/O on this socket, and say `WouldBlock` only if the OS did.
      pub fn try_io<R>(
        &self,
        interest: tokio::io::Interest,
        f: impl FnOnce() -> std::io::Result<R>,
      ) -> std::io::Result<R> {
        self.io.try_io(interest, |_| f())
      }

      /// Runs `f` when the socket is ready, until it does not say `WouldBlock`.
      pub async fn async_io<R>(
        &self,
        interest: tokio::io::Interest,
        mut f: impl FnMut() -> std::io::Result<R>,
      ) -> std::io::Result<R> {
        self.io.async_io(interest, |_| f()).await
      }
    }
  };
}
pub(crate) use readiness_methods;

impl<S: OsSource + std::fmt::Debug> std::fmt::Debug for Io<S> {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    self.source.fmt(f)
  }
}
