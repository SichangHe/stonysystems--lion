use std::marker::PhantomData;
use std::os::fd::{AsRawFd, RawFd};
use vstd::prelude::*;
use crate::spec::types::SourceView;

verus! {

#[verifier::external_body]
pub struct Source<'a> {
  pub(crate) fd: RawFd,
  _source: PhantomData<&'a ()>,
}

impl View for Source<'_> {
  type V = SourceView;

  #[verifier::external_body]
  spec fn view(&self) -> SourceView {
    unimplemented!()
  }
}

} // end verus!

/// What the OS can give events for. It is registered by its number, so that any reactor can take
/// it over and any thread can deregister it: mio's own types refuse a second `Registry` in debug
/// builds.
///
/// # Safety
///
/// `fd` must return the same number each time.
pub unsafe trait OsSource {
  fn fd(&self) -> RawFd;
}

macro_rules! mio_sources {
  ($($T:ty),* $(,)?) => {
    $(
      // SAFETY: a mio type is one descriptor, which it keeps until it is dropped.
      unsafe impl OsSource for $T {
        fn fd(&self) -> RawFd {
          self.as_raw_fd()
        }
      }
    )*
  };
}

mio_sources! {
  mio::net::TcpListener, mio::net::TcpStream, mio::net::UdpSocket,
  mio::net::UnixStream, mio::net::UnixListener, mio::net::UnixDatagram,
  mio::unix::pipe::Sender, mio::unix::pipe::Receiver,
}

// SAFETY: asked once. The number may mean another file by now, or none.
unsafe impl<T> OsSource for FdSource<T> {
  fn fd(&self) -> RawFd {
    self.fd
  }
}

/// What `T` says is its file descriptor, asked once.
pub struct FdSource<T> {
  fd: RawFd,
  pub inner: T,
}

impl<T: AsRawFd> FdSource<T> {
  pub fn new(inner: T) -> Self {
    FdSource { fd: inner.as_raw_fd(), inner }
  }
}

impl<'a> Source<'a> {
  pub fn new(source: &'a impl OsSource) -> Self {
    Source { fd: source.fd(), _source: PhantomData }
  }
}
