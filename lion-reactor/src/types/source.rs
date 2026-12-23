use mio::{unix::SourceFd, Registry, Token};
use std::io::Result;
use std::os::fd::{AsRawFd, RawFd};
use vstd::prelude::*;
use crate::spec::types::SourceView;

verus! {

#[verifier::external_body]
pub struct Source<'a> {
  pub(crate) inner: &'a mut dyn mio::event::Source,
}

impl View for Source<'_> {
  type V = SourceView;

  #[verifier::external_body]
  spec fn view(&self) -> SourceView {
    unimplemented!()
  }
}

} // end verus!

/// What the OS can give events for.
///
/// # Safety
///
/// The token of a registration is an address, which the reactor reads when an event has it. So
/// `register` must pass on exactly the token that it was given, or fail without registering, and
/// no events may come after `deregister` succeeded.
pub unsafe trait OsSource: mio::event::Source {}

// SAFETY: mio passes the token to the OS, which returns it unchanged. Each is one file
// descriptor, registered with one call.
unsafe impl OsSource for mio::net::TcpListener {}
unsafe impl OsSource for mio::net::TcpStream {}
unsafe impl OsSource for mio::net::UdpSocket {}
unsafe impl OsSource for mio::net::UnixStream {}
unsafe impl OsSource for mio::net::UnixListener {}
unsafe impl OsSource for mio::net::UnixDatagram {}
unsafe impl OsSource for mio::unix::pipe::Sender {}
unsafe impl OsSource for mio::unix::pipe::Receiver {}
// Also if the number means another file by now, or none.
unsafe impl<T> OsSource for FdSource<T> {}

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

impl<T> mio::event::Source for FdSource<T> {
  fn register(&mut self, registry: &Registry, token: Token, interest: mio::Interest) -> Result<()> {
    SourceFd(&self.fd).register(registry, token, interest)
  }

  fn reregister(&mut self, registry: &Registry, token: Token, interest: mio::Interest) -> Result<()> {
    SourceFd(&self.fd).reregister(registry, token, interest)
  }

  fn deregister(&mut self, registry: &Registry) -> Result<()> {
    SourceFd(&self.fd).deregister(registry)
  }
}

impl<'a> Source<'a> {
  pub fn new(source: &'a mut impl OsSource) -> Self {
    Source { inner: source }
  }
}
