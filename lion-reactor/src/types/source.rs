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
/// `fd` must return the same number each time. That descriptor must stay open, and nobody may close it, as long as a
/// socket that is registered with it uses it. Else events are lost. If another registered source has got the number of
/// a closed one, the record of the closed one can even be used after it is freed.
pub unsafe trait OsSource {
  fn fd(&self) -> RawFd;
}

macro_rules! mio_sources {
  ($($T:ty),* $(,)?) => {
    $(
      // SAFETY: it owns its descriptor, and closes it only when it is dropped. Whoever registers it must deregister it before.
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
  mio::net::UnixStream,
}

impl<'a> Source<'a> {
  pub fn new(source: &'a impl OsSource) -> Self {
    Source { fd: source.fd(), _source: PhantomData }
  }
}
