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

impl<'a> Source<'a> {
  pub fn new(source: &'a mut impl OsSource) -> Self {
    Source { inner: source }
  }
}
