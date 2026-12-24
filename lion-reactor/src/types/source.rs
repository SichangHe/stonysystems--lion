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
/// The reactor gets the events of a source only if `register` passes on the token that it was given.
pub trait OsSource: mio::event::Source {}

impl OsSource for mio::net::TcpListener {}
impl OsSource for mio::net::TcpStream {}
impl OsSource for mio::net::UdpSocket {}
impl OsSource for mio::net::UnixStream {}

impl<'a> Source<'a> {
  pub fn new(source: &'a mut impl OsSource) -> Self {
    Source { inner: source }
  }
}
