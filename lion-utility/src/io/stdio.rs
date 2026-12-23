//! The standard streams.
#![cfg_attr(verus_keep_ghost, verus::trusted)]

use crate::io::blocking::Blocking;
use std::io::{Result, Write};
use std::pin::Pin;
use std::sync::Arc;
use std::task::{Context, Poll};
use tokio::io::{AsyncRead, AsyncWrite, ReadBuf};

/// For programs that are not interactive: a read cannot be cancelled, and holds one thread of
/// the blocking pool until there is input.
#[derive(Debug)]
pub struct Stdin(Blocking<std::io::Stdin>);

pub fn stdin() -> Stdin {
  Stdin(Blocking::new(Arc::new(std::io::stdin())))
}

impl AsyncRead for Stdin {
  fn poll_read(self: Pin<&mut Self>, cx: &mut Context<'_>, buf: &mut ReadBuf<'_>) -> Poll<Result<()>> {
    self.get_mut().0.poll_read(cx, buf)
  }
}

macro_rules! output {
  ($Output:ident, $function:ident) => {
    /// A write goes on after it said that it is done: before the runtime ends, `flush` this.
    #[derive(Debug)]
    pub struct $Output(Blocking<std::io::$Output>);

    pub fn $function() -> $Output {
      $Output(Blocking::new(Arc::new(std::io::$function())))
    }

    impl AsyncWrite for $Output {
      fn poll_write(self: Pin<&mut Self>, cx: &mut Context<'_>, buf: &[u8]) -> Poll<Result<usize>> {
        self.get_mut().0.poll_write(cx, buf, |mut output, data| {
          output.write_all(data)?;
          output.flush()
        })
      }

      fn poll_flush(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Result<()>> {
        self.get_mut().0.poll_flush(cx)
      }

      fn poll_shutdown(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Result<()>> {
        self.poll_flush(cx)
      }
    }
  };
}

output!(Stdout, stdout);
output!(Stderr, stderr);
