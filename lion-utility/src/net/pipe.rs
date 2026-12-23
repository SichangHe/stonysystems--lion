//! Pipes, with or without a name.
#![cfg_attr(verus_keep_ghost, verus::trusted)]

use crate::net::io::{read_into, Io, POLLER};
use crate::net::tcp::method::IoMethod;
use bytes::BufMut;
use mio::unix::pipe as system;
use std::fs::File;
use std::io::{Error, ErrorKind, IoSlice, IoSliceMut, Read, Result, Write};
use std::os::fd::{AsFd, AsRawFd, BorrowedFd, OwnedFd, RawFd};
use std::os::unix::fs::{FileTypeExt, OpenOptionsExt};
use std::path::Path;
use std::pin::Pin;
use std::task::{Context, Poll};
use tokio::io::{AsyncRead, AsyncWrite, Interest, ReadBuf, Ready};

pub fn pipe() -> Result<(Sender, Receiver)> {
  let (sender, receiver) = system::new()?;
  Ok((Sender::from_system(sender)?, Receiver::from_system(receiver)?))
}

/// How to open a pipe that has a name, a FIFO.
#[derive(Clone, Debug, Default)]
pub struct OpenOptions {
  read_write: bool,
  unchecked: bool,
}

impl OpenOptions {
  pub fn new() -> Self {
    Self::default()
  }

  /// Opens it for reading and writing, so that a sender needs no receiver, and a receiver never comes to
  /// the end.
  pub fn read_write(&mut self, value: bool) -> &mut Self {
    self.read_write = value;
    self
  }

  /// Does not look whether it is a pipe.
  pub fn unchecked(&mut self, value: bool) -> &mut Self {
    self.unchecked = value;
    self
  }

  pub fn open_receiver(&self, path: impl AsRef<Path>) -> Result<Receiver> {
    Receiver::from_file_unchecked(self.open(path.as_ref(), File::options().read(true).write(self.read_write))?)
  }

  /// Fails with `ENXIO` if nobody has it open for reading.
  pub fn open_sender(&self, path: impl AsRef<Path>) -> Result<Sender> {
    Sender::from_file_unchecked(self.open(path.as_ref(), File::options().write(true).read(self.read_write))?)
  }

  fn open(&self, path: &Path, options: &mut std::fs::OpenOptions) -> Result<File> {
    let file = options.custom_flags(libc::O_NONBLOCK).open(path)?;
    if !self.unchecked {
      check_is_pipe(&file)?;
    }
    Ok(file)
  }
}

fn check_is_pipe(file: &File) -> Result<()> {
  if file.metadata()?.file_type().is_fifo() {
    Ok(())
  } else {
    Err(Error::new(ErrorKind::InvalidInput, "not a pipe"))
  }
}

/// Whether it is open for `access`, maybe among others.
fn check_access(file: &File, access: libc::c_int) -> Result<()> {
  // SAFETY: only reads the flags of an open file.
  let flags = unsafe { libc::fcntl(file.as_raw_fd(), libc::F_GETFL) };
  if flags == -1 {
    return Err(Error::last_os_error());
  }
  if [access, libc::O_RDWR].contains(&(flags & libc::O_ACCMODE)) {
    Ok(())
  } else {
    Err(Error::new(ErrorKind::InvalidInput, "the pipe is not open for this direction"))
  }
}

fn closed() -> Error {
  Error::new(ErrorKind::BrokenPipe, "the pipe was shut down")
}

/// What both ends have. `io` gives an error after `shutdown`.
macro_rules! end_methods {
  ($End:ident, $System:ty, $interest:expr, $access:expr) => {
    impl $End {
      /// Makes it non-blocking. Fails if it is no pipe, or not open for this direction.
      pub fn from_file(file: File) -> Result<Self> {
        check_is_pipe(&file)?;
        check_access(&file, $access)?;
        let pipe = <$System>::from(OwnedFd::from(file));
        pipe.set_nonblocking(true)?;
        Self::from_system(pipe)
      }

      /// As `from_file`.
      pub fn from_owned_fd(fd: OwnedFd) -> Result<Self> {
        Self::from_file(fd.into())
      }

      /// It must be a non-blocking pipe that is open for this direction.
      pub fn from_file_unchecked(file: File) -> Result<Self> {
        Self::from_owned_fd_unchecked(file.into())
      }

      /// As `from_file_unchecked`.
      pub fn from_owned_fd_unchecked(fd: OwnedFd) -> Result<Self> {
        Self::from_system(fd.into())
      }

      /// It blocks again, as another process needs it.
      pub fn into_blocking_fd(self) -> Result<OwnedFd> {
        let pipe = self.into_system()?;
        pipe.set_nonblocking(false)?;
        Ok(pipe.into())
      }

      pub fn into_nonblocking_fd(self) -> Result<OwnedFd> {
        Ok(self.into_system()?.into())
      }

      pub async fn ready(&self, interest: Interest) -> Result<Ready> {
        Ok(self.io()?.ready(interest).await?.0)
      }

      /// `f` must do I/O on this pipe, and say `WouldBlock` only if the OS did.
      pub fn try_io<R>(&self, f: impl FnOnce() -> Result<R>) -> Result<R> {
        self.io()?.try_io($interest, |_| f())
      }
    }

    impl AsRawFd for $End {
      fn as_raw_fd(&self) -> RawFd {
        self.as_fd().as_raw_fd()
      }
    }

    /// Panics after `shutdown`.
    impl AsFd for $End {
      fn as_fd(&self) -> BorrowedFd<'_> {
        self.io().expect("the pipe is open").source().as_fd()
      }
    }
  };
}

end_methods!(Sender, system::Sender, Interest::WRITABLE, libc::O_WRONLY);
end_methods!(Receiver, system::Receiver, Interest::READABLE, libc::O_RDONLY);

#[derive(Debug)]
pub struct Sender {
  /// `None` after `shutdown`, which closes it, so that the receiver comes to the end.
  io: Option<Io<system::Sender>>,
}

impl Sender {
  pub(crate) fn from_system(pipe: system::Sender) -> Result<Self> {
    Ok(Sender { io: Some(Io::new(pipe, Interest::WRITABLE)?) })
  }

  fn into_system(self) -> Result<system::Sender> {
    let (pipe, result) = self.io.ok_or_else(closed)?.into_source();
    result.map(|()| pipe)
  }

  fn io(&self) -> Result<&Io<system::Sender>> {
    self.io.as_ref().ok_or_else(closed)
  }

  pub async fn writable(&self) -> Result<()> {
    self.ready(Interest::WRITABLE).await.map(|_| ())
  }

  /// Of all that call this or `poll_write`, only the last task is woken.
  pub fn poll_write_ready(&self, cx: &mut Context<'_>) -> Poll<Result<()>> {
    self.io()?.poll_ready(cx, POLLER, IoMethod::Write)
  }

  pub fn try_write(&self, buf: &[u8]) -> Result<usize> {
    self.io()?.try_io(Interest::WRITABLE, |mut pipe| pipe.write(buf))
  }

  pub fn try_write_vectored(&self, bufs: &[IoSlice<'_>]) -> Result<usize> {
    self.io()?.try_io(Interest::WRITABLE, |mut pipe| pipe.write_vectored(bufs))
  }
}

impl AsyncWrite for Sender {
  fn poll_write(self: Pin<&mut Self>, cx: &mut Context<'_>, buf: &[u8]) -> Poll<Result<usize>> {
    self.io()?.poll(cx, POLLER, IoMethod::Write, |mut pipe, _| pipe.write(buf))
  }

  fn poll_write_vectored(
    self: Pin<&mut Self>,
    cx: &mut Context<'_>,
    bufs: &[IoSlice<'_>],
  ) -> Poll<Result<usize>> {
    self.io()?.poll(cx, POLLER, IoMethod::Write, |mut pipe, _| pipe.write_vectored(bufs))
  }

  fn is_write_vectored(&self) -> bool {
    true
  }

  fn poll_flush(self: Pin<&mut Self>, _cx: &mut Context<'_>) -> Poll<Result<()>> {
    Poll::Ready(Ok(()))
  }

  fn poll_shutdown(mut self: Pin<&mut Self>, _cx: &mut Context<'_>) -> Poll<Result<()>> {
    self.io = None;
    Poll::Ready(Ok(()))
  }
}

#[derive(Debug)]
pub struct Receiver {
  io: Io<system::Receiver>,
}

impl Receiver {
  pub(crate) fn from_system(pipe: system::Receiver) -> Result<Self> {
    // A read before the first sender opens the pipe would find the end, but no event comes until then.
    Ok(Receiver { io: Io::new_unready(pipe, Interest::READABLE)? })
  }

  fn into_system(self) -> Result<system::Receiver> {
    let (pipe, result) = self.io.into_source();
    result.map(|()| pipe)
  }

  fn io(&self) -> Result<&Io<system::Receiver>> {
    Ok(&self.io)
  }

  pub async fn readable(&self) -> Result<()> {
    self.ready(Interest::READABLE).await.map(|_| ())
  }

  /// Of all that call this or `poll_read`, only the last task is woken.
  pub fn poll_read_ready(&self, cx: &mut Context<'_>) -> Poll<Result<()>> {
    self.io.poll_ready(cx, POLLER, IoMethod::Read)
  }

  pub fn try_read(&self, buf: &mut [u8]) -> Result<usize> {
    self.io.try_io(Interest::READABLE, |mut pipe| pipe.read(buf))
  }

  pub fn try_read_vectored(&self, bufs: &mut [IoSliceMut<'_>]) -> Result<usize> {
    self.io.try_io(Interest::READABLE, |mut pipe| pipe.read_vectored(bufs))
  }

  /// Reads into the free space of `buf`.
  pub fn try_read_buf<B: BufMut>(&self, buf: &mut B) -> Result<usize> {
    self.io.try_io(Interest::READABLE, |mut pipe| read_into(buf, |buf| pipe.read(buf)))
  }
}

impl AsyncRead for Receiver {
  fn poll_read(self: Pin<&mut Self>, cx: &mut Context<'_>, buf: &mut ReadBuf<'_>) -> Poll<Result<()>> {
    self.io.poll(cx, POLLER, IoMethod::Read, |mut pipe, _| read_into(buf, |buf| pipe.read(buf)).map(|_| ()))
  }
}
