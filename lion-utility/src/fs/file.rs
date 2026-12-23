#![cfg_attr(verus_keep_ghost, verus::trusted)]

use crate::io::blocking::{Blocking, Operation};
use lion_executor::spawn_blocking;
use std::fs::{FileTimes, Metadata, Permissions};
use std::future::poll_fn;
use std::io::{Error, ErrorKind, Result, Seek, SeekFrom, Write};
use std::os::fd::{AsFd, AsRawFd, BorrowedFd, RawFd};
use std::os::unix::fs::OpenOptionsExt;
use std::path::Path;
use std::pin::Pin;
use std::sync::Arc;
use std::task::{ready, Context, Poll};
use tokio::io::{AsyncRead, AsyncSeek, AsyncWrite, ReadBuf};

/// A write goes on after it said that it is done, also if this is dropped. `flush` waits for it
/// and gives its error.
#[derive(Debug)]
pub struct File {
  io: Blocking<std::fs::File>,
}

impl File {
  pub async fn open(path: impl AsRef<Path>) -> Result<File> {
    Self::options().read(true).open(path).await
  }

  /// Also empties the file.
  pub async fn create(path: impl AsRef<Path>) -> Result<File> {
    Self::options().write(true).create(true).truncate(true).open(path).await
  }

  pub async fn create_new(path: impl AsRef<Path>) -> Result<File> {
    Self::options().read(true).write(true).create_new(true).open(path).await
  }

  pub fn options() -> OpenOptions {
    OpenOptions::new()
  }

  pub fn from_std(file: std::fs::File) -> File {
    File { io: Blocking::new(file) }
  }

  /// Runs `f` once all that ran is done.
  async fn run<R: Send + 'static>(
    &mut self,
    f: impl FnOnce(&std::fs::File) -> Result<R> + Send + 'static,
  ) -> Result<R> {
    self.io.finish().await;
    self.run_now(f).await
  }

  async fn run_now<R: Send + 'static>(
    &self,
    f: impl FnOnce(&std::fs::File) -> Result<R> + Send + 'static,
  ) -> Result<R> {
    let file = self.io.inner.clone();
    spawn_blocking(move || f(&file)).await?
  }

  pub async fn sync_all(&mut self) -> Result<()> {
    self.run(|file| file.sync_all()).await
  }

  pub async fn sync_data(&mut self) -> Result<()> {
    self.run(|file| file.sync_data()).await
  }

  /// Forgets what a cancelled read has read, and goes back to where that began.
  pub async fn set_len(&mut self, size: u64) -> Result<()> {
    self.io.finish().await;
    let (n_unread, position) = (self.io.n_unread() as i64, self.io.position);
    self.io.start(Operation::Seek, move |mut file, buffer| {
      buffer.clear();
      if n_unread > 0 {
        file.seek(SeekFrom::Current(-n_unread))?;
      }
      file.set_len(size).map(|()| position)
    });
    match poll_fn(|cx| self.io.poll_done(cx)).await {
      Some((_, result)) => result.map(|_| ()),
      None => Ok(()),
    }
  }

  pub async fn metadata(&self) -> Result<Metadata> {
    self.run_now(|file| file.metadata()).await
  }

  pub async fn set_permissions(&self, permissions: Permissions) -> Result<()> {
    self.run_now(move |file| file.set_permissions(permissions)).await
  }

  /// After what was written before.
  pub async fn set_times(&mut self, times: FileTimes) -> Result<()> {
    self.run(move |file| file.set_times(times)).await
  }

  /// Both share one position in the file.
  pub async fn try_clone(&self) -> Result<File> {
    self.run_now(|file| file.try_clone()).await.map(File::from_std)
  }

  pub async fn into_std(mut self) -> std::fs::File {
    self.io.finish().await;
    self.try_into_std().expect("nothing uses the file")
  }

  /// Fails while something runs.
  pub fn try_into_std(self) -> std::result::Result<std::fs::File, File> {
    if self.io.is_running() {
      return Err(self);
    }
    let File { mut io } = self;
    match Arc::try_unwrap(io.inner) {
      Ok(file) => Ok(file),
      Err(inner) => {
        io.inner = inner;
        Err(File { io })
      }
    }
  }
}

impl AsyncRead for File {
  fn poll_read(self: Pin<&mut Self>, cx: &mut Context<'_>, buf: &mut ReadBuf<'_>) -> Poll<Result<()>> {
    self.get_mut().io.poll_read(cx, buf)
  }
}

impl AsyncWrite for File {
  fn poll_write(self: Pin<&mut Self>, cx: &mut Context<'_>, data: &[u8]) -> Poll<Result<usize>> {
    let io = &mut self.get_mut().io;
    while ready!(io.poll_done(cx)).is_some() {}
    let n_unread = io.n_unread() as i64;
    io.poll_write(cx, data, move |mut file, data| {
      if n_unread > 0 {
        file.seek(SeekFrom::Current(-n_unread))?;
      }
      file.write_all(data)
    })
  }

  fn poll_flush(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Result<()>> {
    self.get_mut().io.poll_flush(cx)
  }

  fn poll_shutdown(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Result<()>> {
    self.poll_flush(cx)
  }
}

impl AsyncSeek for File {
  fn start_seek(self: Pin<&mut Self>, mut position: SeekFrom) -> Result<()> {
    let io = &mut self.get_mut().io;
    if io.is_running() {
      return Err(Error::new(ErrorKind::Other, "other file operation is pending, call poll_complete before start_seek"));
    }
    if let SeekFrom::Current(offset) = &mut position {
      *offset -= io.n_unread() as i64;
    }
    io.start(Operation::Seek, move |mut file, buffer| {
      buffer.clear();
      file.seek(position)
    });
    Ok(())
  }

  fn poll_complete(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Result<u64>> {
    let this = self.get_mut();
    while let Some((operation, result)) = ready!(this.io.poll_done(cx)) {
      if operation == Operation::Seek {
        result?;
      }
    }
    Poll::Ready(Ok(this.io.position))
  }
}

impl From<std::fs::File> for File {
  fn from(file: std::fs::File) -> Self {
    Self::from_std(file)
  }
}

impl AsRawFd for File {
  fn as_raw_fd(&self) -> RawFd {
    self.io.inner.as_raw_fd()
  }
}

impl AsFd for File {
  fn as_fd(&self) -> BorrowedFd<'_> {
    self.io.inner.as_fd()
  }
}

#[derive(Clone, Debug)]
pub struct OpenOptions(std::fs::OpenOptions);

macro_rules! options {
  ($($option:ident: $T:ty),*) => {
    impl OpenOptions {$(
      pub fn $option(&mut self, value: $T) -> &mut Self {
        self.0.$option(value);
        self
      }
    )*}
  };
}

options!(read: bool, write: bool, append: bool, truncate: bool, create: bool, create_new: bool, mode: u32, custom_flags: i32);

impl OpenOptions {
  pub fn new() -> Self {
    OpenOptions(std::fs::OpenOptions::new())
  }

  pub async fn open(&self, path: impl AsRef<Path>) -> Result<File> {
    let (options, path) = (self.0.clone(), path.as_ref().to_owned());
    spawn_blocking(move || options.open(path)).await?.map(File::from_std)
  }
}

impl Default for OpenOptions {
  fn default() -> Self {
    Self::new()
  }
}

impl From<std::fs::OpenOptions> for OpenOptions {
  fn from(options: std::fs::OpenOptions) -> Self {
    OpenOptions(options)
  }
}
