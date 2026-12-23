#![cfg_attr(verus_keep_ghost, verus::trusted)]

use crate::io::blocking::{Blocking, Operation, MAX_BUFFER};
use crate::sync::Mutex;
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
use std::time::SystemTime;
use tokio::io::{AsyncRead, AsyncSeek, AsyncWrite, ReadBuf};

/// A write goes on after it said that it is done, also if this is dropped. `flush` waits for it
/// and gives its error.
#[derive(Debug)]
pub struct File {
  inner: Arc<std::fs::File>,
  /// Locked so that methods with `&self` can wait for what runs.
  io: Mutex<Blocking<std::fs::File>>,
  /// As in `io`, to look at without its lock.
  max_buf_size: usize,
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
    let inner = Arc::new(file);
    File { io: Mutex::new(Blocking::new(inner.clone())), inner, max_buf_size: MAX_BUFFER }
  }

  /// Runs `f` once all that ran is done.
  async fn run<R: Send + 'static>(
    &self,
    f: impl FnOnce(&std::fs::File) -> Result<R> + Send + 'static,
  ) -> Result<R> {
    self.io.lock().await.finish().await;
    let file = self.inner.clone();
    spawn_blocking(move || f(&file)).await?
  }

  pub async fn sync_all(&self) -> Result<()> {
    self.run(|file| file.sync_all()).await
  }

  pub async fn sync_data(&self) -> Result<()> {
    self.run(|file| file.sync_data()).await
  }

  /// Forgets what a cancelled read has read, and goes back to where that began.
  pub async fn set_len(&self, size: u64) -> Result<()> {
    let mut io = self.io.lock().await;
    io.finish().await;
    let (n_unread, position) = (io.n_unread() as i64, io.position);
    io.start(Operation::Seek, move |mut file, buffer| {
      buffer.clear();
      if n_unread > 0 {
        file.seek(SeekFrom::Current(-n_unread))?;
      }
      file.set_len(size).map(|()| position)
    });
    match poll_fn(|cx| io.poll_done(cx)).await {
      Some((_, result)) => result.map(|_| ()),
      None => Ok(()),
    }
  }

  pub async fn metadata(&self) -> Result<Metadata> {
    self.run(|file| file.metadata()).await
  }

  pub async fn set_permissions(&self, permissions: Permissions) -> Result<()> {
    self.run(move |file| file.set_permissions(permissions)).await
  }

  pub async fn set_times(&self, times: FileTimes) -> Result<()> {
    self.run(move |file| file.set_times(times)).await
  }

  pub async fn set_modified(&self, time: SystemTime) -> Result<()> {
    self.set_times(FileTimes::new().set_modified(time)).await
  }

  /// How much one read or write may do at once. Panics if it is 0.
  #[track_caller]
  pub fn set_max_buf_size(&mut self, max_buf_size: usize) {
    assert!(max_buf_size > 0, "`max_buf_size` must be greater than 0");
    self.max_buf_size = max_buf_size;
    self.io.get_mut().max_buffer = max_buf_size;
  }

  pub fn max_buf_size(&self) -> usize {
    self.max_buf_size
  }

  /// Both share one position in the file.
  pub async fn try_clone(&self) -> Result<File> {
    let mut file = File::from_std(self.run(|file| file.try_clone()).await?);
    file.set_max_buf_size(self.max_buf_size);
    Ok(file)
  }

  pub async fn into_std(mut self) -> std::fs::File {
    self.io.get_mut().finish().await;
    self.try_into_std().expect("nothing uses the file")
  }

  /// Fails while something runs.
  pub fn try_into_std(mut self) -> std::result::Result<std::fs::File, File> {
    // `io` has one. A method that was cancelled may still use another.
    if self.io.get_mut().is_running() || Arc::strong_count(&self.inner) > 2 {
      return Err(self);
    }
    let File { inner, io, .. } = self;
    drop(io);
    Ok(Arc::try_unwrap(inner).expect("nothing else has it"))
  }
}

impl std::panic::UnwindSafe for File {}
impl std::panic::RefUnwindSafe for File {}

impl AsyncRead for File {
  fn poll_read(self: Pin<&mut Self>, cx: &mut Context<'_>, buf: &mut ReadBuf<'_>) -> Poll<Result<()>> {
    self.get_mut().io.get_mut().poll_read(cx, buf)
  }
}

impl AsyncWrite for File {
  fn poll_write(self: Pin<&mut Self>, cx: &mut Context<'_>, data: &[u8]) -> Poll<Result<usize>> {
    let io = self.get_mut().io.get_mut();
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
    self.get_mut().io.get_mut().poll_flush(cx)
  }

  fn poll_shutdown(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Result<()>> {
    self.poll_flush(cx)
  }
}

impl AsyncSeek for File {
  fn start_seek(self: Pin<&mut Self>, mut position: SeekFrom) -> Result<()> {
    let io = self.get_mut().io.get_mut();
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
    let io = self.get_mut().io.get_mut();
    while let Some((operation, result)) = ready!(io.poll_done(cx)) {
      if operation == Operation::Seek {
        result?;
      }
    }
    Poll::Ready(Ok(io.position))
  }
}

impl From<std::fs::File> for File {
  fn from(file: std::fs::File) -> Self {
    Self::from_std(file)
  }
}

impl AsRawFd for File {
  fn as_raw_fd(&self) -> RawFd {
    self.inner.as_raw_fd()
  }
}

impl AsFd for File {
  fn as_fd(&self) -> BorrowedFd<'_> {
    self.inner.as_fd()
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
