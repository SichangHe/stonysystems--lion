//! Async reads and writes for what can only block: each runs as a blocking closure, one at a
//! time, on a buffer that goes there and back.
#![cfg_attr(verus_keep_ghost, verus::trusted)]

use lion_executor::{spawn_blocking, JoinHandle};
use std::future::Future;
use std::io::{Error, ErrorKind, Read, Result};
use std::sync::Arc;
use std::task::{ready, Context, Poll};
use tokio::io::ReadBuf;

/// As Tokio's.
pub(crate) const MAX_BUFFER: usize = 2 * 1024 * 1024;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Operation {
  Read,
  Write,
  Seek,
}

#[derive(Debug)]
pub(crate) struct Blocking<T> {
  inner: Arc<T>,
  /// What was read. Used up to `n_used`.
  buffer: Vec<u8>,
  n_used: usize,
  /// Of one read or write.
  pub(crate) max_buffer: usize,
  /// Where the last seek ended.
  pub(crate) position: u64,
  running: Option<(Operation, JoinHandle<(Vec<u8>, Result<u64>)>)>,
  /// Of a write whose caller has gone on. Given to the next write or flush.
  write_error: Option<Error>,
}

impl<T: Send + Sync + 'static> Blocking<T> {
  pub(crate) fn new(inner: Arc<T>) -> Self {
    Blocking { inner, buffer: Vec::new(), n_used: 0, max_buffer: MAX_BUFFER, position: 0, running: None, write_error: None }
  }

  /// How many bytes were read that nobody took yet: so far the file's own position is ahead.
  pub(crate) fn n_unread(&self) -> usize {
    self.buffer.len() - self.n_used
  }

  /// To be called when nothing runs. `f` must leave in the buffer only what was read.
  pub(crate) fn start(
    &mut self,
    operation: Operation,
    f: impl FnOnce(&T, &mut Vec<u8>) -> Result<u64> + Send + 'static,
  ) {
    let (inner, mut buffer) = (self.inner.clone(), std::mem::take(&mut self.buffer));
    self.n_used = 0;
    let task = spawn_blocking(move || {
      let result = f(&inner, &mut buffer);
      // Before the result: then the caller may be the only owner.
      drop(inner);
      (buffer, result)
    });
    self.running = Some((operation, task));
  }

  /// Waits for what runs. Gives its result, but keeps a write's error.
  pub(crate) fn poll_done(&mut self, cx: &mut Context<'_>) -> Poll<Option<(Operation, Result<u64>)>> {
    let Some((operation, task)) = &mut self.running else {
      return Poll::Ready(None);
    };
    let operation = *operation;
    let (buffer, result) = ready!(std::pin::Pin::new(task).poll(cx))
      .unwrap_or_else(|e| (Vec::new(), Err(Error::other(e))));
    self.running = None;
    self.buffer = buffer;
    match (operation, result) {
      (Operation::Write, Err(e)) => {
        self.write_error = Some(e);
        Poll::Ready(None)
      }
      done => {
        if let (Operation::Seek, Ok(position)) = &done {
          self.position = *position;
        }
        Poll::Ready(Some(done))
      }
    }
  }

  /// Until nothing runs.
  pub(crate) async fn finish(&mut self) {
    std::future::poll_fn(|cx| self.poll_done(cx)).await;
  }

  pub(crate) fn is_running(&self) -> bool {
    self.running.is_some()
  }

  pub(crate) fn poll_read(&mut self, cx: &mut Context<'_>, buf: &mut ReadBuf<'_>) -> Poll<Result<()>>
  where
    for<'a> &'a T: Read,
  {
    if buf.remaining() == 0 {
      return Poll::Ready(Ok(()));
    }
    loop {
      if self.n_unread() > 0 {
        let n = buf.remaining().min(self.n_unread());
        buf.put_slice(&self.buffer[self.n_used..][..n]);
        self.n_used += n;
        return Poll::Ready(Ok(()));
      }
      match ready!(self.poll_done(cx)) {
        Some((Operation::Read, Ok(0))) => return Poll::Ready(Ok(())),
        Some((Operation::Read, Err(e))) => return Poll::Ready(Err(e)),
        Some(_) => {}
        None => {
          let len = buf.remaining().min(self.max_buffer);
          self.start(Operation::Read, move |mut inner, buffer| {
            buffer.resize(len, 0);
            let result = loop {
              match inner.read(buffer) {
                Err(e) if e.kind() == ErrorKind::Interrupted => {}
                result => break result,
              }
            };
            buffer.truncate(*result.as_ref().unwrap_or(&0));
            result.map(|n| n as u64)
          });
        }
      }
    }
  }

  /// Copies `data` and writes it with `write`, for which this does not wait.
  pub(crate) fn poll_write(
    &mut self,
    cx: &mut Context<'_>,
    data: &[u8],
    write: impl FnOnce(&T, &[u8]) -> Result<()> + Send + 'static,
  ) -> Poll<Result<usize>> {
    while ready!(self.poll_done(cx)).is_some() {}
    if let Some(e) = self.write_error.take() {
      return Poll::Ready(Err(e));
    }
    let n = data.len().min(self.max_buffer);
    self.buffer.clear();
    self.buffer.extend_from_slice(&data[..n]);
    self.start(Operation::Write, move |inner, buffer| {
      let result = write(inner, buffer);
      buffer.clear();
      result.map(|()| n as u64)
    });
    Poll::Ready(Ok(n))
  }

  pub(crate) fn poll_flush(&mut self, cx: &mut Context<'_>) -> Poll<Result<()>> {
    while ready!(self.poll_done(cx)).is_some() {}
    Poll::Ready(self.write_error.take().map_or(Ok(()), Err))
  }
}
