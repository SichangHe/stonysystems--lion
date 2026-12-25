//! What TCP and Unix streams share.
#![cfg_attr(verus_keep_ghost, verus::trusted)]

/// The two halves came from different streams. Gives them back.
#[derive(Debug)]
pub struct ReuniteError<R, W>(pub R, pub W);

impl<R, W> std::fmt::Display for ReuniteError<R, W> {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    f.write_str("tried to reunite halves that are not from the same socket")
  }
}

impl<R: std::fmt::Debug, W: std::fmt::Debug> std::error::Error for ReuniteError<R, W> {}

/// The OS gave or took less than it was asked for, of itself. It also stops just below 2 GiB (`MAX_RW_COUNT` in Linux).
pub(crate) fn is_short(n: usize, len: usize) -> bool {
  0 < n && n < len && n < 1 << 30
}

/// `$self.$stream` is the stream.
macro_rules! impl_read {
  ($T:ty, $self:ident => $stream:expr) => {
    impl AsyncRead for $T {
      fn poll_read(self: Pin<&mut Self>, cx: &mut Context<'_>, buf: &mut ReadBuf<'_>) -> Poll<Result<()>> {
        let $self = self.get_mut();
        $stream.poll_read_in(cx, buf)
      }
    }
  };
}
pub(crate) use impl_read;

macro_rules! impl_write {
  ($T:ty, $self:ident => $stream:expr) => {
    impl AsyncWrite for $T {
      fn poll_write(self: Pin<&mut Self>, cx: &mut Context<'_>, buf: &[u8]) -> Poll<Result<usize>> {
        let $self = self.get_mut();
        $stream.poll_write_with(cx, buf.len(), |mut socket| socket.write(buf))
      }

      fn poll_write_vectored(
        self: Pin<&mut Self>,
        cx: &mut Context<'_>,
        bufs: &[IoSlice<'_>],
      ) -> Poll<Result<usize>> {
        let $self = self.get_mut();
        let len = bufs.iter().map(|b| b.len()).sum();
        $stream.poll_write_with(cx, len, |mut socket| socket.write_vectored(bufs))
      }

      /// `poll_write_vectored` works all the same. With `true`, hyper no longer copies small
      /// bodies behind their headers. `false` alone made axum on 4 cores send 13% more files of
      /// 4 KiB, and 3% fewer of 64 KiB.
      fn is_write_vectored(&self) -> bool {
        false
      }

      fn poll_flush(self: Pin<&mut Self>, _cx: &mut Context<'_>) -> Poll<Result<()>> {
        Poll::Ready(Ok(()))
      }

      fn poll_shutdown(self: Pin<&mut Self>, _cx: &mut Context<'_>) -> Poll<Result<()>> {
        let $self = self.get_mut();
        Poll::Ready($stream.shutdown_write())
      }
    }
  };
}
pub(crate) use impl_write;

macro_rules! stream_methods {
  ($Stream:ident, $System:ty, $Addr:ty) => {
    impl $Stream {
      /// Waits until the connection that `socket` started is there or failed.
      pub(crate) async fn connected(socket: $System) -> Result<Self> {
        let stream = Self::from_system(socket)?;
        let connected = |socket: &$System| match socket.take_error()? {
          Some(e) => Err(e),
          None => match socket.peer_addr() {
            // The socket stays marked as writable: no event may come before it is full.
            Ok(_) => Ok(()),
            Err(e) if e.kind() == ErrorKind::NotConnected => Err(ErrorKind::WouldBlock.into()),
            Err(e) => Err(e),
          },
        };
        stream.io.run(IoMethod::Write, connected).await?;
        Ok(stream)
      }

      pub fn peer_addr(&self) -> Result<$Addr> {
        self.io.source().peer_addr()
      }

      /// Of all that call this or `poll_read`, only the last task is woken.
      pub fn poll_read_ready(&self, cx: &mut Context<'_>) -> Poll<Result<()>> {
        self.io.poll_ready(cx, POLLER, IoMethod::Read)
      }

      /// Of all that call this or `poll_write`, only the last task is woken.
      pub fn poll_write_ready(&self, cx: &mut Context<'_>) -> Poll<Result<()>> {
        self.io.poll_ready(cx, POLLER, IoMethod::Write)
      }

      pub fn try_read(&self, buf: &mut [u8]) -> Result<usize> {
        self.io.try_io(Interest::READABLE, |mut socket| socket.read(buf))
      }

      pub fn try_read_vectored(&self, bufs: &mut [IoSliceMut<'_>]) -> Result<usize> {
        self.io.try_io(Interest::READABLE, |mut socket| socket.read_vectored(bufs))
      }

      /// Reads into the free space of `buf`.
      pub fn try_read_buf<B: BufMut>(&self, buf: &mut B) -> Result<usize> {
        self.io.try_io(Interest::READABLE, |mut socket| read_into(buf, |buf| socket.read(buf)))
      }

      pub fn try_write(&self, buf: &[u8]) -> Result<usize> {
        self.io.try_io(Interest::WRITABLE, |mut socket| socket.write(buf))
      }

      pub fn try_write_vectored(&self, bufs: &[IoSlice<'_>]) -> Result<usize> {
        self.io.try_io(Interest::WRITABLE, |mut socket| socket.write_vectored(bufs))
      }

      fn poll_read_in(&self, cx: &mut Context<'_>, buf: &mut ReadBuf<'_>) -> Poll<Result<()>> {
        self.io.poll(cx, POLLER, IoMethod::Read, |mut socket, seen| {
          let len = buf.remaining();
          let n = read_into(buf, |buf| socket.read(buf))?;
          if let Some(seen) = seen.filter(|seen| crate::net::stream::is_short(n, len) && !seen.may_stop_early()) {
            // There is no more, so the next read need not find that out.
            crate::net::io::clear(IoMethod::Read, seen);
          }
          Ok(())
        })
      }

      fn poll_write_with(
        &self,
        cx: &mut Context<'_>,
        len: usize,
        mut write: impl FnMut(&$System) -> Result<usize>,
      ) -> Poll<Result<usize>> {
        self.io.poll(cx, POLLER, IoMethod::Write, |socket, seen| {
          let n = write(socket)?;
          if let Some(seen) = seen.filter(|_| crate::net::stream::is_short(n, len)) {
            crate::net::io::clear(IoMethod::Write, seen);
          }
          Ok(n)
        })
      }

      fn shutdown_write(&self) -> Result<()> {
        match self.io.source().shutdown(std::net::Shutdown::Write) {
          Err(e) if e.kind() == ErrorKind::NotConnected => Ok(()),
          result => result,
        }
      }

      pub fn split(&mut self) -> (ReadHalf<'_>, WriteHalf<'_>) {
        (ReadHalf(self), WriteHalf(self))
      }

      /// The halves may go to different tasks.
      pub fn into_split(self) -> (OwnedReadHalf, OwnedWriteHalf) {
        let stream = Arc::new(self);
        (OwnedReadHalf { stream: stream.clone() }, OwnedWriteHalf { stream, shutdown_on_drop: true })
      }
    }

    #[derive(Debug)]
    pub struct ReadHalf<'a>(&'a $Stream);

    #[derive(Debug)]
    pub struct WriteHalf<'a>(&'a $Stream);

    #[derive(Debug)]
    pub struct OwnedReadHalf {
      stream: Arc<$Stream>,
    }

    /// Dropping it shuts down the writing side, so that the other end reads the end.
    #[derive(Debug)]
    pub struct OwnedWriteHalf {
      stream: Arc<$Stream>,
      shutdown_on_drop: bool,
    }

    impl Drop for OwnedWriteHalf {
      fn drop(&mut self) {
        if self.shutdown_on_drop {
          let _ = self.stream.shutdown_write();
        }
      }
    }

    impl OwnedReadHalf {
      pub fn reunite(
        self,
        other: OwnedWriteHalf,
      ) -> std::result::Result<$Stream, ReuniteError<OwnedReadHalf, OwnedWriteHalf>> {
        if !Arc::ptr_eq(&self.stream, &other.stream) {
          return Err(ReuniteError(self, other));
        }
        other.forget();
        Ok(Arc::try_unwrap(self.stream).expect("a stream has two halves"))
      }
    }

    impl OwnedWriteHalf {
      /// Drops it without shutting down the writing side.
      pub fn forget(mut self) {
        self.shutdown_on_drop = false;
      }

      pub fn reunite(
        self,
        other: OwnedReadHalf,
      ) -> std::result::Result<$Stream, ReuniteError<OwnedWriteHalf, OwnedReadHalf>> {
        other.reunite(self).map_err(|ReuniteError(read, write)| ReuniteError(write, read))
      }
    }

    impl AsRef<$Stream> for ReadHalf<'_> {
      fn as_ref(&self) -> &$Stream {
        self.0
      }
    }

    impl AsRef<$Stream> for WriteHalf<'_> {
      fn as_ref(&self) -> &$Stream {
        self.0
      }
    }

    impl AsRef<$Stream> for OwnedReadHalf {
      fn as_ref(&self) -> &$Stream {
        &self.stream
      }
    }

    impl AsRef<$Stream> for OwnedWriteHalf {
      fn as_ref(&self) -> &$Stream {
        &self.stream
      }
    }

    impl_read!($Stream, this => this);
    impl_read!(ReadHalf<'_>, this => this.0);
    impl_read!(OwnedReadHalf, this => this.stream);
    impl_write!($Stream, this => this);
    impl_write!(WriteHalf<'_>, this => this.0);
    impl_write!(OwnedWriteHalf, this => this.stream);
    half_methods!(read ReadHalf<'_>, $Addr);
    half_methods!(read OwnedReadHalf, $Addr);
    half_methods!(write WriteHalf<'_>, $Addr);
    half_methods!(write OwnedWriteHalf, $Addr);
  };
}
pub(crate) use stream_methods;

macro_rules! half_methods {
  (read $Half:ty, $Addr:ty) => {
    half_methods!(any $Half, $Addr);
    impl $Half {
      pub async fn readable(&self) -> Result<()> {
        self.as_ref().readable().await
      }

      pub fn try_read(&self, buf: &mut [u8]) -> Result<usize> {
        self.as_ref().try_read(buf)
      }

      pub fn try_read_buf<B: BufMut>(&self, buf: &mut B) -> Result<usize> {
        self.as_ref().try_read_buf(buf)
      }
    }
  };
  (write $Half:ty, $Addr:ty) => {
    half_methods!(any $Half, $Addr);
    impl $Half {
      pub async fn writable(&self) -> Result<()> {
        self.as_ref().writable().await
      }

      pub fn try_write(&self, buf: &[u8]) -> Result<usize> {
        self.as_ref().try_write(buf)
      }
    }
  };
  (any $Half:ty, $Addr:ty) => {
    impl $Half {
      pub async fn ready(&self, interest: Interest) -> Result<Ready> {
        self.as_ref().ready(interest).await
      }

      pub fn local_addr(&self) -> Result<$Addr> {
        self.as_ref().local_addr()
      }

      pub fn peer_addr(&self) -> Result<$Addr> {
        self.as_ref().peer_addr()
      }
    }
  };
}
pub(crate) use half_methods;

#[cfg(test)]
mod tests {
  /// Reading as much takes too long for a test: the numbers are those that Linux gives with pages of 4 and 64 KiB.
  #[test]
  fn the_limit_of_a_call_is_not_the_end_of_the_data() {
    let len = 1 << 31;
    for limit in [i32::MAX as usize & !0xfff, i32::MAX as usize & !0xffff] {
      assert!(!super::is_short(limit, len));
    }
    assert!(super::is_short(1, 2));
    assert!(!super::is_short(2, 2));
    assert!(!super::is_short(0, 2));
  }
}
