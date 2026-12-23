//! What UDP and Unix datagram sockets share.
#![cfg_attr(verus_keep_ghost, verus::trusted)]

macro_rules! datagram_methods {
  ($Socket:ident, $System:ty, $Addr:ty) => {
    impl $Socket {
      pub fn peer_addr(&self) -> Result<$Addr> {
        self.io.source().peer_addr()
      }

      /// Of all that call a `poll_recv*` method, only the last task is woken.
      pub fn poll_recv_ready(&self, cx: &mut Context<'_>) -> Poll<Result<()>> {
        self.io.poll_ready(cx, POLLER, IoMethod::Read)
      }

      /// Of all that call a `poll_send*` method, only the last task is woken.
      pub fn poll_send_ready(&self, cx: &mut Context<'_>) -> Poll<Result<()>> {
        self.io.poll_ready(cx, POLLER, IoMethod::Write)
      }

      /// To the address that `connect` set.
      pub async fn send(&self, buf: &[u8]) -> Result<usize> {
        self.io.run(IoMethod::Write, |socket| socket.send(buf)).await
      }

      pub fn poll_send(&self, cx: &mut Context<'_>, buf: &[u8]) -> Poll<Result<usize>> {
        self.io.poll(cx, POLLER, IoMethod::Write, |socket, _| socket.send(buf))
      }

      pub fn try_send(&self, buf: &[u8]) -> Result<usize> {
        self.io.try_io(Interest::WRITABLE, |socket| socket.send(buf))
      }

      pub async fn recv(&self, buf: &mut [u8]) -> Result<usize> {
        self.io.run(IoMethod::Read, |socket| socket.recv(buf)).await
      }

      pub fn poll_recv(&self, cx: &mut Context<'_>, buf: &mut ReadBuf<'_>) -> Poll<Result<()>> {
        self.io.poll(cx, POLLER, IoMethod::Read, |socket, _| {
          let n = socket.recv(buf.initialize_unfilled())?;
          buf.advance(n);
          Ok(())
        })
      }

      pub fn try_recv(&self, buf: &mut [u8]) -> Result<usize> {
        self.io.try_io(Interest::READABLE, |socket| socket.recv(buf))
      }

      pub async fn recv_from(&self, buf: &mut [u8]) -> Result<(usize, $Addr)> {
        self.io.run(IoMethod::Read, |socket| socket.recv_from(buf)).await
      }

      pub fn poll_recv_from(&self, cx: &mut Context<'_>, buf: &mut ReadBuf<'_>) -> Poll<Result<$Addr>> {
        self.io.poll(cx, POLLER, IoMethod::Read, |socket, _| {
          let (n, addr) = socket.recv_from(buf.initialize_unfilled())?;
          buf.advance(n);
          Ok(addr)
        })
      }

      pub fn try_recv_from(&self, buf: &mut [u8]) -> Result<(usize, $Addr)> {
        self.io.try_io(Interest::READABLE, |socket| socket.recv_from(buf))
      }

      /// Receives into the free space of `buf`, as the other `*_buf` methods.
      pub async fn recv_buf<B: BufMut>(&self, buf: &mut B) -> Result<usize> {
        self.io.run(IoMethod::Read, |socket| read_into(buf, |buf| socket.recv(buf))).await
      }

      pub fn try_recv_buf<B: BufMut>(&self, buf: &mut B) -> Result<usize> {
        self.io.try_io(Interest::READABLE, |socket| read_into(buf, |buf| socket.recv(buf)))
      }

      pub async fn recv_buf_from<B: BufMut>(&self, buf: &mut B) -> Result<(usize, $Addr)> {
        self.io.run(IoMethod::Read, |socket| Self::recv_into(socket, buf)).await
      }

      pub fn try_recv_buf_from<B: BufMut>(&self, buf: &mut B) -> Result<(usize, $Addr)> {
        self.io.try_io(Interest::READABLE, |socket| Self::recv_into(socket, buf))
      }

      fn recv_into<B: BufMut>(socket: &$System, buf: &mut B) -> Result<(usize, $Addr)> {
        let mut from = None;
        let n = read_into(buf, |buf| {
          let (n, addr) = socket.recv_from(buf)?;
          from = Some(addr);
          Ok(n)
        })?;
        Ok((n, from.expect("it was received")))
      }
    }
  };
}
pub(crate) use datagram_methods;
