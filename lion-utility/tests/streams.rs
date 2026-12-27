
use lion_executor::{spawn, Runtime};
use lion_utility::net::{TcpListener, TcpSocket, TcpStream, UdpSocket};
use lion_utility::time::{timeout, Duration};
use std::future::Future;
use std::io::{ErrorKind, IoSlice, Write};
use tokio::io::{AsyncRead, AsyncReadExt, AsyncWrite, AsyncWriteExt, Interest};

const SHORT: Duration = Duration::from_millis(5);

fn run(test: impl Future<Output = ()>) {
  let bound = Duration::from_secs(20);
  Runtime::new().unwrap().block_on(timeout(bound, test)).expect("the test hangs");
}

async fn tcp_pair() -> (TcpStream, TcpStream) {
  let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
  let a = TcpStream::connect(listener.local_addr().unwrap()).await.unwrap();
  (a, listener.accept().await.unwrap().0)
}

/// An empty directory, removed at the end.
struct Dir(std::path::PathBuf);

impl Dir {
  fn new(name: &str) -> Self {
    let dir = std::env::temp_dir().join(format!("lion-{name}-{}", std::process::id()));
    std::fs::create_dir(&dir).unwrap();
    Dir(dir)
  }
}

impl Drop for Dir {
  fn drop(&mut self) {
    let _ = std::fs::remove_dir_all(&self.0);
  }
}

/// More than the buffers of a socket hold, both ways at once, from halves in different tasks.
async fn echoes<R, W>(read: R, mut write: W, mut peer: impl AsyncRead + AsyncWrite + Unpin + Send + 'static)
where
  R: AsyncRead + Unpin + Send + 'static,
  W: AsyncWrite + Unpin + Send + 'static,
{
  const N: usize = if cfg!(miri) { 30_000 } else { 3_000_000 };
  let echo = spawn(async move {
    let mut buf = vec![0; 100_000];
    loop {
      match peer.read(&mut buf).await.unwrap() {
        0 => return peer.shutdown().await.unwrap(),
        n => peer.write_all(&buf[..n]).await.unwrap(),
      }
    }
  });
  let data: Vec<u8> = (0..N).map(|i| (i / 7) as u8).collect();
  let expected = data.clone();
  let writer = spawn(async move {
    let (a, b) = data.split_at(N / 3);
    let n = write.write_vectored(&[IoSlice::new(a), IoSlice::new(b)]).await.unwrap();
    write.write_all(&data[n..]).await.unwrap();
    // Dropping `write` ends the stream.
  });
  let mut read = read;
  let mut got = Vec::new();
  read.read_to_end(&mut got).await.unwrap();
  assert!(got == expected);
  writer.await.unwrap();
  echo.await.unwrap();
}

/// Though `is_write_vectored` says `false`.
#[test]
fn a_vectored_write_sends_all_buffers_at_once() {
  run(async {
    let (mut a, mut b) = tcp_pair().await;
    assert!(!a.is_write_vectored());
    assert_eq!(a.write_vectored(&[IoSlice::new(b"one"), IoSlice::new(b"two")]).await.unwrap(), 6);
    let mut buf = [0; 6];
    b.read_exact(&mut buf).await.unwrap();
    assert_eq!(&buf, b"onetwo");
  });
}

#[test]
fn halves_run_in_different_tasks() {
  run(async {
    let (a, b) = tcp_pair().await;
    let (read, write) = a.into_split();
    echoes(read, write, b).await;
  });
}

#[test]
fn halves_can_be_reunited() {
  run(async {
    let (a, mut b) = tcp_pair().await;
    let (read, write) = a.into_split();
    let (other, _keep) = tcp_pair().await.0.into_split();
    let (_, write) = { let e = write.reunite(other).unwrap_err(); (e.1, e.0) };
    let mut a = read.reunite(write).unwrap();
    // The writing side was not shut down.
    a.write_all(b"x").await.unwrap();
    assert_eq!(b.read_u8().await.unwrap(), b'x');
    let (mut read, mut write) = a.split();
    write.write_all(b"y").await.unwrap();
    b.write_all(b"z").await.unwrap();
    assert_eq!((read.read_u8().await.unwrap(), b.read_u8().await.unwrap()), (b'z', b'y'));
  });
}

#[test]
fn readiness_and_attempts() {
  run(async {
    let (a, mut b) = tcp_pair().await;
    let mut buf = [0; 8];
    assert_eq!(a.try_read(&mut buf).unwrap_err().kind(), ErrorKind::WouldBlock);
    assert!(timeout(SHORT, a.readable()).await.is_err());
    assert!(a.ready(Interest::READABLE | Interest::WRITABLE).await.unwrap().is_writable());
    b.write_all(b"abc").await.unwrap();
    // Two tasks wait, and neither takes the readiness.
    let (first, second) = tokio::join!(a.readable(), a.readable());
    first.and(second).unwrap();
    assert_eq!(a.peek(&mut buf).await.unwrap(), 3);
    assert_eq!(a.try_read(&mut buf).unwrap(), 3);
    assert_eq!(a.try_read(&mut buf).unwrap_err().kind(), ErrorKind::WouldBlock);
    let mut n_written = 0;
    while a.try_write(&[0; 100_000]).map(|n| n_written += n).is_ok() {}
    assert!(timeout(SHORT, a.writable()).await.is_err());
    b.read_exact(&mut vec![0; n_written]).await.unwrap();
    a.writable().await.unwrap();
    drop(b);
    assert!(a.ready(Interest::READABLE).await.unwrap().is_read_closed());
    assert_eq!(a.async_io(Interest::READABLE, || a.try_read(&mut [0; 8])).await.unwrap(), 0);
  });
}

#[test]
fn sockets_go_to_std_and_back() {
  run(async {
    let (a, mut b) = tcp_pair().await;
    let address = a.local_addr().unwrap();
    let mut a = a.into_std().unwrap();
    assert_eq!(a.local_addr().unwrap(), address);
    a.write_all(b"x").unwrap();
    assert_eq!(b.read_u8().await.unwrap(), b'x');
    let mut a = TcpStream::from_std(a).unwrap();
    b.write_all(b"y").await.unwrap();
    assert_eq!(a.read_u8().await.unwrap(), b'y');
  });
}

#[test]
fn connect_and_bind_try_all_addresses() {
  run(async {
    let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let live = listener.local_addr().unwrap();
    // Bound but not listening, so that nobody else gets it: a connection is refused.
    let refusing = TcpSocket::new_v4().unwrap();
    refusing.bind("127.0.0.1:0".parse().unwrap()).unwrap();
    let dead = refusing.local_addr().unwrap();
    let stream = TcpStream::connect(&[dead, live][..]).await.unwrap();
    assert_eq!(stream.peer_addr().unwrap(), live);
    assert_eq!(TcpStream::connect(dead).await.unwrap_err().kind(), ErrorKind::ConnectionRefused);
    assert_ne!(TcpListener::bind(&[live, "127.0.0.1:0".parse().unwrap()][..]).await.unwrap().local_addr().unwrap(), live);
    assert_eq!(TcpListener::bind(live).await.unwrap_err().kind(), ErrorKind::AddrInUse);
  });
}

#[test]
#[cfg_attr(miri, ignore = "Miri has no UDP")]
fn options_are_kept() {
  run(async {
    let socket = TcpSocket::new_v4().unwrap();
    socket.set_keepalive(true).unwrap();
    socket.set_reuseaddr(true).unwrap();
    socket.set_recv_buffer_size(50_000).unwrap();
    assert!(socket.keepalive().unwrap() && socket.reuseaddr().unwrap() && socket.recv_buffer_size().unwrap() >= 50_000);
    let (a, _b) = tcp_pair().await;
    a.set_ttl(42).unwrap();
    a.set_linger(Some(Duration::from_secs(3))).unwrap();
    a.set_nodelay(true).unwrap();
    assert_eq!((a.ttl().unwrap(), a.linger().unwrap(), a.nodelay().unwrap()), (42, Some(Duration::from_secs(3)), true));
    let udp = UdpSocket::bind("127.0.0.1:0").await.unwrap();
    udp.set_broadcast(true).unwrap();
    assert!(udp.broadcast().unwrap());
  });
}

#[test]
#[cfg_attr(miri, ignore = "Miri has no UDP")]
fn a_connected_udp_socket_sends_and_receives() {
  run(async {
    let a = UdpSocket::bind("127.0.0.1:0").await.unwrap();
    let b = UdpSocket::bind("127.0.0.1:0").await.unwrap();
    // A socket of IPv4 refuses that one.
    let refused = "[::1]:9".parse().unwrap();
    assert!(a.connect(refused).await.is_err());
    assert_eq!(a.connect(&[][..]).await.unwrap_err().kind(), ErrorKind::InvalidInput);
    a.connect(&[refused, b.local_addr().unwrap()][..]).await.unwrap();
    b.connect(a.local_addr().unwrap()).await.unwrap();
    assert_eq!(b.try_recv(&mut [0; 4]).unwrap_err().kind(), ErrorKind::WouldBlock);
    a.send(b"abc").await.unwrap();
    let mut buf = [0; 4];
    assert_eq!(b.peek(&mut buf).await.unwrap(), 3);
    assert_eq!(b.recv(&mut buf).await.unwrap(), 3);
    assert_eq!(b.try_send(b"de").unwrap(), 2);
    assert_eq!(a.recv_from(&mut buf).await.unwrap(), (2, b.local_addr().unwrap()));
  });
}
