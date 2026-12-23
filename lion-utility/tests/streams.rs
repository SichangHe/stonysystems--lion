//! The methods that TCP and Unix sockets, and `AsyncFd`, have as in Tokio.

use lion_executor::{spawn, Runtime};
use lion_utility::net::{AsyncFd, TcpListener, TcpSocket, TcpStream, UdpSocket, UnixDatagram, UnixListener, UnixStream};
use lion_utility::time::{sleep, timeout, Duration};
use std::future::Future;
use std::io::{ErrorKind, IoSlice, Read, Write};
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
#[cfg_attr(miri, ignore = "Miri cannot shut down a socket pair")]
fn halves_of_unix_streams_do_too() {
  run(async {
    let (a, b) = UnixStream::pair().unwrap();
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
    a.connect(b.local_addr().unwrap()).await.unwrap();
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

#[test]
#[cfg_attr(miri, ignore = "Miri has no Unix sockets with paths")]
fn unix_sockets_have_paths() {
  run(async {
    let dir = Dir::new("unix");
    let path = dir.0.join("stream");
    assert_eq!(UnixStream::connect(&path).await.unwrap_err().kind(), ErrorKind::NotFound);
    let listener = UnixListener::bind(&path).unwrap();
    let client = spawn({ let path = path.clone(); async move { UnixStream::connect(path).await } });
    let (server, _) = listener.accept().await.unwrap();
    let client = client.await.unwrap().unwrap();
    assert_eq!(client.peer_addr().unwrap().as_pathname(), Some(&*path));
    let (read, write) = client.into_split();
    echoes(read, write, server).await;
    let (a, b) = (dir.0.join("a"), dir.0.join("b"));
    let (from, to) = (UnixDatagram::bind(&a).unwrap(), UnixDatagram::bind(&b).unwrap());
    let receiver = spawn(async move { let mut buf = [0; 4]; to.recv_from(&mut buf).await.map(|(n, from)| (n, from.as_pathname().map(|p| p.to_owned()))) });
    sleep(SHORT).await;
    from.send_to(b"abc", &b).await.unwrap();
    assert_eq!(receiver.await.unwrap().unwrap(), (3, Some(a)));
    let (a, b) = UnixDatagram::pair().unwrap();
    a.send(b"x").await.unwrap();
    assert_eq!(b.recv(&mut [0; 4]).await.unwrap(), 1);
  });
}

#[test]
fn async_fd_waits_for_a_pipe() {
  run(async {
    let (reader, mut writer) = std::io::pipe().unwrap();
    socket2::SockRef::from(&reader).set_nonblocking(true).unwrap();
    let reader = AsyncFd::with_interest(reader, Interest::READABLE).unwrap();
    let late = std::thread::spawn(move || {
      std::thread::sleep(SHORT);
      writer.write_all(b"abc").unwrap();
      std::thread::sleep(SHORT);
      writer.write_all(b"de").unwrap();
    });
    let mut data = Vec::new();
    while data.len() < 5 {
      let mut guard = reader.readable().await.unwrap();
      let mut buf = [0; 8];
      if let Ok(n) = guard.try_io(|fd| fd.get_ref().read(&mut buf)) {
        data.extend_from_slice(&buf[..n.unwrap()]);
      }
    }
    assert_eq!(data, b"abcde");
    late.join().unwrap();
    let n = reader.async_io(Interest::READABLE, |mut pipe| pipe.read(&mut [0; 8])).await.unwrap();
    assert_eq!(n, 0);
    let _pipe: std::io::PipeReader = reader.into_inner();
    // `epoll` refuses regular files; the error says so.
    let regular = std::fs::File::open(std::env::current_exe().unwrap()).unwrap();
    assert_eq!(AsyncFd::new(regular).unwrap_err().kind(), ErrorKind::PermissionDenied);
  });
}

/// The reactor waits only for reading and writing. Anything else must not wait for ever.
#[test]
fn other_interests_are_refused() {
  run(async {
    let (a, _b) = std::os::unix::net::UnixStream::pair().unwrap();
    a.set_nonblocking(true).unwrap();
    for interest in [Interest::PRIORITY, Interest::ERROR, Interest::READABLE | Interest::PRIORITY] {
      let error = AsyncFd::with_interest(a.try_clone().unwrap(), interest).unwrap_err();
      assert_eq!(error.kind(), ErrorKind::Unsupported);
      let fd = AsyncFd::new(a.try_clone().unwrap()).unwrap();
      let Err(error) = fd.ready(interest).await else { panic!("{interest:?}") };
      assert_eq!(error.kind(), ErrorKind::Unsupported);
      let error = fd.try_io(interest, |_| Ok(())).unwrap_err();
      assert_eq!(error.kind(), ErrorKind::Unsupported);
    }
  });
}
