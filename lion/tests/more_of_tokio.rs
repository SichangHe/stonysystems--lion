//! What popular crates use of Tokio, and Lion got last.

use lion::fs::{DirBuilder, File, FileTimes};
use lion::io::unix::{AsyncFd, AsyncFdReadyGuard, AsyncFdRegisterError};
use lion::io::{AsyncReadExt, AsyncSeekExt, AsyncWriteExt, Interest, Ready};
use lion::net::unix::pipe;
use lion::net::{TcpListener, TcpStream, UdpSocket, UnixDatagram, UnixStream};
use lion::process::Command;
use lion::runtime::RuntimeFlavor::{CurrentThread, MultiThread};
use lion::runtime::{Builder, Handle, Runtime};
use lion::task::coop::{cooperative, has_budget_remaining, poll_proceed};
use lion::task::yield_now;
use lion::time::{sleep, timeout};
use std::future::{poll_fn, Future};
use std::io::{ErrorKind, IoSlice, IoSliceMut, Read, Write};
use std::os::fd::{AsFd, AsRawFd, OwnedFd, RawFd};
use std::os::unix::fs::PermissionsExt;
use std::path::PathBuf;
use std::process::Stdio;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::SeqCst};
use std::sync::Arc;
use std::task::Poll;
use std::time::{Duration, SystemTime};

const SHORT: Duration = Duration::from_millis(5);

fn run(test: impl Future<Output = ()>) {
  one().block_on(async { timeout(Duration::from_secs(20), test).await }).expect("the test hangs");
}

fn one() -> Runtime {
  Builder::new_current_thread().enable_all().build().unwrap()
}

/// An empty directory, removed at the end.
struct Dir(PathBuf);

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

#[test]
fn streams_read_into_the_free_space_of_a_buffer() {
  run(async {
    let (mut a, b) = UnixStream::pair().unwrap();
    let mut buf = Vec::with_capacity(4);
    assert_eq!(b.try_read_buf(&mut buf).unwrap_err().kind(), ErrorKind::WouldBlock);
    a.write_all(b"abcdef").await.unwrap();
    b.readable().await.unwrap();
    assert_eq!(b.try_read_buf(&mut buf).unwrap(), 4);
    let (b, _write) = b.into_split();
    // It grows.
    assert_eq!(b.try_read_buf(&mut buf).unwrap(), 2);
    assert_eq!(buf, b"abcdef");
    drop(a);
    // A process that another test starts at this moment has a copy of `a` for a while.
    let end = loop {
      b.readable().await.unwrap();
      match b.try_read_buf(&mut buf) {
        Err(e) if e.kind() == ErrorKind::WouldBlock => {}
        end => break end,
      }
    };
    assert_eq!(end.unwrap(), 0);
  });
}

#[test]
fn datagrams_go_into_the_free_space_of_a_buffer() {
  run(async {
    let (a, b) = (UdpSocket::bind("127.0.0.1:0").await.unwrap(), UdpSocket::bind("127.0.0.1:0").await.unwrap());
    let from = a.local_addr().unwrap();
    a.connect(b.local_addr().unwrap()).await.unwrap();
    let mut buf = Vec::with_capacity(100);
    assert_eq!(b.try_recv_buf_from(&mut buf).unwrap_err().kind(), ErrorKind::WouldBlock);
    for data in [b"ab", b"cd", b"ef", b"gh"] {
      a.send(data).await.unwrap();
    }
    assert_eq!(b.recv_buf_from(&mut buf).await.unwrap(), (2, from));
    assert_eq!(b.recv_buf(&mut buf).await.unwrap(), 2);
    assert_eq!(b.try_recv_buf(&mut buf).unwrap(), 2);
    assert_eq!(b.try_recv_buf_from(&mut buf).unwrap(), (2, from));
    assert_eq!(buf, b"abcdefgh");
    let (a, b) = UnixDatagram::pair().unwrap();
    a.send(b"ij").await.unwrap();
    assert_eq!(b.recv_buf_from(&mut buf).await.unwrap().0, 2);
    assert_eq!(buf, b"abcdefghij");
  });
}

#[test]
fn a_pipe_goes_through() {
  run(async {
    let (mut sender, mut receiver) = pipe::pipe().unwrap();
    assert_eq!(receiver.try_read(&mut [0]).unwrap_err().kind(), ErrorKind::WouldBlock);
    // More than it holds.
    let writer = lion::spawn(async move {
      sender.write_all(&[7; 1_000_000]).await.unwrap();
      sender.shutdown().await.unwrap();
      assert_eq!(sender.write(b"x").await.unwrap_err().kind(), ErrorKind::BrokenPipe);
      assert_eq!(sender.writable().await.unwrap_err().kind(), ErrorKind::BrokenPipe);
    });
    let mut data = Vec::new();
    receiver.read_to_end(&mut data).await.unwrap();
    assert!(data.len() == 1_000_000 && data.iter().all(|byte| *byte == 7));
    writer.await.unwrap();

    let (sender, receiver) = pipe::pipe().unwrap();
    sender.writable().await.unwrap();
    assert_eq!(sender.try_write(b"abc").unwrap(), 3);
    receiver.readable().await.unwrap();
    let mut data = Vec::with_capacity(8);
    assert_eq!(receiver.try_read_buf(&mut data).unwrap(), 3);
    drop(receiver);
    sender.writable().await.unwrap();
    assert_eq!(sender.try_write(b"abc").unwrap_err().kind(), ErrorKind::BrokenPipe);
  });
}

#[test]
fn a_pipe_with_a_name() {
  let dir = Dir::new("fifo");
  let path = dir.0.join("fifo");
  assert!(std::process::Command::new("mkfifo").arg(&path).status().unwrap().success());
  run(async {
    let options = pipe::OpenOptions::new();
    assert_eq!(options.open_sender(&path).unwrap_err().raw_os_error(), Some(6), "ENXIO: no receiver");
    let mut receiver = options.open_receiver(&path).unwrap();
    // Before the first sender it is not at the end.
    assert_eq!(receiver.try_read(&mut [0]).unwrap_err().kind(), ErrorKind::WouldBlock);
    assert!(timeout(Duration::from_millis(20), receiver.read(&mut [0])).await.is_err());
    for data in [b"ab", b"cd"] {
      let mut sender = options.open_sender(&path).unwrap();
      sender.write_all(data).await.unwrap();
      let mut read = [0; 2];
      receiver.read_exact(&mut read).await.unwrap();
      assert_eq!(&read, data);
      drop(sender);
      assert_eq!(receiver.read(&mut read).await.unwrap(), 0);
    }
    drop(receiver);
    let sender = pipe::OpenOptions::new().read_write(true).open_sender(&path).unwrap();
    sender.writable().await.unwrap();
    assert_eq!(sender.try_write(b"x").unwrap(), 1);
    std::fs::write(dir.0.join("file"), "").unwrap();
    assert_eq!(options.open_receiver(dir.0.join("file")).unwrap_err().kind(), ErrorKind::InvalidInput);
  });
}

/// A worker's reactor takes the receiver over.
#[test]
fn a_worker_waits_for_the_first_sender() {
  let dir = Dir::new("fifo-worker");
  let path = dir.0.join("fifo");
  assert!(std::process::Command::new("mkfifo").arg(&path).status().unwrap().success());
  let runtime = Builder::new_multi_thread().worker_threads(1).enable_all().build().unwrap();
  let options = pipe::OpenOptions::new();
  let mut receiver = runtime.block_on(async { options.open_receiver(&path) }).unwrap();
  let reader = runtime.spawn(async move { timeout(Duration::from_secs(20), receiver.read_u8()).await });
  std::thread::sleep(4 * SHORT);
  runtime.block_on(async { options.open_sender(&path).unwrap().write_all(b"x").await }).unwrap();
  assert_eq!(runtime.block_on(reader).unwrap().expect("it hangs").unwrap(), b'x');
}

#[test]
fn a_pipe_comes_from_std_and_goes_there() {
  run(async {
    let (reader, writer) = std::io::pipe().unwrap();
    let clone = |fd: &dyn AsFd| fd.as_fd().try_clone_to_owned().unwrap();
    let error = pipe::Sender::from_owned_fd(clone(&reader)).unwrap_err();
    assert_eq!(error.kind(), ErrorKind::InvalidInput, "it is for reading");
    let socket = std::os::unix::net::UnixStream::pair().unwrap().0;
    assert_eq!(pipe::Receiver::from_owned_fd(socket.into()).unwrap_err().kind(), ErrorKind::InvalidInput);
    let mut receiver = pipe::Receiver::from_owned_fd(OwnedFd::from(reader)).unwrap();
    let mut sender = pipe::Sender::from_owned_fd(OwnedFd::from(writer)).unwrap();
    let reading = lion::spawn(async move { (receiver.read_u8().await.unwrap(), receiver) });
    sleep(SHORT).await;
    sender.write_u8(5).await.unwrap();
    let (byte, receiver) = reading.await.unwrap();
    assert_eq!(byte, 5);
    let mut file = std::fs::File::from(receiver.into_blocking_fd().unwrap());
    let blocked = lion::task::spawn_blocking(move || file.read(&mut [0]));
    sleep(SHORT).await;
    assert!(!blocked.is_finished());
    sender.write_u8(6).await.unwrap();
    assert_eq!(blocked.await.unwrap().unwrap(), 1);
  });
}

/// Puts another socket in place of the descriptor, so that the OS refuses to forget what was there.
/// Returns that socket's other side.
fn replace(fd: &impl AsRawFd) -> std::os::unix::net::UnixStream {
  let (other, peer) = std::os::unix::net::UnixStream::pair().unwrap();
  // SAFETY: the owner of `fd` now owns a copy of `other` instead.
  assert_ne!(unsafe { libc::dup3(other.as_raw_fd(), fd.as_raw_fd(), libc::O_CLOEXEC) }, -1);
  peer.set_read_timeout(Some(Duration::from_secs(5))).unwrap();
  peer
}

#[test]
fn a_socket_gives_the_error_of_a_failed_deregistration_and_closes() {
  run(async {
    let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let stream = TcpStream::connect(listener.local_addr().unwrap()).await.unwrap();
    let datagrams = UdpSocket::bind("127.0.0.1:0").await.unwrap();
    let (unix, mut unix_peer) = UnixStream::pair().unwrap();
    let (sender, receiver) = pipe::pipe().unwrap();
    macro_rules! check {
      ($($socket:ident.$into:ident();)*) => {$(
        let mut peer = replace(&$socket);
        assert_eq!($socket.$into().unwrap_err().kind(), ErrorKind::NotFound, stringify!($socket));
        assert_eq!(peer.read(&mut [0]).unwrap(), 0, "{} was not closed", stringify!($socket));
      )*};
    }
    check! {
      listener.into_std();
      stream.into_std();
      datagrams.into_std();
      unix.into_std();
      sender.into_blocking_fd();
      receiver.into_nonblocking_fd();
    }
    // Others still work.
    assert_eq!(unix_peer.read(&mut [0]).await.unwrap(), 0);
  });
}

#[test]
fn a_pipe_comes_from_files_and_parts() {
  run(async {
    let (reader, writer) = std::io::pipe().unwrap();
    let mut receiver = pipe::Receiver::from_file(std::fs::File::from(OwnedFd::from(reader))).unwrap();
    let mut sender = pipe::Sender::from_file(std::fs::File::from(OwnedFd::from(writer))).unwrap();
    sender.write_all(b"ab").await.unwrap();
    receiver.read_exact(&mut [0; 2]).await.unwrap();

    // The same descriptors, which still do not block, so they need no check.
    let numbers = [receiver.as_raw_fd(), sender.as_raw_fd()];
    let (reader, writer) = (receiver.into_nonblocking_fd().unwrap(), sender.into_nonblocking_fd().unwrap());
    assert_eq!([reader.as_raw_fd(), writer.as_raw_fd()], numbers);
    let mut reader = std::fs::File::from(reader);
    assert_eq!(reader.read(&mut [0]).unwrap_err().kind(), ErrorKind::WouldBlock);
    let receiver = pipe::Receiver::from_file_unchecked(reader).unwrap();
    let sender = pipe::Sender::from_owned_fd_unchecked(writer).unwrap();

    sender.writable().await.unwrap();
    assert_eq!(sender.try_write_vectored(&[IoSlice::new(b"abc"), IoSlice::new(b"de")]).unwrap(), 5);
    receiver.readable().await.unwrap();
    let (mut a, mut b) = ([0; 2], [0; 9]);
    let n = receiver.try_read_vectored(&mut [IoSliceMut::new(&mut a), IoSliceMut::new(&mut b)]).unwrap();
    assert_eq!((n, &a, &b[..3]), (5, b"ab", &b"cde"[..]));
    let error = receiver.try_read_vectored(&mut [IoSliceMut::new(&mut a)]).unwrap_err();
    assert_eq!(error.kind(), ErrorKind::WouldBlock);

    // The other two directions.
    let receiver = pipe::Receiver::from_owned_fd_unchecked(receiver.into_nonblocking_fd().unwrap()).unwrap();
    let writer = std::fs::File::from(sender.into_nonblocking_fd().unwrap());
    let sender = pipe::Sender::from_file_unchecked(writer).unwrap();
    sender.writable().await.unwrap();
    assert_eq!(sender.try_write(b"x").unwrap(), 1);
    receiver.readable().await.unwrap();
    assert_eq!(receiver.try_read(&mut a).unwrap(), 1);
  });
}

/// A failed registration closes the descriptor, which has no other owner.
#[test]
fn what_is_no_pipe_is_closed() {
  let dir = Dir::new("no-pipe");
  let path = dir.0.join("file");
  std::fs::write(&path, "").unwrap();
  let locked = || {
    let file = std::fs::File::options().read(true).write(true).open(&path).unwrap();
    file.lock().unwrap();
    file
  };
  run(async {
    let options = || {
      let mut options = pipe::OpenOptions::new();
      options.unchecked(true);
      options
    };
    // It reaches the registration, unlike with a check.
    let failures: [&dyn Fn() -> Option<std::io::Error>; 6] = [
      &|| options().open_receiver(&path).err(),
      &|| options().open_sender(&path).err(),
      &|| pipe::Receiver::from_file_unchecked(locked()).err(),
      &|| pipe::Sender::from_file_unchecked(locked()).err(),
      &|| pipe::Receiver::from_owned_fd_unchecked(locked().into()).err(),
      &|| pipe::Sender::from_owned_fd_unchecked(locked().into()).err(),
    ];
    for fail in failures {
      assert_eq!(fail().unwrap().kind(), ErrorKind::PermissionDenied);
      // Not at once: a process that another test starts at this moment has a copy for a while.
      let file = std::fs::File::open(&path).unwrap();
      while file.try_lock().is_err() { sleep(SHORT).await }
    }
  });
}

#[test]
fn shutdown_ends_the_input_of_a_child() {
  run(async {
    let mut child = Command::new("cat").stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap();
    let (mut stdin, mut stdout) = (child.stdin.take().unwrap(), child.stdout.take().unwrap());
    stdin.write_all(b"abc").await.unwrap();
    stdin.shutdown().await.unwrap();
    let mut data = Vec::new();
    stdout.read_to_end(&mut data).await.unwrap();
    assert_eq!(data, b"abc");
    assert!(child.wait().await.unwrap().success());
  });
}

#[test]
fn who_is_at_the_other_end() {
  run(async {
    let (a, _b) = UnixStream::pair().unwrap();
    let cred = a.peer_cred().unwrap();
    assert_eq!(cred.pid(), Some(std::process::id() as i32));
    let home = std::fs::metadata("/proc/self").unwrap();
    use std::os::unix::fs::MetadataExt;
    assert_eq!((cred.uid(), cred.gid()), (home.uid(), home.gid()));
  });
}

#[test]
fn async_fd_is_polled() {
  run(async {
    let (a, mut b) = std::os::unix::net::UnixStream::pair().unwrap();
    a.set_nonblocking(true).unwrap();
    let fd = Arc::new(AsyncFd::try_new(a).unwrap());
    let read = |guard: &mut AsyncFdReadyGuard<'_, _>| guard.try_io(|fd| {
      let mut socket: &std::os::unix::net::UnixStream = fd.get_ref();
      socket.read(&mut [0; 9])
    });
    b.write_all(b"x").unwrap();
    // It is ready until a read found nothing.
    let mut guard = poll_fn(|cx| fd.poll_read_ready(cx)).await.unwrap();
    assert_eq!(guard.ready(), Ready::READABLE);
    assert_eq!(read(&mut guard).unwrap().unwrap(), 1);
    assert_eq!(guard.ready(), Ready::READABLE);
    assert!(read(&mut guard).is_err());
    assert!(guard.ready().is_empty());
    let waiter = lion::spawn({
      let fd = fd.clone();
      async move { poll_fn(|cx| fd.poll_read_ready(cx)).await.unwrap().ready() }
    });
    sleep(SHORT).await;
    assert!(!waiter.is_finished());
    b.write_all(b"x").unwrap();
    assert_eq!(waiter.await.unwrap(), Ready::READABLE);
    poll_fn(|cx| fd.poll_write_ready(cx)).await.unwrap().retain_ready();

    let mut guard = fd.ready(Interest::READABLE | Interest::WRITABLE).await.unwrap();
    assert_eq!(guard.ready(), Ready::READABLE | Ready::WRITABLE);
    guard.clear_ready_matching(Ready::READABLE);
    assert_eq!(guard.ready(), Ready::WRITABLE);
    assert!(timeout(SHORT, fd.readable()).await.is_err());
    fd.writable().await.unwrap().retain_ready();
  });
}

#[test]
fn async_fd_gives_back_what_it_cannot_wait_for() {
  run(async {
    let error = AsyncFd::try_new(std::fs::File::open("Cargo.toml").unwrap()).err().unwrap();
    let (mut file, cause) = error.into_parts();
    assert_eq!(cause.kind(), ErrorKind::PermissionDenied);
    file.read_exact(&mut [0]).unwrap();
  });
}

/// Counts how often it is dropped.
struct Counted(OwnedFd, Arc<AtomicUsize>);

impl AsRawFd for Counted {
  fn as_raw_fd(&self) -> RawFd {
    self.0.as_raw_fd()
  }
}

impl Drop for Counted {
  fn drop(&mut self) {
    self.1.fetch_add(1, SeqCst);
  }
}

#[test]
fn async_fd_takes_the_descriptor_or_gives_it_back() {
  type Registered = Result<AsyncFd<Counted>, AsyncFdRegisterError<Counted>>;
  // SAFETY: nobody closes or changes the descriptor while it is there.
  let ways: [fn(Counted) -> Registered; 3] = [
    |fd| unsafe { AsyncFd::register(fd) },
    |fd| unsafe { AsyncFd::register_with_interest(fd, Interest::READABLE) },
    |fd| AsyncFd::try_with_interest(fd, Interest::READABLE),
  ];
  run(async {
    for register in ways {
      let n_drops = Arc::new(AtomicUsize::new(0));
      let file = std::fs::File::open("Cargo.toml").unwrap();
      let number = file.as_raw_fd();
      let (fd, cause) = register(Counted(file.into(), n_drops.clone())).err().unwrap().into_parts();
      assert_eq!((cause.kind(), fd.as_raw_fd()), (ErrorKind::PermissionDenied, number));
      std::fs::File::from(fd.0.try_clone().unwrap()).read_exact(&mut [0]).unwrap();
      assert_eq!(n_drops.load(SeqCst), 0);
      drop(fd);
      assert_eq!(n_drops.load(SeqCst), 1);

      let (a, mut b) = std::os::unix::net::UnixStream::pair().unwrap();
      a.set_nonblocking(true).unwrap();
      let fd = register(Counted(a.into(), n_drops.clone())).ok().unwrap();
      b.write_all(b"x").unwrap();
      assert_eq!(fd.readable().await.unwrap().ready(), Ready::READABLE);
      drop(fd.into_inner());
      assert_eq!(n_drops.load(SeqCst), 2);
    }
  });
}

#[test]
fn zero_linger_resets_the_connection() {
  run(async {
    let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let stream = TcpStream::connect(listener.local_addr().unwrap()).await.unwrap();
    let mut peer = listener.accept().await.unwrap().0;
    stream.set_zero_linger().unwrap();
    drop(stream);
    assert_eq!(peer.read(&mut [0]).await.unwrap_err().kind(), ErrorKind::ConnectionReset);
  });
}

#[test]
fn directories_and_times_of_files() {
  let dir = Dir::new("times");
  run(async {
    let path = dir.0.join("a/b");
    assert_eq!(DirBuilder::new().create(&path).await.unwrap_err().kind(), ErrorKind::NotFound);
    for _ in 0..2 {
      DirBuilder::new().recursive(true).mode(0o700).create(&path).await.unwrap();
    }
    assert_eq!(std::fs::metadata(&path).unwrap().permissions().mode() & 0o777, 0o700);

    let path = path.join("file");
    let mut file = File::create(&path).await.unwrap();
    file.write_all(b"abc").await.unwrap();
    let time = SystemTime::UNIX_EPOCH + Duration::from_secs(1_000_000_000);
    file.set_times(FileTimes::new().set_modified(time)).await.unwrap();
    assert_eq!(std::fs::metadata(&path).unwrap().modified().unwrap(), time);
  });
}

/// Methods with `&self` come after the write that still runs.
#[test]
fn a_shared_file_waits_for_its_writes() {
  let dir = Dir::new("shared");
  run(async {
    let mut file = File::options().read(true).write(true).create(true).open(dir.0.join("file")).await.unwrap();
    for n in 1..=20 {
      file.write_all(&[7; 100_000]).await.unwrap();
      assert_eq!(file.metadata().await.unwrap().len(), n * 100_000);
    }
    let file = Arc::new(file);
    let tasks: Vec<_> = (0..20).map(|n| (n, file.clone())).map(|(n, file)| lion::spawn(async move {
      match n % 4 {
        0 => file.sync_all().await,
        1 => file.sync_data().await,
        2 => file.set_len(5).await,
        _ => file.set_times(FileTimes::new().set_modified(SystemTime::UNIX_EPOCH)).await,
      }
    })).collect();
    for task in tasks { task.await.unwrap().unwrap() }
    let mut file = Arc::into_inner(file).unwrap();
    assert_eq!(file.metadata().await.unwrap().len(), 5);
    file.rewind().await.unwrap();
    let mut data = Vec::new();
    file.read_to_end(&mut data).await.unwrap();
    assert_eq!(data, [7; 5]);
    let mut file = file.into_std().await;
    assert_eq!(file.read(&mut [0]).unwrap(), 0);
  });
}

/// A long loop of `turn` lets another task run.
fn gives_way<F: Future<Output = ()> + Send>(turn: impl Fn() -> F + Send + 'static) {
  run(async move {
    let done = Arc::new(AtomicBool::new(false));
    let other = lion::spawn({
      let done = done.clone();
      async move { done.store(true, SeqCst) }
    });
    for _ in 0..100_000 {
      turn().await;
      if done.load(SeqCst) { break }
    }
    assert!(done.load(SeqCst));
    other.await.unwrap();
  });
}

#[test]
fn own_futures_give_way() {
  gives_way(|| cooperative(async {}));
  gives_way(|| poll_fn(|cx| poll_proceed(cx).map(|coop| coop.made_progress())));
}

#[test]
fn only_progress_costs_budget() {
  run(async {
    yield_now().await;
    lion::spawn(poll_fn(|cx| {
      for _ in 0..10_000 {
        assert!(poll_proceed(cx).is_ready());
      }
      let n = (0..10_000).take_while(|_| poll_proceed(cx).map(|coop| coop.made_progress()).is_ready()).count();
      assert_eq!(n, 128, "as Tokio's");
      assert!(!has_budget_remaining());
      Poll::Ready(())
    }))
    .await
    .unwrap();
  });
}

#[test]
fn a_handle_knows_its_runtime() {
  let many = || Builder::new_multi_thread().worker_threads(2).enable_all().build().unwrap();
  let runtimes = [one(), many(), one(), many()];
  let ids: std::collections::HashSet<_> = runtimes.iter().map(|runtime| runtime.handle().id()).collect();
  assert_eq!(ids.len(), 4);
  for (runtime, flavor) in runtimes.iter().zip([CurrentThread, MultiThread, CurrentThread, MultiThread]) {
    let here = || (Handle::current().id(), Handle::current().runtime_flavor());
    let expected = (runtime.handle().id(), flavor);
    assert_eq!(runtime.block_on(async { here() }), expected);
    assert_eq!(runtime.block_on(runtime.spawn(async move { here() })).unwrap(), expected);
    assert_eq!(runtime.block_on(runtime.spawn_blocking(here)).unwrap(), expected);
  }
}

#[test]
fn the_error_of_a_timeout_has_a_path() {
  run(async {
    let error: lion::time::error::Elapsed = timeout(SHORT, std::future::pending::<()>()).await.unwrap_err();
    assert_eq!(std::io::Error::from(error).kind(), ErrorKind::TimedOut);
  });
}
