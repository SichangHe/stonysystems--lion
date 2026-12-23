//! A socket whose reactor is polled only during `block_on` moves to the first worker that waits for
//! it. In most tests here, its own reactor is never polled again: any event from there is lost.

use lion_executor::{Group, Runtime, RuntimeBuilder};
use lion_utility::net::{AsyncFd, TcpListener, TcpStream, UnixStream};
use lion_utility::sync::mpsc::{unbounded_channel, UnboundedSender};
use lion_utility::time::{timeout, Duration};
use std::future::{poll_fn, Future};
use std::io::{ErrorKind, Read, Write};
use std::os::unix::net::UnixStream as Peer;
use std::pin::{pin, Pin};
use std::sync::{mpsc, Arc, LazyLock};
use std::task::{Context, Poll, Waker};
use std::thread;
use tokio::io::{AsyncRead, AsyncReadExt, AsyncWriteExt, Interest, ReadBuf};

const BOUND: Duration = Duration::from_secs(if cfg!(miri) { 1000 } else { 5 });

fn runs<T>(runtime: &Runtime, future: impl Future<Output = T>) -> T {
  runtime.block_on(async { timeout(BOUND, future).await.expect("an event was lost") })
}

static GROUP: LazyLock<Group> = LazyLock::new(Group::new);

/// As the one that `block_on` of a runtime with several threads polls.
fn home() -> Runtime {
  RuntimeBuilder::new().group(*GROUP, false).build().unwrap()
}

fn worker() -> Runtime {
  RuntimeBuilder::new().group(*GROUP, true).build().unwrap()
}

/// On a thread with a runtime as a worker of several has it.
fn on_worker<T: Send + 'static, F: Future<Output = T>>(
  task: impl FnOnce() -> F + Send + 'static,
) -> thread::JoinHandle<T> {
  thread::spawn(move || runs(&worker(), async { task().await }))
}

/// A stream of `home`, and its other side, which blocks. Not TCP: thousands would use up the ports.
fn pair(home: &Runtime) -> (UnixStream, Peer) {
  let (stream, peer) = Peer::pair().unwrap();
  if !cfg!(miri) {
    peer.set_read_timeout(Some(BOUND)).unwrap();
  }
  stream.set_nonblocking(true).unwrap();
  (home.block_on(async { UnixStream::from_std(stream) }).unwrap(), peer)
}

fn read_once(stream: &mut UnixStream, cx: &mut Context<'_>) -> Poll<usize> {
  let mut data = [0; 8];
  let mut buf = ReadBuf::new(&mut data);
  Pin::new(stream).poll_read(cx, &mut buf).map(|r| r.map(|()| buf.filled().len()).unwrap())
}

/// The first reactor would have had the event, but is not polled.
#[test]
fn data_from_before_the_move_is_found() {
  let home = home();
  let (mut stream, mut peer) = pair(&home);
  // Not ready any more, for the first reactor.
  home.block_on(async { assert!(read_once(&mut stream, &mut Context::from_waker(Waker::noop())).is_pending()) });
  peer.write_all(b"x").unwrap();
  on_worker(move || async move { assert_eq!(stream.read_u8().await.unwrap(), b'x') }).join().unwrap();
}

/// In the poll that moved the socket, before the task looks again.
#[test]
fn data_from_right_after_the_move_is_found() {
  let home = home();
  let (mut stream, mut peer) = pair(&home);
  let task = move || async move {
    let mut written = false;
    let n = poll_fn(|cx| {
      let result = read_once(&mut stream, cx);
      if result.is_pending() && !written {
        // The move just happened in that poll, and its wake is due.
        written = true;
        peer.write_all(b"x").unwrap();
      }
      result
    })
    .await;
    assert_eq!(n, 1);
  };
  on_worker(task).join().unwrap();
}

#[test]
fn data_from_after_the_move_is_found() {
  let home = home();
  let (mut stream, mut peer) = pair(&home);
  let echo = on_worker(move || async move {
    while let Ok(byte) = stream.read_u8().await {
      stream.write_u8(byte).await.unwrap();
    }
  });
  for i in 0..if cfg!(miri) { 5 } else { 200 } {
    if i % 20 == 0 {
      thread::sleep(Duration::from_millis(2));
    }
    peer.write_all(&[i as u8]).unwrap();
    let mut answer = [0];
    peer.read_exact(&mut answer).expect("an event was lost");
    assert_eq!(answer, [i as u8]);
  }
  drop(peer);
  echo.join().unwrap();
}

const ROUNDS: usize = if cfg!(miri) { 4 } else { 1000 };

/// Workers that run `task` for each stream they get, at about the same time. They poll their
/// reactors all the while, as a worker must that a socket moved to.
struct Workers {
  streams: Vec<UnboundedSender<(usize, Arc<UnixStream>)>>,
  threads: Vec<thread::JoinHandle<()>>,
}

impl Workers {
  fn new<F: Future<Output = ()> + 'static>(n: usize, task: fn(usize, usize, Arc<UnixStream>) -> F) -> Self {
    let (mut streams, mut threads) = (Vec::new(), Vec::new());
    for i in 0..n {
      let (give, mut take) = unbounded_channel();
      streams.push(give);
      threads.push(thread::spawn(move || {
        worker().block_on(async {
          while let Some((round, stream)) = take.recv().await {
            timeout(BOUND, task(i, round, stream)).await.expect("an event was lost");
          }
        })
      }));
    }
    Workers { streams, threads }
  }

  fn give(&self, round: usize, stream: UnixStream) {
    let stream = Arc::new(stream);
    for streams in &self.streams {
      let _ = streams.send((round, stream.clone()));
    }
  }

  fn join(self) {
    drop(self.streams);
    self.threads.into_iter().for_each(|t| t.join().unwrap());
  }
}

/// Both wait at once, and want to move the socket. The data comes at varying times. One gets the
/// byte, and both see the end.
#[test]
fn two_workers_move_a_socket_once() {
  let home = home();
  let workers = Workers::new(2, |_, _, stream| async move {
    loop {
      stream.readable().await.unwrap();
      match stream.try_read(&mut [0]) {
        Ok(0) => return,
        Ok(_) => {}
        Err(e) => assert_eq!(e.kind(), ErrorKind::WouldBlock),
      }
    }
  });
  for round in 0..ROUNDS {
    let (stream, mut peer) = pair(&home);
    workers.give(round, stream);
    for _ in 0..round * 13 % 3000 {
      std::hint::spin_loop();
    }
    peer.write_all(b"x").unwrap();
  }
  workers.join();
}

/// One half reads, the other writes until the buffers are full, on two workers.
#[test]
fn a_reader_and_a_writer_on_two_workers() {
  const LEN: usize = if cfg!(miri) { 50_000 } else { 30_000_000 };
  let home = home();
  let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
  let stream = home.block_on(TcpStream::connect(listener.local_addr().unwrap())).unwrap();
  let mut peer = listener.accept().unwrap().0;
  let (mut reader, mut writer) = stream.into_split();
  // The other half's events may come to this thread, which must poll until both are done.
  let (written, wait_written) = lion_utility::sync::oneshot::channel::<()>();
  let (was_read, wait_read) = lion_utility::sync::oneshot::channel::<()>();
  let reading = on_worker(move || async move {
    assert_eq!(reader.read_exact(&mut [0; 3]).await.unwrap(), 3);
    was_read.send(()).unwrap();
    wait_written.await.unwrap();
  });
  let writing = on_worker(move || async move {
    let chunk = vec![1; 10_000];
    for _ in 0..LEN / chunk.len() {
      writer.write_all(&chunk).await.unwrap();
    }
    written.send(()).unwrap();
    wait_read.await.unwrap();
  });
  let mut data = vec![0; 70_000];
  let mut n = 0;
  while n < LEN {
    n += peer.read(&mut data).unwrap();
  }
  peer.write_all(b"end").unwrap();
  reading.join().unwrap();
  writing.join().unwrap();
}

/// The guard's look is at the old registration. It must not clear the new one.
#[test]
fn an_async_fd_guard_outlives_the_move() {
  let home = home();
  let (socket, mut peer) = Peer::pair().unwrap();
  socket.set_nonblocking(true).unwrap();
  let fd = Arc::new(home.block_on(async { AsyncFd::new(socket).unwrap() }));
  let mut guard = home.block_on(fd.readable()).unwrap();
  assert_eq!(guard.get_inner().read(&mut [0]).unwrap_err().kind(), ErrorKind::WouldBlock);
  let (moved, wait_moved) = mpsc::channel();
  let (was_read, wait_read) = mpsc::channel();
  let (all_done, wait_all_done) = lion_utility::sync::oneshot::channel::<()>();
  let reading = on_worker({
    let fd = fd.clone();
    move || async move {
      let mut first = pin!(fd.async_io(Interest::READABLE, |mut s| s.read(&mut [0])));
      let mut n_pending = 0;
      let n = poll_fn(|cx| {
        let result = first.as_mut().poll(cx);
        n_pending += result.is_pending() as usize;
        // It waits for the new registration.
        if n_pending == 2 {
          moved.send(()).unwrap();
        }
        result
      })
      .await;
      assert_eq!(n.unwrap(), 1);
      was_read.send(()).unwrap();
      // The socket's events come to this thread now.
      wait_all_done.await.unwrap();
    }
  });
  wait_moved.recv().unwrap();
  peer.write_all(b"x").unwrap();
  guard.clear_ready();
  drop(guard);
  wait_read.recv().unwrap();
  // Another one, from the new registration.
  on_worker(move || async move {
    let mut guard = fd.writable().await.unwrap();
    guard.clear_ready();
    peer.write_all(b"yz").unwrap();
    let mut guard = fd.readable().await.unwrap();
    assert_eq!(guard.try_io(|fd| fd.get_ref().read(&mut [0; 8])).unwrap().unwrap(), 2);
    all_done.send(()).unwrap();
  })
  .join()
  .unwrap();
  reading.join().unwrap();
}

#[test]
fn a_listener_serves_a_worker_and_block_on() {
  let home = home();
  let listener = Arc::new(home.block_on(TcpListener::bind("127.0.0.1:0")).unwrap());
  let address = listener.local_addr().unwrap();
  // Used here first.
  let mut client = std::net::TcpStream::connect(address).unwrap();
  let first = runs(&home, listener.accept()).unwrap();
  let n = if cfg!(miri) { 3 } else { 100 };
  let (accepted, wait) = mpsc::channel();
  let (all_done, wait_all_done) = lion_utility::sync::oneshot::channel::<()>();
  let on_the_worker = {
    let (listener, accepted) = (listener.clone(), accepted.clone());
    on_worker(move || async move {
      for _ in 0..n {
        accepted.send(listener.accept().await.unwrap().1).unwrap();
      }
      // A worker lives as long as its runtime: now it has the listener.
      wait_all_done.await.unwrap();
    })
  };
  let clients = thread::spawn(move || {
    for _ in 0..2 * n {
      let client = std::net::TcpStream::connect(address).unwrap();
      let served = wait.recv_timeout(BOUND).expect("a connection was not accepted");
      assert_eq!(served, client.local_addr().unwrap());
    }
  });
  for _ in 0..n {
    accepted.send(runs(&home, listener.accept()).unwrap().1).unwrap();
  }
  all_done.send(()).unwrap();
  on_the_worker.join().unwrap();
  clients.join().unwrap();
  client.write_all(b"x").unwrap();
  drop(first);
}

/// The last owner goes away right after others moved the socket or waited for it. If the socket were
/// not deregistered and closed once, the other side would not see the end.
#[test]
fn drops_around_a_move() {
  let home = home();
  let workers = Workers::new(3, |i, round, stream| async move {
    for _ in 0..(round * (i + 1) * 7) % 500 {
      std::hint::spin_loop();
    }
    // One only drops it. The others wait for one poll, and one of them moves it.
    if i > 0 {
      let error = stream.try_read(&mut [0]).unwrap_err();
      assert_eq!(error.kind(), ErrorKind::WouldBlock);
      let mut readable = pin!(stream.readable());
      poll_fn(|cx| Poll::Ready(readable.as_mut().poll(cx).is_ready())).await;
    }
  });
  for round in 0..ROUNDS {
    let (stream, mut peer) = pair(&home);
    workers.give(round, stream);
    // Under Miri, the end of a socket pair wakes no blocked read.
    peer.set_nonblocking(cfg!(miri)).unwrap();
    while cfg!(miri) && peer.read(&mut [0]).is_err() {
      thread::yield_now();
    }
    assert_eq!(peer.read(&mut [0]).expect("the stream was not closed"), 0);
  }
  workers.join();
}

/// Its number is deregistered from the worker's reactor, and then free for another runtime.
#[test]
fn a_moved_socket_can_leave_and_come_back() {
  let home = home();
  let (mut stream, mut peer) = pair(&home);
  let stream = on_worker(move || async move {
    let mut n_polls = 0;
    poll_fn(|cx| {
      n_polls += 1;
      assert!(read_once(&mut stream, cx).is_pending());
      if n_polls == 3 { Poll::Ready(()) } else { cx.waker().wake_by_ref(); Poll::Pending }
    })
    .await;
    let stream = stream.into_std().unwrap();
    UnixStream::from_std(stream).unwrap().into_std().unwrap()
  })
  .join()
  .unwrap();
  let mut stream = home.block_on(async { UnixStream::from_std(stream) }).unwrap();
  let writer = thread::spawn(move || {
    thread::sleep(Duration::from_millis(5));
    peer.write_all(b"x").unwrap();
  });
  assert_eq!(runs(&home, stream.read_u8()).unwrap(), b'x');
  writer.join().unwrap();
}
