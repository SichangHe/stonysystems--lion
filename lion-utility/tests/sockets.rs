//! Sockets on one runtime.

use lion_executor::{spawn, Runtime, StealingRuntime};
use lion_utility::net::{TcpListener, TcpStream, UdpSocket};
use lion_utility::time::{sleep, timeout, Duration};
use std::future::Future;
use std::io::Write;
use std::pin::pin;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;
use std::task::{Context, Poll, Waker};
use tokio::io::{AsyncReadExt, AsyncWriteExt, Interest};

fn run(test: impl Future<Output = ()>) {
  let bound = Duration::from_secs(20);
  Runtime::new().unwrap().block_on(timeout(bound, test)).expect("the test hangs");
}

/// A stream, and its other side, which blocks.
async fn pair() -> (TcpStream, std::net::TcpStream) {
  let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
  let stream = TcpStream::connect(listener.local_addr().unwrap()).await.unwrap();
  (stream, listener.accept().unwrap().0)
}

async fn accept_and_receive_in_many_tasks() {
  let listener = Arc::new(TcpListener::bind("127.0.0.1:0").await.unwrap());
  let socket = Arc::new(UdpSocket::bind("127.0.0.1:0").await.unwrap());
  let (address, udp_address) = (listener.local_addr().unwrap(), socket.local_addr().unwrap());
  let (mut accepting, mut receiving) = (Vec::new(), Vec::new());
  for _ in 0..4 {
    let (listener, socket) = (listener.clone(), socket.clone());
    accepting.push(spawn(async move { listener.accept().await.map(|_| ()) }));
    receiving.push(spawn(async move { socket.recv_from(&mut [0; 8]).await.map(|(n, _)| n) }));
  }
  // One that stops waiting must not take a wake with it.
  let _ = timeout(Duration::from_millis(10), listener.accept()).await;
  let _ = timeout(Duration::from_millis(10), socket.recv_from(&mut [0; 8])).await;
  let sender = std::net::UdpSocket::bind("127.0.0.1:0").unwrap();
  let mut streams = Vec::new();
  for _ in 0..4 {
    streams.push(std::net::TcpStream::connect(address).unwrap());
    sender.send_to(b"abc", udp_address).unwrap();
    sleep(Duration::from_millis(2)).await;
  }
  for task in accepting {
    task.await.unwrap().unwrap();
  }
  for task in receiving {
    assert_eq!(task.await.unwrap().unwrap(), 3);
  }
}

#[test]
fn many_tasks_accept_and_receive_on_one_socket() {
  run(accept_and_receive_in_many_tasks());
}

#[test]
fn many_tasks_accept_and_receive_on_one_socket_on_any_thread() {
  let runtime = StealingRuntime::new(4).unwrap();
  let bound = Duration::from_secs(20);
  for _ in 0..50 {
    runtime.block_on(timeout(bound, accept_and_receive_in_many_tasks())).expect("the test hangs");
  }
}

#[test]
fn poll_read_ready_waits_without_spinning() {
  run(async {
    let (stream, mut peer) = pair().await;
    // Uses up the readiness assumed at first.
    let read = stream.try_io(Interest::READABLE, || Err::<(), _>(std::io::ErrorKind::WouldBlock.into()));
    assert!(read.is_err());
    let n_polls = Arc::new(AtomicUsize::new(0));
    let counted = n_polls.clone();
    let waiting = spawn(std::future::poll_fn(move |cx| {
      counted.fetch_add(1, Ordering::Relaxed);
      stream.poll_read_ready(cx)
    }));
    sleep(Duration::from_millis(20)).await;
    peer.write_all(b"x").unwrap();
    waiting.await.unwrap().unwrap();
    assert!(n_polls.load(Ordering::Relaxed) <= 3);
  });
}

/// As `FuturesUnordered` does: it polls a future only after a wake of the waker it gave to it.
struct Selective {
  woken: std::sync::atomic::AtomicBool,
  task: Waker,
}

impl std::task::Wake for Selective {
  fn wake(self: Arc<Self>) {
    self.woken.store(true, Ordering::Release);
    self.task.wake_by_ref();
  }
}

async fn selectively<F: Future>(future: F) -> F::Output {
  let task = std::future::poll_fn(|cx| Poll::Ready(cx.waker().clone())).await;
  let gate = Arc::new(Selective { woken: true.into(), task });
  let waker = gate.clone().into();
  let mut future = pin!(future);
  std::future::poll_fn(|_| match gate.woken.swap(false, Ordering::Acquire) {
    true => future.as_mut().poll(&mut Context::from_waker(&waker)),
    false => Poll::Pending,
  })
  .await
}

async fn wait_selectively() {
  selectively(async {
    let (mut stream, mut peer) = pair().await;
    let late = std::thread::spawn(move || {
      std::thread::sleep(std::time::Duration::from_millis(10));
      peer.write_all(b"data").unwrap();
    });
    assert_eq!(stream.read_u32().await.unwrap(), u32::from_be_bytes(*b"data"));
    late.join().unwrap();
    lion_utility::yield_now().await;
  })
  .await
}

#[test]
fn a_socket_wakes_the_waker_that_polled_it() {
  run(wait_selectively());
}

#[test]
fn a_socket_wakes_the_waker_that_polled_it_on_any_thread() {
  let runtime = StealingRuntime::new(2).unwrap();
  let bound = Duration::from_secs(20);
  let task = runtime.handle().spawn(timeout(bound, wait_selectively()));
  runtime.block_on(timeout(bound, wait_selectively())).expect("hangs in block_on");
  runtime.block_on(task).unwrap().expect("hangs on a worker");
}

/// Else the read would wait for an event that came already.
#[test]
fn try_io_clears_only_the_direction_that_would_block() {
  run(async {
    let would_block = || Err::<(), _>(std::io::ErrorKind::WouldBlock.into());
    let (mut stream, mut peer) = pair().await;
    peer.write_all(b"x").unwrap();
    sleep(Duration::from_millis(20)).await;
    assert!(stream.try_io(Interest::WRITABLE, would_block).is_err());
    assert_eq!(timeout(Duration::from_secs(5), stream.read_u8()).await.unwrap().unwrap(), b'x');
    let (mut stream, _peer) = pair().await;
    sleep(Duration::from_millis(20)).await;
    assert!(stream.try_io(Interest::READABLE, would_block).is_err());
    timeout(Duration::from_secs(5), stream.write_all(b"x")).await.unwrap().unwrap();
  });
}
