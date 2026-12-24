//! In a runtime of several threads, a socket gets its worker when somebody first waits for it. Here: who may that be, and
//! what may happen before.

use lion::io::{AsyncReadExt, AsyncWriteExt, ErrorKind, Interest};
use lion::net::{TcpListener, TcpStream, UdpSocket};
use lion::runtime::{MultiHandle, MultiRuntime};
use lion::task::{block_in_place, LocalSet};
use lion::time::timeout;
use std::future::Future;
use std::io::{Read, Write};
use std::net::UdpSocket as StdUdp;
use std::pin::{pin, Pin};
use std::sync::atomic::{AtomicBool, Ordering::SeqCst};
use std::sync::{mpsc, Arc, Barrier, Mutex};
use std::task::{Context, Poll, Wake, Waker};
use std::thread;
use std::time::{Duration, Instant};

const SHORT: Duration = Duration::from_millis(20);
const BOUND: Duration = Duration::from_secs(5);
const N_ROUNDS: usize = if cfg!(miri) { 3 } else { 100 };

fn runtime(n: usize) -> MultiRuntime {
  MultiRuntime::new(n).unwrap()
}

/// Its tasks stay where they are given.
fn that_never_steals(n: usize) -> MultiRuntime {
  MultiRuntime::with_workers(n, lion::RuntimeBuilder::new().never_steal()).unwrap()
}

/// To be called with a runtime.
fn pair() -> (TcpStream, std::net::TcpStream) {
  let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
  let ours = std::net::TcpStream::connect(listener.local_addr().unwrap()).unwrap();
  (TcpStream::from_std(ours).unwrap(), listener.accept().unwrap().0)
}

fn send(mut theirs: &std::net::TcpStream, byte: u8) {
  theirs.write_all(&[byte]).unwrap();
}

/// Any number may call it at once.
async fn receive(socket: &TcpStream) -> std::io::Result<u8> {
  let mut buffer = [0];
  loop {
    socket.peek(&mut buffer).await?;
    match socket.try_read(&mut buffer) {
      Err(e) if e.kind() == ErrorKind::WouldBlock => {}
      result => return result.map(|_| buffer[0]),
    }
  }
}

async fn receive_soon(socket: &TcpStream) -> std::io::Result<u8> {
  let start = Instant::now();
  let result = timeout(BOUND, receive(socket)).await;
  // The end of `timeout` also looks once more.
  assert!(start.elapsed() < BOUND, "nothing woke the wait");
  result.unwrap()
}

/// Occupies one worker until the sender is used or dropped.
fn occupy(handle: &MultiHandle) -> mpsc::Sender<()> {
  let ((go_on, may_go_on), (tell, is_busy)) = (mpsc::channel(), mpsc::channel());
  drop(handle.spawn(async move { tell.send(()).unwrap(); let _ = may_go_on.recv_timeout(BOUND); }));
  is_busy.recv_timeout(BOUND).unwrap();
  go_on
}

/// Asks a worker, and waits no longer.
async fn poll_once(socket: &TcpStream) {
  let mut wait = pin!(receive(socket));
  std::future::poll_fn(|cx| { assert!(wait.as_mut().poll(cx).is_pending()); Poll::Ready(()) }).await;
}

/// A runtime that is none. Looks again only when it is woken.
fn block_on_plainly<T>(future: impl Future<Output = T>) -> T {
  struct Unpark(thread::Thread);
  impl Wake for Unpark {
    fn wake(self: Arc<Self>) { self.0.unpark(); }
  }
  let (mut future, waker) = (pin!(future), Waker::from(Arc::new(Unpark(thread::current()))));
  loop {
    if let Poll::Ready(result) = future.as_mut().poll(&mut Context::from_waker(&waker)) {
      return result;
    }
    let start = Instant::now();
    thread::park_timeout(BOUND);
    assert!(start.elapsed() < BOUND, "nothing woke the wait");
  }
}

#[test]
fn what_block_on_waited_for_works_in_tasks_after_it() {
  for n in [1, 2] {
    let rt = runtime(n);
    let (listener, mut stream, mut client) = rt.block_on(async {
      let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
      let address = listener.local_addr().unwrap();
      let client = thread::spawn(move || { thread::sleep(SHORT); std::net::TcpStream::connect(address).unwrap() });
      let (mut stream, _) = timeout(BOUND, listener.accept()).await.unwrap().unwrap();
      let mut client = client.join().unwrap();
      assert!(timeout(SHORT, stream.read_u8()).await.is_err());
      client.write_all(b"a").unwrap();
      assert_eq!(timeout(BOUND, stream.read_u8()).await.unwrap().unwrap(), b'a');
      (listener, stream, client)
    });
    // Nobody is in `block_on` now.
    let address = listener.local_addr().unwrap();
    let (tell, told) = mpsc::channel();
    let tell2 = tell.clone();
    drop(rt.handle().spawn(async move { tell.send(stream.read_u8().await.unwrap()).unwrap(); }));
    drop(rt.handle().spawn(async move { listener.accept().await.unwrap(); tell2.send(b'c').unwrap(); }));
    thread::sleep(SHORT);
    client.write_all(b"b").unwrap();
    assert_eq!(told.recv_timeout(BOUND).unwrap(), b'b');
    let _second = std::net::TcpStream::connect(address).unwrap();
    assert_eq!(told.recv_timeout(BOUND).unwrap(), b'c');
  }
}

/// A thread in `block_on`, one without a runtime, and two tasks.
#[test]
fn many_wait_first_at_once() {
  let rt = Arc::new(runtime(2));
  for _ in 0..N_ROUNDS {
    let (ours, theirs) = rt.block_on(async { pair() });
    let (ours, start) = (Arc::new(ours), Arc::new(Barrier::new(3)));
    let (tell, told) = mpsc::channel();
    let threads = [true, false].map(|plainly| {
      let (rt, ours, start, tell) = (rt.clone(), ours.clone(), start.clone(), tell.clone());
      thread::spawn(move || {
        start.wait();
        let byte = if plainly { block_on_plainly(receive(&ours)) } else { rt.block_on(receive_soon(&ours)) };
        tell.send(byte.unwrap()).unwrap();
      })
    });
    start.wait();
    for _ in 0..2 {
      let (ours, tell) = (ours.clone(), tell.clone());
      drop(rt.handle().spawn(async move { tell.send(receive_soon(&ours).await.unwrap()).unwrap() }));
    }
    (0..4).for_each(|i| send(&theirs, i));
    let mut all = [(); 4].map(|()| told.recv_timeout(BOUND).unwrap());
    all.sort();
    assert_eq!(all, [0, 1, 2, 3]);
    threads.into_iter().for_each(|thread| thread.join().unwrap());
  }
}

/// It came after the OS said that there is nothing, and before the socket was registered.
#[test]
fn what_comes_before_the_registration_is_seen() {
  let rt = runtime(1);
  rt.block_on(async {
    for closes in [false, true] {
      let (mut ours, mut theirs) = pair();
      let busy = occupy(rt.handle());
      let mut read = pin!(ours.read_u8());
      assert!(timeout(SHORT, read.as_mut()).await.is_err());
      if closes { drop(theirs) } else { theirs.write_all(b"x").unwrap() }
      drop(busy);
      let result = timeout(BOUND, read).await.expect("nothing woke the wait");
      assert_eq!(result.map_err(|e| e.kind()), if closes { Err(ErrorKind::UnexpectedEof) } else { Ok(b'x') });
    }
  });
}

#[test]
fn a_writer_may_wait_first() {
  let rt = runtime(1);
  let (ours, _theirs) = rt.block_on(async { pair() });
  let busy = occupy(rt.handle());
  thread::scope(|s| {
    let wait = s.spawn(|| block_on_plainly(ours.writable()));
    thread::sleep(SHORT);
    drop(busy);
    wait.join().unwrap().unwrap();
  });
}

/// Otherwise the worker would register whatever has its number now, and the second socket could not be.
#[test]
fn a_socket_that_is_gone_is_not_registered() {
  let rt = runtime(1);
  let std = rt.block_on(async {
    let (ours, theirs) = pair();
    let busy = occupy(rt.handle());
    poll_once(&ours).await;
    let std = ours.into_std().unwrap();
    drop(busy);
    lion::spawn(async {}).await.unwrap();
    (std, theirs)
  });
  let (ours, theirs) = (rt.block_on(async { TcpStream::from_std(std.0) }).unwrap(), std.1);
  thread::scope(|s| {
    s.spawn(|| { thread::sleep(SHORT); send(&theirs, b'x') });
    assert_eq!(rt.block_on(receive_soon(&ours)).unwrap(), b'x');
  });
}

/// The worker had registered it, but nobody asked for that.
#[test]
fn a_registration_that_nobody_took_is_undone() {
  let rt = runtime(1);
  rt.block_on(async {
    let (ours, theirs) = pair();
    poll_once(&ours).await;
    lion::spawn(async {}).await.unwrap();
    let ours = TcpStream::from_std(ours.into_std().unwrap()).unwrap();
    assert!(timeout(SHORT, receive(&ours)).await.is_err());
    send(&theirs, b'x');
    assert_eq!(receive_soon(&ours).await.unwrap(), b'x');
  });
}

/// Epoll does not take a file.
#[test]
#[cfg_attr(miri, ignore)]
fn who_waits_gets_the_error_of_the_os() {
  let file = || StdUdp::from(std::os::fd::OwnedFd::from(std::fs::File::open(std::env::current_exe().unwrap()).unwrap()));
  let one = lion::Runtime::new().unwrap();
  assert_eq!(one.block_on(async { UdpSocket::from_std(file()) }).unwrap_err().kind(), ErrorKind::PermissionDenied);
  drop(one);
  let rt = runtime(2);
  let ours = Arc::new(rt.block_on(async { UdpSocket::from_std(file()) }).unwrap());
  let wait = |ours: Arc<UdpSocket>| async move { timeout(BOUND, ours.readable()).await.unwrap().unwrap_err().kind() };
  for _ in 0..N_ROUNDS {
    let task = rt.handle().spawn(wait(ours.clone()));
    let (a, b) = rt.block_on(async { futures_util::future::join(wait(ours.clone()), wait(ours.clone())).await });
    assert_eq!([a, b, rt.block_on(task).unwrap()], [ErrorKind::PermissionDenied; 3]);
  }
}

#[test]
fn halves_work_on_two_workers() {
  const N: usize = if cfg!(miri) { 1 << 12 } else { 1 << 22 };
  let rt = that_never_steals(2);
  rt.block_on(async {
    let (ours, mut theirs) = pair();
    let (mut reader, mut writer) = ours.into_split();
    let peer = thread::spawn(move || {
      theirs.set_read_timeout(Some(BOUND)).unwrap();
      let mut buffer = vec![0; N];
      theirs.read_exact(&mut buffer).unwrap();
      theirs.write_all(&buffer).unwrap();
    });
    let read = lion::spawn(async move { let mut all = Vec::new(); reader.read_to_end(&mut all).await.unwrap(); (all.len(), thread::current().id()) });
    let write = lion::spawn(async move { writer.write_all(&vec![1; N]).await.unwrap(); thread::current().id() });
    let writer = timeout(BOUND, write).await.unwrap().unwrap();
    let (n, reader) = timeout(BOUND, read).await.unwrap().unwrap();
    assert!(n == N && reader != writer);
    peer.join().unwrap();
  });
}

/// It goes to a worker of its own runtime.
#[test]
fn others_may_wait_for_it() {
  let (rt, other, one) = (runtime(1), runtime(1), lion::Runtime::new().unwrap());
  let check = |wait: &dyn Fn(&TcpStream) -> u8| {
    let (ours, theirs) = rt.block_on(async { pair() });
    thread::scope(|s| {
      s.spawn(|| { thread::sleep(SHORT); send(&theirs, b'x') });
      assert_eq!(wait(&ours), b'x');
    });
  };
  check(&|ours| other.block_on(receive_soon(ours)).unwrap());
  check(&|ours| one.block_on(receive_soon(ours)).unwrap());
  check(&|ours| block_on_plainly(receive(ours)).unwrap());
  check(&|ours| rt.block_on(LocalSet::new().run_until(receive_soon(ours))).unwrap());
  // On a worker of the other one, which is no reason to stay there.
  let (ours, theirs) = rt.block_on(async { pair() });
  let task = other.handle().spawn(async move { (receive_soon(&ours).await.unwrap(), ours) });
  thread::sleep(SHORT);
  send(&theirs, b'x');
  let (x, ours) = rt.block_on(task).unwrap();
  // It must really wait again.
  assert!(rt.block_on(async { timeout(SHORT, receive(&ours)).await }).is_err());
  drop(other);
  send(&theirs, b'y');
  assert_eq!((x, rt.block_on(receive_soon(&ours)).unwrap()), (b'x', b'y'));
}

#[test]
fn the_end_of_its_runtime_is_an_error() {
  let other = runtime(1);
  // Before anybody waits.
  let rt = runtime(2);
  let (ours, _theirs) = rt.block_on(async { pair() });
  drop(rt);
  assert_eq!(other.block_on(receive_soon(&ours)).unwrap_err().kind(), ErrorKind::Other);
  assert_eq!(block_on_plainly(receive(&ours)).unwrap_err().kind(), ErrorKind::Other);
  // While somebody waits for the worker.
  let rt = runtime(1);
  let (ours, _theirs) = rt.block_on(async { pair() });
  let busy = occupy(rt.handle());
  thread::scope(|s| {
    let wait = s.spawn(|| other.block_on(receive_soon(&ours)).unwrap_err().kind());
    thread::sleep(SHORT);
    s.spawn(|| drop(rt));
    thread::sleep(SHORT);
    drop(busy);
    assert_eq!(wait.join().unwrap(), ErrorKind::Other);
  });
}

/// The worker that waits for the closure cannot take it.
#[test]
fn in_block_in_place_another_worker_gets_it() {
  for n in [1, 2] {
    let rt = Arc::new(runtime(n));
    for _ in 0..4 {
      let rt2 = rt.clone();
      let task = rt.handle().spawn(async move {
        let (ours, theirs) = pair();
        let wait = || rt2.block_on(async {
          let first = timeout(SHORT, receive(&ours)).await;
          if n == 1 {
            return assert_eq!(first.unwrap().unwrap_err().kind(), ErrorKind::Unsupported);
          }
          assert!(first.is_err());
          send(&theirs, b'x');
          assert_eq!(receive_soon(&ours).await.unwrap(), b'x');
        });
        block_in_place(wait);
        send(&theirs, b'y');
        assert_eq!(receive_soon(&ours).await.unwrap(), b'y');
      });
      rt.block_on(task).unwrap();
    }
  }
}

/// A worker was asked. Before it answers, a task on it waits for the socket too: there, so the worker registers it at once, or
/// in `block_in_place`, which cannot wait for this worker. Who asked waits on nevertheless.
#[test]
fn a_request_that_is_withdrawn_is_not_forgotten() {
  for in_place in [false, true] {
    let rt = Arc::new(runtime(1));
    let (ours, theirs) = rt.block_on(async { pair() });
    let ours = Arc::new(ours);
    let ((go_on, may_go_on), (tell, told)) = (mpsc::channel(), mpsc::channel());
    let (rt2, ours2) = (rt.clone(), ours.clone());
    drop(rt.handle().spawn(async move {
      may_go_on.recv_timeout(BOUND).unwrap();
      if in_place {
        assert_eq!(block_in_place(|| rt2.block_on(receive_soon(&ours2))).unwrap_err().kind(), ErrorKind::Unsupported);
      } else {
        poll_once(&ours2).await;
      }
      tell.send(()).unwrap();
    }));
    let (send_byte, byte) = mpsc::channel();
    // Not in `block_on`, which looks again every 100 ms.
    drop(thread::spawn(move || send_byte.send(block_on_plainly(receive(&ours)).unwrap()).unwrap()));
    thread::sleep(SHORT);
    go_on.send(()).unwrap();
    told.recv_timeout(BOUND).unwrap();
    thread::sleep(SHORT);
    send(&theirs, b'x');
    assert_eq!(byte.recv_timeout(BOUND).expect("nothing woke the wait"), b'x');
  }
}

/// While one worker is busy, the other one serves the connections of its own tasks.
#[test]
fn a_socket_stays_with_the_worker_of_its_task() {
  for _ in 0..N_ROUNDS.min(10) {
    let rt = that_never_steals(2);
    rt.block_on(async {
      let (tell, told) = mpsc::channel();
      let clients: Vec<_> = (0..4).map(|i| {
        let ((mut ours, theirs), tell) = (pair(), tell.clone());
        drop(lion::spawn(async move {
          while let Ok(byte) = ours.read_u8().await { tell.send((i, byte, thread::current().id())).unwrap(); }
        }));
        theirs
      }).collect();
      let mut worker_of = Vec::new();
      for mut client in &clients {
        client.write_all(b"a").unwrap();
        worker_of.push(told.recv_timeout(BOUND).unwrap().2);
      }
      let (ask, asked) = mpsc::channel();
      let (go_on, may_go_on) = mpsc::channel::<()>();
      drop(lion::spawn(async move { ask.send(thread::current().id()).unwrap(); let _ = may_go_on.recv_timeout(BOUND); }));
      let busy = asked.recv_timeout(BOUND).unwrap();
      let free: Vec<_> = (0..4).filter(|i| worker_of[*i] != busy).collect();
      assert_eq!(free.len(), 2);
      for i in free {
        (&clients[i]).write_all(b"b").unwrap();
        let (from, byte, _) = told.recv_timeout(BOUND / 2).expect("it waits for the busy worker");
        assert_eq!((from, byte), (i, b'b'));
      }
      drop(go_on);
    });
  }
}

/// Its waker runs while the worker parks, when nothing can be registered there.
#[test]
fn a_waker_may_wait_first() {
  struct Waits { future: Mutex<Pin<Box<dyn Future<Output = ()> + Send>>>, is_woken: AtomicBool }
  impl Wake for Waits {
    /// If called in the poll, that is done again.
    fn wake(self: Arc<Self>) {
      let waker = Waker::from(self.clone());
      self.is_woken.store(true, SeqCst);
      while self.is_woken.load(SeqCst) {
        let Ok(mut future) = self.future.try_lock() else { return };
        while self.is_woken.swap(false, SeqCst) {
          let _ = future.as_mut().poll(&mut Context::from_waker(&waker));
        }
      }
    }
  }
  let rt = runtime(1);
  let (tell, told) = mpsc::channel();
  let (first, second) = rt.block_on(rt.handle().spawn(async move {
    let ((a, first), (b, second)) = (pair(), pair());
    let both = async move { tell.send(receive(&a).await.unwrap()).unwrap(); tell.send(receive(&b).await.unwrap()).unwrap() };
    Arc::new(Waits { future: Mutex::new(Box::pin(both)), is_woken: AtomicBool::new(false) }).wake();
    (first, second)
  })).unwrap();
  send(&first, b'a');
  assert_eq!(told.recv_timeout(BOUND).unwrap(), b'a');
  thread::sleep(SHORT);
  send(&second, b'b');
  assert_eq!(told.recv_timeout(BOUND).unwrap(), b'b');
}

/// What needs no wait needs no worker.
#[test]
fn without_a_wait_it_is_not_registered() {
  let rt = runtime(1);
  let _busy = occupy(rt.handle());
  rt.block_on(async {
    let (mut ours, mut theirs) = pair();
    assert_eq!(ours.try_read(&mut [0]).unwrap_err().kind(), ErrorKind::WouldBlock);
    send(&theirs, b'x');
    assert_eq!(timeout(SHORT, ours.read_u8()).await.unwrap().unwrap(), b'x');
    timeout(SHORT, ours.write_all(b"y")).await.unwrap().unwrap();
    theirs.read_exact(&mut [0]).unwrap();
    assert!(timeout(SHORT, ours.ready(Interest::READABLE)).await.is_err());
  });
}
