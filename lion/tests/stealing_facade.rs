//! What a runtime with work stealing shares with the others: options, handles, sockets, nested calls.

use lion::net::{TcpListener, UnixStream};
use lion::runtime::{Builder, Handle, Runtime};
use lion::sync::{mpsc, oneshot};
use lion::task::{self, block_in_place, yield_now};
use lion::time::{sleep, timeout};
use std::future::{pending, Future};
use std::io::Write;
use std::os::unix::net::UnixStream as Peer;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::SeqCst};
use std::sync::{mpsc as std_mpsc, Arc};
use std::thread;
use std::time::{Duration, Instant};

/// Longer under Miri, which is slow.
const LONG: Duration = Duration::from_secs(if cfg!(miri) { 900 } else { 10 });

fn builder(n_workers: usize) -> Builder {
  let mut builder = Builder::new_multi_thread();
  builder.worker_threads(n_workers).work_stealing(true).enable_all();
  builder
}

fn runtime(n_workers: usize) -> Runtime {
  builder(n_workers).build().unwrap()
}

/// Runs `task` on a worker.
fn on_worker<T: Send + 'static>(rt: &Runtime, task: impl Future<Output = T> + Send + 'static) -> T {
  rt.block_on(timeout(LONG, rt.spawn(task))).expect("hangs").unwrap()
}

fn pair() -> (UnixStream, Peer) {
  let (ours, peer) = Peer::pair().unwrap();
  (UnixStream::from_std(ours).unwrap(), peer)
}

fn write_later(mut peer: Peer) -> thread::JoinHandle<Peer> {
  thread::spawn(move || {
    thread::sleep(Duration::from_millis(20));
    peer.write_all(b"x").unwrap();
    peer
  })
}

async fn read(socket: &UnixStream) {
  loop {
    socket.readable().await.unwrap();
    match socket.try_read(&mut [0]) {
      Ok(n) => return assert_eq!(n, 1),
      Err(e) => assert_eq!(e.kind(), std::io::ErrorKind::WouldBlock),
    }
  }
}

/// The only worker is inside the call, so its reactor must work meanwhile. Else this hangs.
#[test]
fn a_nested_call_gets_the_events_of_its_workers_sockets() {
  on_worker(&runtime(1), async {
    let (socket, peer) = pair();
    let peer = write_later(peer);
    block_in_place(|| Handle::current().block_on(read(&socket)));
    let peer = write_later(peer.join().unwrap());
    // In `block_on` itself, and with what it left behind.
    let inside = block_in_place(|| Handle::current().block_on(async {
      sleep(Duration::from_millis(1)).await;
      pair()
    }));
    read(&socket).await;
    let other = write_later(inside.1);
    read(&inside.0).await;
    peer.join().unwrap();
    other.join().unwrap();
  });
}

/// The same for the thread of `block_on`, which is no worker.
#[test]
fn a_nested_call_in_block_on_gets_the_events_of_its_sockets() {
  runtime(1).block_on(async {
    let (socket, peer) = pair();
    let peer = write_later(peer);
    block_in_place(|| Handle::current().block_on(read(&socket)));
    peer.join().unwrap();
  });
}

/// Another worker takes the task that the call waits for.
#[test]
fn a_nested_call_waits_for_a_task_that_another_worker_takes() {
  let result = on_worker(&runtime(2), async {
    let task = lion::spawn(async { 5 });
    block_in_place(|| Handle::current().block_on(task)).unwrap()
  });
  assert_eq!(result, 5);
}

/// The socket is no worker's, and nothing on a worker waits for it.
#[test]
#[cfg_attr(miri, ignore = "slow under Miri")]
fn a_listener_of_one_block_on_works_in_other_calls() {
  let rt = runtime(1);
  let listener = rt.block_on(TcpListener::bind("127.0.0.1:0")).unwrap();
  let address = listener.local_addr().unwrap();
  let connect = || thread::spawn(move || {
    thread::sleep(Duration::from_millis(20));
    std::net::TcpStream::connect(address).unwrap()
  });
  let accept = || async { timeout(LONG, listener.accept()).await.expect("hangs").unwrap() };
  for _ in 0..3 {
    let peer = connect();
    rt.handle().block_on(accept());
    peer.join().unwrap();
    let peer = connect();
    rt.block_on(accept());
    peer.join().unwrap();
    let handle = rt.handle();
    thread::scope(|scope| {
      let peer = connect();
      scope.spawn(|| handle.block_on(accept())).join().unwrap();
      peer.join().unwrap();
    });
  }
}

/// It moves to the worker, whose reactor is polled also while nobody calls `block_on`.
#[test]
fn a_socket_of_block_on_works_in_a_task_later() {
  let rt = runtime(2);
  let (socket, peer) = rt.block_on(async { pair() });
  let (done, ended) = std_mpsc::channel();
  rt.spawn(async move {
    read(&socket).await;
    done.send(()).unwrap();
  });
  let peer = write_later(peer);
  ended.recv_timeout(LONG).expect("the event was lost");
  peer.join().unwrap();
}

#[test]
fn tasks_have_ids_can_be_aborted_and_are_counted() {
  let rt = runtime(2);
  let first = rt.spawn(async {
    let id = task::id();
    yield_now().await;
    assert_eq!(block_in_place(task::id), id);
    id
  });
  let id = first.id();
  assert_eq!(rt.block_on(first).unwrap(), id);

  struct NoteDrop(Arc<AtomicBool>);
  impl Drop for NoteDrop {
    fn drop(&mut self) {
      self.0.store(true, SeqCst);
    }
  }
  let is_dropped = Arc::new(AtomicBool::new(false));
  let note = NoteDrop(is_dropped.clone());
  let waiting = rt.spawn(async move {
    let _note = note;
    pending::<()>().await
  });
  assert_eq!(rt.metrics().num_workers(), 2);
  assert_eq!(rt.metrics().num_alive_tasks(), 1);
  assert_eq!(rt.block_on(async { lion::runtime::Handle::current().metrics().num_workers() }), 2);
  waiting.abort();
  assert!(rt.block_on(waiting).unwrap_err().is_cancelled());
  assert!(is_dropped.load(SeqCst));
  assert_eq!(rt.metrics().num_alive_tasks(), 0);

  let panicked = rt.block_on(rt.spawn(async { std::panic::panic_any(7) })).unwrap_err();
  assert_eq!(*panicked.into_panic().downcast::<i32>().unwrap(), 7);
}

/// It would keep the only worker for ever without a budget.
#[test]
fn a_task_that_is_always_ready_gives_way() {
  let rt = runtime(1);
  let stop = Arc::new(AtomicBool::new(false));
  let s = stop.clone();
  let greedy = rt.spawn(async move {
    let (to, mut from) = mpsc::channel(1);
    while !s.load(SeqCst) {
      to.send(()).await.unwrap();
      from.recv().await.unwrap();
    }
  });
  rt.spawn(async move { stop.store(true, SeqCst) });
  rt.block_on(timeout(LONG, greedy)).expect("it did not give way").unwrap();
}

#[test]
fn blocking_calls_need_block_in_place() {
  let panics = on_worker(&runtime(1), async {
    let (_to, from) = oneshot::channel::<()>();
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| from.blocking_recv())).is_err()
  });
  assert!(panics);
  let got = on_worker(&runtime(1), async {
    let (to, from) = oneshot::channel();
    let sender = thread::spawn(move || to.send(3).unwrap());
    let got = block_in_place(|| from.blocking_recv()).unwrap();
    sender.join().unwrap();
    got
  });
  assert_eq!(got, 3);
}

#[test]
fn the_options_for_threads_count() {
  let (n_started, n_stopped) = (Arc::new(AtomicUsize::new(0)), Arc::new(AtomicUsize::new(0)));
  let (started, stopped) = (n_started.clone(), n_stopped.clone());
  let rt = builder(3)
    .thread_name("mine")
    .event_interval(1)
    .on_thread_start(move || drop(started.fetch_add(1, SeqCst)))
    .on_thread_stop(move || drop(stopped.fetch_add(1, SeqCst)))
    .build()
    .unwrap();
  let name = on_worker(&rt, async { thread::current().name().map(str::to_owned) });
  assert_eq!(name.as_deref(), Some("mine"));
  drop(rt);
  assert_eq!((n_started.load(SeqCst), n_stopped.load(SeqCst)), (3, 3));
}

/// One worker is in a long poll. The tasks go when it is over, by the hand of the last worker.
#[test]
fn shutdown_waits_no_longer_than_asked() {
  for limit in [Duration::ZERO, Duration::from_millis(50)] {
    let rt = runtime(2);
    let (go, wait) = std_mpsc::channel::<()>();
    let (busy, is_busy) = std_mpsc::channel();
    let long = rt.spawn(async move {
      busy.send(()).unwrap();
      let _ = wait.recv();
    });
    let waiting = rt.spawn(pending::<()>());
    is_busy.recv_timeout(LONG).unwrap();
    let start = Instant::now();
    rt.shutdown_timeout(limit);
    assert!(start.elapsed() >= limit);
    assert!(!long.is_finished() && !waiting.is_finished());
    go.send(()).unwrap();
    let one = lion::Runtime::new().unwrap();
    one.block_on(timeout(LONG, long)).expect("hangs").unwrap();
    assert!(one.block_on(timeout(LONG, waiting)).expect("not dropped").unwrap_err().is_cancelled());
  }
}

/// Dropping it there panics, but this does not wait.
#[test]
fn shutdown_in_the_runtimes_own_task() {
  let rt = lion::StealingRuntime::new(2).unwrap();
  let handle = rt.handle().clone();
  let waiting = handle.spawn(pending::<()>());
  let ending = handle.spawn(async move { rt.shutdown_timeout(Duration::ZERO) });
  let one = lion::Runtime::new().unwrap();
  one.block_on(timeout(LONG, ending)).expect("hangs").unwrap();
  assert!(one.block_on(timeout(LONG, waiting)).expect("not dropped").unwrap_err().is_cancelled());
}
