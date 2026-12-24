//! Workers without tasks take those of others. Then a task may wait for a timer or a socket of a worker that it has left.

use futures_util::future::BoxFuture;
use futures_util::stream::{FuturesUnordered, StreamExt};
use lion::net::TcpStream;
use lion::runtime::{Builder, MultiRuntime, RuntimeInstance};
use lion::task::{spawn_local, yield_now, LocalSet};
use lion::time::{sleep, timeout};
use std::future::{poll_fn, Future};
use std::io::{Read, Write};
use std::pin::pin;
use std::sync::{mpsc, Arc, Mutex};
use std::task::Poll;
use std::thread::{self, ThreadId};
use std::time::{Duration, Instant};

const BOUND: Duration = Duration::from_secs(if cfg!(miri) { 1000 } else { 10 });
const SHORT: Duration = Duration::from_millis(20);

fn here() -> ThreadId {
  thread::current().id()
}

/// Goes on once another worker has stolen the task that calls this. Its own worker is kept busy until the task runs again.
async fn hop() {
  let from = here();
  let start = Instant::now();
  while here() == from {
    assert!(start.elapsed() < BOUND, "nobody steals");
    let (go_on, may_go_on) = mpsc::channel::<()>();
    // May be stolen instead. Then again.
    drop(lion::spawn(async move { let _ = may_go_on.recv_timeout(BOUND); }));
    yield_now().await;
    drop(go_on);
  }
}

/// Polls `future` once, lets the task be stolen `n` times, and polls `future` again only when something wakes the task after that. `moved`
/// is told when it waits.
async fn moves_while_it_waits<T>(future: impl Future<Output = T>, n: usize, moved: mpsc::Sender<()>) -> T {
  let mut future = pin!(future);
  let first = poll_fn(|cx| Poll::Ready(future.as_mut().poll(cx))).await;
  assert!(first.is_pending(), "it did not have to wait");
  for _ in 0..n { hop().await; }
  let mut is_first = true;
  poll_fn(|cx| {
    if std::mem::replace(&mut is_first, false) {
      moved.send(()).unwrap();
      return Poll::Pending;
    }
    future.as_mut().poll(cx)
  }).await
}

fn on_worker<T: Send + 'static>(n_workers: usize, future: impl Future<Output = T> + Send + 'static) -> T {
  let rt = MultiRuntime::new(n_workers).unwrap();
  let task = rt.handle().spawn(future);
  rt.block_on(async { timeout(BOUND, task).await.expect("nothing woke it").unwrap() })
}

/// To be called with a runtime.
fn pair() -> (TcpStream, std::net::TcpStream) {
  let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
  let ours = std::net::TcpStream::connect(listener.local_addr().unwrap()).unwrap();
  ours.set_nonblocking(true).unwrap();
  (TcpStream::from_std(ours).unwrap(), listener.accept().unwrap().0)
}

/// Once told, does `f` after a pause.
fn later(moved: mpsc::Receiver<()>, f: impl FnOnce() + Send + 'static) {
  drop(thread::spawn(move || {
    // Else the task has failed.
    if moved.recv_timeout(BOUND).is_ok() {
      thread::sleep(SHORT);
      f();
    }
  }));
}

#[test]
fn a_busy_worker_loses_its_tasks() {
  let run = |builder: &mut Builder| {
    let RuntimeInstance::Multi(rt) = builder.build().unwrap() else { unreachable!() };
    rt.block_on(rt.handle().spawn(async {
      let (tell, told) = mpsc::channel();
      for _ in 0..20 {
        let tell = tell.clone();
        drop(lion::spawn(async move { tell.send(here()).unwrap() }));
      }
      // Without a pause: this worker can run none of them.
      let wait = Duration::from_millis(if cfg!(miri) { 20_000 } else { 1_000 });
      let mut who = Vec::new();
      while who.len() < 20 {
        let Ok(id) = told.recv_timeout(wait) else { break };
        who.push(id);
      }
      assert!(!who.contains(&here()));
      who.len()
    })).unwrap()
  };
  assert_eq!(run(Builder::new_multi_thread().worker_threads(2)), 20);
  assert_eq!(run(Builder::new_multi_thread().worker_threads(3).steal_limit(1)), 20);
  assert_eq!(run(Builder::new_multi_thread().worker_threads(2).never_steal()), 0);
}

#[test]
#[should_panic(expected = "steal_limit must be > 0")]
fn a_limit_of_0_panics() {
  Builder::new_multi_thread().steal_limit(0);
}

#[test]
fn a_timer_of_the_old_worker_wakes() {
  for n in [1, 2] {
    on_worker(3, async move {
      let (moved, _is_moved) = mpsc::channel();
      let start = Instant::now();
      let wait = 2 * SHORT + n as u32 * Duration::from_millis(250);
      moves_while_it_waits(sleep(wait), n, moved).await;
      assert!(start.elapsed() >= wait);
      // Set again at the new worker.
      sleep(SHORT).await;
    });
  }
}

/// The task polls only the future that was woken, so it never polls the timer at the new worker before it is due.
#[test]
fn a_timer_that_is_not_polled_again_wakes() {
  let order = on_worker(3, async {
    let mut all: FuturesUnordered<BoxFuture<'static, &str>> = FuturesUnordered::new();
    all.push(Box::pin(async { sleep(Duration::from_millis(700)).await; "timer" }));
    all.push(Box::pin(async { hop().await; hop().await; "hops" }));
    let mut order = Vec::new();
    while let Some(name) = all.next().await { order.push(name); }
    order
  });
  assert!(cfg!(miri) || order == ["hops", "timer"], "{order:?}");
}

#[test]
fn a_socket_of_the_old_worker_can_be_read() {
  for n in [1, 2] {
    on_worker(3, async move {
      let (mut ours, mut theirs) = pair();
      let (moved, is_moved) = mpsc::channel();
      let mut client = theirs.try_clone().unwrap();
      later(is_moved, move || client.write_all(b"x").unwrap());
      assert_eq!(moves_while_it_waits(ours.read_u8_(), n, moved).await, b'x');
      // Waits at the new worker for the socket of the old one.
      let wait = later_write(&mut theirs);
      assert_eq!(ours.read_u8_().await, b'y');
      wait.join().unwrap();
    });
  }
}

fn later_write(theirs: &mut std::net::TcpStream) -> thread::JoinHandle<()> {
  let mut theirs = theirs.try_clone().unwrap();
  thread::spawn(move || { thread::sleep(SHORT); theirs.write_all(b"y").unwrap() })
}

/// `AsyncReadExt::read_u8`, unwrapped.
trait ReadByte { fn read_u8_(&mut self) -> impl Future<Output = u8> + Send; }
impl ReadByte for TcpStream {
  async fn read_u8_(&mut self) -> u8 {
    lion::io::AsyncReadExt::read_u8(self).await.unwrap()
  }
}

#[test]
fn a_socket_of_the_old_worker_can_be_written() {
  const N: usize = 1 << 24;
  for n in [1, 2] {
    on_worker(3, async move {
      let (mut ours, mut theirs) = pair();
      let (moved, is_moved) = mpsc::channel();
      let (tell, told) = mpsc::channel();
      later(is_moved, move || {
        let mut all = Vec::new();
        theirs.read_to_end(&mut all).unwrap();
        tell.send(all.len()).unwrap();
      });
      // More than fits, so it has to wait. When it goes on, it waits again and again, now from the new worker.
      let data = vec![1; N];
      moves_while_it_waits(async { lion::io::AsyncWriteExt::write_all(&mut ours, &data).await.unwrap() }, n, moved).await;
      drop(ours);
      assert_eq!(told.recv_timeout(BOUND).unwrap(), N);
    });
  }
}

/// A socket whose wait is not polled again, as for the timer above.
#[test]
fn a_socket_that_is_not_polled_again_wakes() {
  on_worker(3, async {
    let (mut ours, theirs) = pair();
    let (moved, is_moved) = mpsc::channel::<()>();
    let mut client = theirs.try_clone().unwrap();
    later(is_moved, move || client.write_all(b"x").unwrap());
    let mut all: FuturesUnordered<BoxFuture<'static, u8>> = FuturesUnordered::new();
    all.push(Box::pin(async move { ours.read_u8_().await }));
    all.push(Box::pin(async move { hop().await; hop().await; moved.send(()).unwrap(); 0 }));
    assert_eq!((all.next().await, all.next().await), (Some(0), Some(b'x')));
  });
}

/// They wait in the queue of the thread that is in `block_on`, whose table has no other worker. All workers look for tasks meanwhile.
#[test]
fn local_tasks_never_move() {
  const N: usize = if cfg!(miri) { 4 } else { 40 };
  let who = Arc::new(Mutex::new(Vec::new()));
  let task = |who: &Arc<Mutex<Vec<ThreadId>>>| {
    let who = who.clone();
    async move {
      for i in 0..5 {
        who.lock().unwrap().push(here());
        if i == 2 { sleep(Duration::from_millis(1)).await } else { yield_now().await }
      }
    }
  };
  let rt = MultiRuntime::new(3).unwrap();
  let set = LocalSet::new();
  rt.block_on(set.run_until(async {
    // Keep the workers awake.
    let busy: Vec<_> = (0..3).map(|_| rt.handle().spawn(async { for _ in 0..200 { yield_now().await } })).collect();
    let tasks: Vec<_> = (0..N).flat_map(|_| [spawn_local(task(&who)), set.spawn_local(task(&who))]).collect();
    // They wait while this thread is busy. A worker that steals them would have the time.
    thread::sleep(Duration::from_millis(150));
    for task in tasks.into_iter().chain(busy) { task.await.unwrap(); }
  }));
  let who = who.lock().unwrap();
  assert!(who.len() == 2 * N * 5 && who.iter().all(|id| *id == here()));
}

/// Each task goes on at some worker, never at two at once, through yields, timers and messages.
#[test]
fn nothing_is_lost_while_all_steal() {
  let (n_tasks, n_rounds) = if cfg!(miri) { (6, 3) } else { (400, 60) };
  let rt = MultiRuntime::new(4).unwrap();
  let all = rt.block_on(rt.handle().spawn(async move {
    let mut threads = std::collections::HashSet::new();
    // All start on one worker.
    let tasks: Vec<_> = (0..n_tasks).map(|i| lion::spawn(async move {
      let mut threads = Vec::new();
      let (to, mut from) = lion::sync::mpsc::channel(1);
      let echo = lion::spawn(async move { for k in 0..n_rounds { to.send(k).await.unwrap(); } });
      for k in 0..n_rounds {
        assert_eq!(from.recv().await, Some(k));
        if (i + k) % 20 == 0 { sleep(Duration::from_millis(1)).await } else { yield_now().await }
        threads.push(here());
      }
      echo.await.unwrap();
      threads
    })).collect();
    for task in tasks { threads.extend(timeout(BOUND, task).await.expect("a task got lost").unwrap()); }
    threads.len()
  }));
  assert!(cfg!(miri) || all.unwrap() > 1);
}

