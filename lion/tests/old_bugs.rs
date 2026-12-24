//! Bugs that Lion once had, or has still: those are ignored here and are in
//! `TCB_and_limitations.md` as known problems. Each runs in a process of its own, as some hang.

use futures_util::stream::{FuturesUnordered, StreamExt};
use lion::io::{AsyncReadExt, AsyncWriteExt};
use lion::net::{TcpListener, TcpStream, UdpSocket};
use lion::runtime::Runtime;
use lion::sync::{broadcast, mpsc, oneshot, watch, Notify, Semaphore};
use lion::time::sleep;
use std::future::{poll_fn, Future};
use std::io::Write;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::sync::atomic::{AtomicBool, Ordering::SeqCst};
use std::sync::{mpsc as std_mpsc, Arc};
use std::task::{Context, Poll, RawWaker, RawWakerVTable, Waker};
use std::time::{Duration, Instant};

const SHORT: Duration = Duration::from_millis(50);
const LONG: Duration = Duration::from_secs(5);

type Check = Result<(), String>;

fn check(is_right: bool, wrong: impl Into<String>) -> Check {
  if is_right { Ok(()) } else { Err(wrong.into()) }
}

fn run<T>(future: impl Future<Output = T>) -> T {
  Runtime::new().unwrap().block_on(future)
}

async fn tcp_pair() -> (TcpStream, std::net::TcpStream) {
  let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
  let ours = std::net::TcpStream::connect(listener.local_addr().unwrap()).unwrap();
  (TcpStream::from_std(ours).unwrap(), listener.accept().unwrap().0)
}

fn socket_in_futures_unordered() -> Check {
  run(async {
    let (mut ours, mut theirs) = tcp_pair().await;
    let mut set = FuturesUnordered::from_iter([async move { ours.read_u8().await.unwrap() }]);
    std::thread::spawn(move || {
      std::thread::sleep(SHORT);
      theirs.write_all(b"x").unwrap();
      std::thread::sleep(2 * LONG);
    });
    check(set.next().await == Some(b'x'), "wrong byte")
  })
}

fn yield_in_futures_unordered() -> Check {
  run(async {
    let mut set = FuturesUnordered::from_iter([lion::task::yield_now()]);
    check(set.next().await.is_some(), "no output")
  })
}

fn request_queued_when_the_receiver_goes() -> Check {
  run(async {
    let (tx, rx) = mpsc::channel(4);
    let (request, answer) = oneshot::channel::<()>();
    check(tx.send(request).await.is_ok(), "not sent")?;
    drop(rx);
    check(answer.await.is_err(), "an answer")
  })
}

fn panic_in_a_task() -> Check {
  let task = || run(async { lion::spawn(async { panic!("expected") }).await.is_err() });
  match catch_unwind(task) {
    Ok(is_error) => check(is_error, "the handle gives no error"),
    Err(_) => Err("the task's panic left `block_on`".into()),
  }
}

fn handle_of_a_dropped_runtime() -> Check {
  let task = {
    let first = Runtime::new().unwrap();
    first.block_on(async { lion::spawn(sleep(100 * LONG)) })
  };
  run(async { check(task.await.is_err(), "the task ended well") })
}

/// With one thread. With more, each thread's own queue is lost.
fn panic_in_a_blocking_closure() -> Check {
  std::env::set_var("LION_BLOCKING_THREADS", "1");
  run(async {
    drop(lion::spawn_blocking(|| panic!("expected")));
    sleep(SHORT).await;
    check(matches!(lion::spawn_blocking(|| 5).await, Ok(5)), "wrong output")
  })
}

/// The third closure is given to the busy thread, though the other one is idle.
fn blocking_closure_waits_for_a_later_one() -> Check {
  std::env::set_var("LION_BLOCKING_THREADS", "2");
  run(async {
    let (tx, rx) = std_mpsc::channel();
    let first = lion::spawn_blocking(move || rx.recv().unwrap());
    lion::spawn_blocking(|| ()).await.unwrap();
    let third = lion::spawn_blocking(move || tx.send(()).unwrap());
    third.await.unwrap();
    check(first.await.is_ok(), "no output")
  })
}

fn data_and_end_in_one_event() -> Check {
  run(async {
    let (mut ours, mut theirs) = tcp_pair().await;
    // Runs once `ours` waits, and keeps the reactor away until all has come.
    drop(lion::spawn(async move {
      theirs.write_all(b"hello").unwrap();
      drop(theirs);
      std::thread::sleep(SHORT);
    }));
    let mut buf = [0; 100];
    check(ours.read(&mut buf).await.unwrap() == 5, "wrong length")?;
    check(ours.read(&mut buf).await.unwrap() == 0, "no end")
  })
}

fn two_tasks_accept() -> Check {
  run(async {
    let listener = Arc::new(TcpListener::bind("127.0.0.1:0").await.unwrap());
    let address = listener.local_addr().unwrap();
    let accepts: Vec<_> = (0..2)
      .map(|_| lion::spawn({ let listener = listener.clone(); async move { listener.accept().await.is_ok() } }))
      .collect();
    std::thread::spawn(move || {
      let mut streams = Vec::new();
      for _ in 0..2 {
        std::thread::sleep(SHORT);
        streams.push(std::net::TcpStream::connect(address).unwrap());
      }
      std::thread::sleep(2 * LONG);
    });
    for accept in accepts {
      check(accept.await.unwrap(), "not accepted")?;
    }
    Ok(())
  })
}

fn recv_after_close() -> Check {
  run(async {
    let (_tx, mut rx) = mpsc::channel::<()>(1);
    rx.close();
    check(rx.recv().await.is_none(), "a value")
  })
}

fn two_borrows_of_a_watch() -> Check {
  let (_tx, rx) = watch::channel(5);
  let (a, b) = (rx.borrow(), rx.borrow());
  check(*a + *b == 10, "wrong value")
}

fn notify_waiters_before_the_first_poll() -> Check {
  run(async {
    let notify = Notify::new();
    let notified = notify.notified();
    notify.notify_waiters();
    notified.await;
    Ok(())
  })
}

fn two_runtimes_spawn() -> Check {
  let (first, _second) = (Runtime::new().unwrap(), Runtime::new().unwrap());
  check(first.block_on(async { lion::spawn(async { 3 }).await.unwrap() }) == 3, "wrong output")
}

/// The timer went to the second one's reactor.
fn two_runtimes_sleep() -> Check {
  let (first, _second) = (Runtime::new().unwrap(), Runtime::new().unwrap());
  let start = Instant::now();
  (0..5).for_each(|_| first.block_on(sleep(Duration::from_millis(5))));
  check(start.elapsed() < Duration::from_millis(250), format!("5 sleeps of 5 ms took {:?}", start.elapsed()))
}

fn two_runtimes_one_dropped() -> Check {
  let (first, second) = (Runtime::new().unwrap(), Runtime::new().unwrap());
  drop(second);
  let spawns = || first.block_on(async { lion::spawn(async { 3 }).await.unwrap() });
  check(matches!(catch_unwind(AssertUnwindSafe(spawns)), Ok(3)), "`spawn` panicked")
}

fn sleep_ends_early() -> Check {
  run(async {
    let asked = Duration::from_micros(3500);
    let mut shortest = LONG;
    for _ in 0..100 {
      let start = Instant::now();
      sleep(asked).await;
      shortest = shortest.min(start.elapsed());
    }
    check(shortest >= asked, format!("a sleep of {asked:?} took {shortest:?}"))
  })
}

fn first_tick() -> Check {
  run(async {
    let start = Instant::now();
    lion::time::interval(Duration::from_millis(500)).tick().await;
    check(start.elapsed() < Duration::from_millis(250), format!("it came after {:?}", start.elapsed()))
  })
}

fn poll_read_ready_spins() -> Check {
  run(async {
    let (mut ours, mut theirs) = tcp_pair().await;
    std::thread::spawn(move || {
      std::thread::sleep(4 * SHORT);
      theirs.write_all(b"x").unwrap();
      std::thread::sleep(LONG);
    });
    let n_polls = lion::spawn(async move {
      // The first read finds that nothing is there.
      let mut byte = [0; 1];
      let mut buf = lion::io::ReadBuf::new(&mut byte);
      poll_fn(|cx| {
        let read = lion::io::AsyncRead::poll_read(std::pin::Pin::new(&mut ours), cx, &mut buf);
        assert!(read.is_pending());
        Poll::Ready(())
      })
      .await;
      let mut n_polls = 0;
      poll_fn(|cx| { n_polls += 1; ours.poll_read_ready(cx) }).await.unwrap();
      n_polls
    });
    let n_polls = n_polls.await.unwrap();
    check(n_polls < 10, format!("{n_polls} polls in {:?}", 4 * SHORT))
  })
}

/// A type of the user says which addresses there are.
struct Addresses(Vec<std::net::SocketAddr>, std_mpsc::Sender<std::thread::ThreadId>);

impl lion::net::ToSocketAddrs for Addresses {
  type Iter = std::vec::IntoIter<std::net::SocketAddr>;

  fn to_socket_addrs(&self) -> std::io::Result<Self::Iter> {
    self.1.send(std::thread::current().id()).unwrap();
    Ok(self.0.clone().into_iter())
  }
}

fn connect_tries_all_addresses() -> Check {
  let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
  // Bound but not listening, so that nobody else gets it: a connection is refused.
  let refusing = lion::net::TcpSocket::new_v4().unwrap();
  refusing.bind("127.0.0.1:0".parse().unwrap()).unwrap();
  let addresses = vec![refusing.local_addr().unwrap(), listener.local_addr().unwrap()];
  let result = run(TcpStream::connect(Addresses(addresses, std_mpsc::channel().0)));
  result.map(|_| ()).map_err(|e| format!("the second address listens, but: {e}"))
}

/// Names go the same way: `str` calls `std`'s lookup in `to_socket_addrs`.
fn names_are_looked_up_off_the_thread() -> Check {
  let (tx, rx) = std_mpsc::channel();
  run(async { drop(TcpListener::bind(Addresses(vec!["127.0.0.1:0".parse().unwrap()], tx)).await) });
  check(rx.recv().unwrap() != std::thread::current().id(), "the lookup blocks the runtime's thread")
}

fn dropped_write_half() -> Check {
  run(async {
    let (ours, theirs) = tcp_pair().await;
    let mut theirs = TcpStream::from_std(theirs).unwrap();
    let (_read, mut write) = ours.into_split();
    write.write_all(b"x").await.unwrap();
    drop(write);
    let mut all = Vec::new();
    theirs.read_to_end(&mut all).await.unwrap();
    check(all == b"x", "wrong data")
  })
}

fn notify_one_twice() -> Check {
  run(async {
    let notify = Notify::new();
    notify.notify_one();
    notify.notify_one();
    notify.notified().await;
    let second = lion::time::timeout(SHORT, notify.notified()).await;
    check(second.is_err(), "both permits were kept")
  })
}

fn watch_without_receivers() -> Check {
  let (tx, rx) = watch::channel(0);
  drop(rx);
  check(tx.send(1).is_err(), "`send` says it worked")
}

fn broadcast_without_receivers() -> Check {
  let (tx, rx) = broadcast::channel(2);
  let _tx2 = tx.clone();
  let n = tx.receiver_count();
  drop(rx);
  check(tx.send(1).is_err() && n == 1, format!("`send` says it worked; {n} receivers instead of 1"))
}

fn flavor_is_ignored() -> Check {
  #[lion::main(flavor = "multi_thread", worker_threads = 3)]
  async fn n_threads() -> usize {
    std::fs::read_dir("/proc/self/task").unwrap().count()
  }
  let n = n_threads();
  check(n >= 3, format!("{n} threads instead of at least 3"))
}

type Code = Arc<dyn Fn() + Send + Sync>;
static TABLE: RawWakerVTable = RawWakerVTable::new(
  |p| { let c = unsafe { &*p.cast::<Code>() }; c(); RawWaker::new(Box::into_raw(Box::new(c.clone())).cast(), &TABLE) },
  |p| unsafe { drop(Box::from_raw(p.cast_mut().cast::<Code>())) }, |_| (),
  |p| unsafe { drop(Box::from_raw(p.cast_mut().cast::<Code>())) });
fn waker_clone_uses_the_semaphore() -> Check {
  let s = Arc::new(Semaphore::new(0));
  let s2 = s.clone();
  let code: Code = Arc::new(move || { s2.available_permits(); });
  let w = unsafe { Waker::from_raw(RawWaker::new(Box::into_raw(Box::new(code)).cast(), &TABLE)) };
  let mut a = Box::pin(s.acquire());
  let pending = a.as_mut().poll(&mut Context::from_waker(&w)).is_pending();
  check(pending, "ready")
}
struct Loud(broadcast::Sender<Loud>);
impl Clone for Loud { fn clone(&self) -> Self { self.0.receiver_count(); Loud(self.0.clone()) } }
fn broadcast_value_with_its_own_sender() -> Check {
  let (tx, mut rx) = broadcast::channel(2);
  let _ = tx.send(Loud(tx.clone()));
  run(async { check(rx.recv().await.is_ok(), "no value") })
}
fn broadcast_keeps_a_value_all_have_seen() -> Check {
  let (tx, mut rx) = broadcast::channel(2);
  let v = Arc::new(());
  let _ = tx.send(v.clone());
  run(async { drop(rx.recv().await) });
  check(Arc::strong_count(&v) == 1, "the channel still has it")
}
fn task_of_several_threads_without_block_on() -> Check {
  let rt = lion::runtime::MultiRuntime::new(3).unwrap();
  let (tx, rx) = std_mpsc::channel();
  for i in 0..3 { let tx = tx.clone(); drop(rt.handle().spawn(async move { tx.send(i).unwrap() })); }
  drop(tx);
  std::thread::sleep(Duration::from_millis(300));
  check(rx.try_iter().count() == 3, "one of three tasks never runs")
}
fn read_after_the_runtime_ended() -> Check {
  let l = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
  let c = std::net::TcpStream::connect(l.local_addr().unwrap()).unwrap();
  let mut theirs = l.accept().unwrap().0;
  let first = Runtime::new().unwrap();
  let mut ours = first.block_on(async { TcpStream::from_std(c).unwrap() });
  drop(first);
  std::thread::spawn(move || { std::thread::sleep(Duration::from_millis(100)); theirs.write_all(b"x").unwrap(); std::thread::sleep(Duration::from_secs(9)) });
  run(async { let _ = ours.read_u8().await; Ok(()) })
}
fn udp_refused() -> Check {
  let gone = std::net::UdpSocket::bind("127.0.0.1:0").unwrap().local_addr().unwrap();
  let s = std::net::UdpSocket::bind("127.0.0.1:0").unwrap();
  s.connect(gone).unwrap();
  let s2 = s.try_clone().unwrap();
  run(async {
    let s = UdpSocket::from_std(s).unwrap();
    std::thread::spawn(move || { std::thread::sleep(Duration::from_millis(100)); s2.send(b"x").unwrap(); });
    check(s.recv_from(&mut [0; 9]).await.is_err(), "no error")
  })
}
fn try_io_of_a_write_stops_a_read() -> Check {
  let l = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
  let c = std::net::TcpStream::connect(l.local_addr().unwrap()).unwrap();
  let mut theirs = l.accept().unwrap().0;
  run(async {
    let mut ours = TcpStream::from_std(c).unwrap();
    theirs.write_all(b"xy").unwrap();
    check(ours.read_u8().await.unwrap() == b'x', "wrong")?;
    lion::time::sleep(Duration::from_millis(20)).await;
    let _ = ours.try_io(0u8, || Err::<(), _>(std::io::ErrorKind::WouldBlock.into()));
    check(ours.read_u8().await.unwrap() == b'y', "wrong")
  })
}
static SPAWNED: AtomicBool = AtomicBool::new(false);
fn spawn_in_a_thread_local_destructor() -> Check {
  struct D(#[allow(dead_code)] Runtime);
  impl Drop for D { fn drop(&mut self) { SPAWNED.store(std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| self.0.block_on(async { drop(lion::spawn(async {})) }))).is_ok(), SeqCst) } }
  thread_local!(static T: std::cell::RefCell<Option<D>> = const { std::cell::RefCell::new(None) });
  std::thread::spawn(|| { T.with(|t| *t.borrow_mut() = Some(D(Runtime::new().unwrap()))) }).join().unwrap();
  check(SPAWNED.load(SeqCst), "spawn panics there")
}

/// Runs this program again for this one test, and there the case itself.
fn in_own_process(name: &str, case: fn() -> Check) {
  const IS_INNER: &str = "LION_OLD_BUG";
  if std::env::var_os(IS_INNER).is_some() {
    let result = case();
    println!("{}", match &result { Ok(()) => "right".into(), Err(wrong) => format!("wrong: {wrong}") });
    // Not as a test that ends: a thread or a runtime may still hang.
    std::process::exit(result.is_err() as i32);
  }
  let mut child = std::process::Command::new(std::env::current_exe().unwrap())
    .args(["--exact", name, "--include-ignored", "--nocapture"])
    .env(IS_INNER, "1")
    .spawn()
    .unwrap();
  let start = Instant::now();
  while start.elapsed() < 2 * LONG {
    if let Some(status) = child.try_wait().unwrap() {
      assert!(status.success(), "see above");
      return;
    }
    std::thread::sleep(Duration::from_millis(5));
  }
  child.kill().unwrap();
  child.wait().unwrap();
  panic!("hangs");
}

macro_rules! tests {
  ($($(#[$known:meta])* $name:ident)*) => {
    mod test {
      $(#[test] $(#[$known])* fn $name() { super::in_own_process(concat!("test::", stringify!($name)), super::$name) })*
    }
  };
}

tests! {
  socket_in_futures_unordered
  yield_in_futures_unordered
  request_queued_when_the_receiver_goes
  #[ignore = "known problem: the panic leaves `block_on`"]
  panic_in_a_task
  #[ignore = "known problem: its task never runs"]
  handle_of_a_dropped_runtime
  #[ignore = "known problem: its handle, and the closures after it, wait for ever"]
  panic_in_a_blocking_closure
  #[ignore = "known problem: hangs with a free thread"]
  blocking_closure_waits_for_a_later_one
  data_and_end_in_one_event
  #[ignore = "known problem: one is never woken"]
  two_tasks_accept
  recv_after_close
  two_borrows_of_a_watch
  notify_waiters_before_the_first_poll
  two_runtimes_spawn
  two_runtimes_sleep
  two_runtimes_one_dropped
  sleep_ends_early
  first_tick
  #[ignore = "known problem: polls without a pause"]
  poll_read_ready_spins
  #[ignore = "known problem: it tries only the first"]
  connect_tries_all_addresses
  #[ignore = "known problem: the lookup blocks the runtime"]
  names_are_looked_up_off_the_thread
  #[ignore = "known problem: the peer sees no end"]
  dropped_write_half
  notify_one_twice
  watch_without_receivers
  broadcast_without_receivers
  #[ignore = "known problem: one thread only"]
  flavor_is_ignored
  waker_clone_uses_the_semaphore
  broadcast_value_with_its_own_sender
  broadcast_keeps_a_value_all_have_seen
  #[ignore = "known problem: some run only in `block_on`"]
  task_of_several_threads_without_block_on
  #[ignore = "known problem: waits for ever"]
  read_after_the_runtime_ended
  #[ignore = "known problem: waits for ever"]
  udp_refused
  #[ignore = "known problem: the reader waits for ever"]
  try_io_of_a_write_stops_a_read
  #[ignore = "known problem: `spawn` panics"]
  spawn_in_a_thread_local_destructor
}
