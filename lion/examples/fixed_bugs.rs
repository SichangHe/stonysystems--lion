//! One small program for each bug in `FIXED_BUGS.md`, written with only what upstream `main` at
//! d728be2 offers, so that it builds there too, with `--cfg d728be2`. `fixed_bugs NAME` runs one; without a name it
//! runs all, each in a process of its own. Prints `ok`, or what goes wrong.

use futures_util::stream::{FuturesUnordered, StreamExt};
use lion::io::{AsyncReadExt, AsyncWriteExt};
use lion::net::{TcpListener, TcpStream};
use lion::runtime::Runtime;
use lion::sync::{broadcast, mpsc, oneshot, watch, Notify};
use lion::time::sleep;
use std::future::{poll_fn, Future};
use std::io::Write;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::sync::{mpsc as std_mpsc, Arc};
use std::task::Poll;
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

/// Only for d728be2, where a type of the user can say which addresses there are.
#[cfg(d728be2)]
struct Addresses(Vec<std::net::SocketAddr>, std_mpsc::Sender<std::thread::ThreadId>);

#[cfg(d728be2)]
impl lion::net::ToSocketAddrs for Addresses {
  type Iter = std::vec::IntoIter<std::net::SocketAddr>;

  fn to_socket_addrs(&self) -> std::io::Result<Self::Iter> {
    self.1.send(std::thread::current().id()).unwrap();
    Ok(self.0.clone().into_iter())
  }
}

#[cfg(d728be2)]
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
#[cfg(d728be2)]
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

macro_rules! cases {
  ($($name:ident)*) => { [$((stringify!($name), $name as fn() -> Check)),*] };
}

fn main() {
  let cases = cases!(
    socket_in_futures_unordered yield_in_futures_unordered request_queued_when_the_receiver_goes
    panic_in_a_task handle_of_a_dropped_runtime panic_in_a_blocking_closure
    blocking_closure_waits_for_a_later_one data_and_end_in_one_event two_tasks_accept
    recv_after_close two_borrows_of_a_watch notify_waiters_before_the_first_poll
    two_runtimes_spawn two_runtimes_sleep two_runtimes_one_dropped sleep_ends_early first_tick poll_read_ready_spins
    dropped_write_half notify_one_twice watch_without_receivers
    broadcast_without_receivers flavor_is_ignored
  );
  #[cfg(d728be2)]
  let cases: Vec<_> = cases
    .into_iter()
    .chain(cases!(connect_tries_all_addresses names_are_looked_up_off_the_thread))
    .collect();
  let Some(name) = std::env::args().nth(1) else {
    let program = std::env::current_exe().unwrap();
    let runs = cases.iter().map(|(name, _)| (name, std::process::Command::new(&program).arg(name).output()));
    for (name, output) in runs {
      print!("{name}: {}", String::from_utf8_lossy(&output.unwrap().stdout));
    }
    return;
  };
  let case = cases.iter().find(|case| case.0 == name).expect("no such case").1;
  std::panic::set_hook(Box::new(|_| ()));
  let (tx, rx) = std_mpsc::channel();
  std::thread::spawn(move || tx.send(case()));
  match rx.recv_timeout(LONG) {
    Ok(Ok(())) => println!("ok"),
    Ok(Err(wrong)) => println!("BUG: {wrong}"),
    Err(std_mpsc::RecvTimeoutError::Timeout) => println!("BUG: hangs"),
    Err(_) => println!("BUG: panics"),
  }
}
