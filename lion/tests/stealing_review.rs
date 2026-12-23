//! Independent review of `StealingRuntime` at f749e02. (authored by agents)
//!
//! Tests named `bug_*` show a fault and fail. The `control_*` ones pass, and show what the same
//! program does without the fault's cause or under Tokio. See `stealing_review.md`.

use lion::net::UdpSocket;
use lion::time::{sleep, sleep_until, timeout, Duration, Instant, Sleep};
use lion::{Runtime, StealingRuntime};
use std::future::{pending, poll_fn, Future};
use std::pin::Pin;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::SeqCst};
use std::sync::{mpsc, Arc};
use std::task::{Context, Poll, Wake, Waker};
use std::time::Duration as StdDuration;

const LONG: StdDuration = StdDuration::from_secs(3);

#[derive(Default)]
struct PanickingWaker(AtomicUsize);
impl Wake for PanickingWaker {
  fn wake(self: Arc<Self>) {
    self.0.fetch_add(1, SeqCst);
    panic!("a user's waker");
  }
}

/// Runs one test of this file in a process of its own, and returns whether that succeeded.
fn succeeds_alone(test: &str) -> std::process::ExitStatus {
  std::process::Command::new(std::env::current_exe().unwrap())
    .args(["--exact", test, "--ignored", "--nocapture"])
    .status()
    .unwrap()
}

// 1. Destructors at shutdown.

struct SpawnsOnDrop(Arc<AtomicUsize>);
impl Drop for SpawnsOnDrop {
  fn drop(&mut self) {
    drop(lion::spawn(async {}));
    self.0.fetch_add(1, SeqCst);
  }
}

fn drop_runtime_with_spawning_destructors(n: usize) -> usize {
  let n_spawned = Arc::new(AtomicUsize::new(0));
  let rt = StealingRuntime::new(1).unwrap();
  let values: Vec<_> = (0..n).map(|_| SpawnsOnDrop(n_spawned.clone())).collect();
  rt.handle().spawn(async move {
    let _values = values;
    pending::<()>().await
  });
  std::thread::sleep(StdDuration::from_millis(50));
  drop(rt);
  n_spawned.load(SeqCst)
}

/// `Drop for StealingRuntime` says: "A spawn from now on, or from a destructor below, is refused."
#[test]
fn bug_spawn_in_a_destructor_at_shutdown_panics() {
  assert_eq!(drop_runtime_with_spawning_destructors(1), 1);
}

#[test]
#[ignore = "aborts; run by bug_two_spawns_in_destructors_at_shutdown_abort"]
fn child_two_spawning_destructors() {
  drop_runtime_with_spawning_destructors(2);
}

#[test]
fn bug_two_spawns_in_destructors_at_shutdown_abort() {
  let status = succeeds_alone("child_two_spawning_destructors");
  assert!(status.success(), "{status}");
}

#[test]
fn control_tokio_allows_spawns_in_destructors_at_shutdown() {
  struct S(Arc<AtomicUsize>);
  impl Drop for S {
    fn drop(&mut self) {
      drop(tokio::spawn(async {}));
      self.0.fetch_add(1, SeqCst);
    }
  }
  let n = Arc::new(AtomicUsize::new(0));
  let values = [S(n.clone()), S(n.clone())];
  let rt = tokio::runtime::Builder::new_current_thread().build().unwrap();
  rt.spawn(async move {
    let _values = values;
    pending::<()>().await
  });
  rt.block_on(tokio::task::yield_now());
  drop(rt);
  assert_eq!(n.load(SeqCst), 2);
}

// 2. A panicking waker.

/// The odd waker's sleep is registered after `idx` of the 20 others, all with one deadline.
fn sleepers_beside_a_waker(waker: Waker, idx: usize) -> usize {
  let rt = StealingRuntime::new(1).unwrap();
  let n_done = Arc::new(AtomicUsize::new(0));
  let n = n_done.clone();
  rt.block_on(async move {
    let deadline = Instant::now() + StdDuration::from_millis(200);
    let sleeper = |n: Arc<AtomicUsize>| async move {
      sleep_until(deadline).await;
      n.fetch_add(1, SeqCst);
    };
    for i in 0..=20 {
      if i < 20 {
        lion::spawn(sleeper(n.clone()));
      }
      if i == idx {
        let waker = waker.clone();
        lion::spawn(async move {
          let mut sleep = Box::pin(sleep_until(deadline));
          let _ = sleep.as_mut().poll(&mut Context::from_waker(&waker));
          pending::<()>().await;
        });
      }
    }
    sleep(LONG).await;
  });
  n_done.load(SeqCst)
}

fn sleepers_at_each_idx(waker: Waker) -> Vec<usize> {
  let threads: Vec<_> = (0..=20)
    .step_by(5)
    .map(|idx| {
      let waker = waker.clone();
      std::thread::spawn(move || sleepers_beside_a_waker(waker, idx))
    })
    .collect();
  threads.into_iter().map(|t| t.join().unwrap()).collect()
}

#[test]
fn control_other_tasks_sleeps_beside_a_panicking_waker() {
  let waker = Arc::new(PanickingWaker::default());
  assert_eq!(sleepers_at_each_idx(waker.clone().into()), [20; 5]);
  assert_eq!(waker.0.load(SeqCst), 5);
}

#[test]
fn control_other_tasks_sleeps_beside_a_foreign_waker() {
  assert_eq!(sleepers_at_each_idx(Waker::noop().clone()), [20; 5]);
}

/// All datagrams arrive while the only worker is busy, so one look at the reactor finds them.
fn receivers_beside_a_panicking_waker(waker: Waker) -> usize {
  let rt = StealingRuntime::new(1).unwrap();
  let n_done = Arc::new(AtomicUsize::new(0));
  let n = n_done.clone();
  rt.block_on(async move {
    let (addrs, from) = mpsc::channel();
    for i in 0..21 {
      let (n, addrs, waker) = (n.clone(), addrs.clone(), waker.clone());
      lion::spawn(async move {
        let socket = UdpSocket::bind("127.0.0.1:0").await.unwrap();
        addrs.send(socket.local_addr().unwrap()).unwrap();
        let mut buf = [0; 8];
        let mut recv = Box::pin(socket.recv_from(&mut buf));
        if i == 10 {
          let _ = recv.as_mut().poll(&mut Context::from_waker(&waker));
          pending::<()>().await;
        }
        recv.await.unwrap();
        n.fetch_add(1, SeqCst);
      });
    }
    sleep(StdDuration::from_millis(100)).await;
    lion::spawn(async move {
      let sender = std::net::UdpSocket::bind("127.0.0.1:0").unwrap();
      for addr in from.try_iter() {
        sender.send_to(b"x", addr).unwrap();
      }
    });
    sleep(LONG).await;
  });
  n_done.load(SeqCst)
}

#[test]
fn bug_a_panicking_waker_loses_other_tasks_socket_events() {
  assert_eq!(receivers_beside_a_panicking_waker(Arc::new(PanickingWaker::default()).into()), 20);
}

#[test]
fn control_socket_events_beside_a_foreign_waker() {
  assert_eq!(receivers_beside_a_panicking_waker(Waker::noop().clone()), 20);
}

// 3. A runtime inside a task, or a second one on a thread.

/// Runs `first` in a task, then `second` in another task of the same, only worker.
fn second_task_works(
  first: impl Future<Output = ()> + Send + 'static,
  second: impl Future<Output = ()> + Send + 'static,
) -> bool {
  let rt = StealingRuntime::new(1).unwrap();
  let ended = Arc::new(AtomicBool::new(false));
  let e = ended.clone();
  rt.block_on(async move {
    // Both are queued before the first runs.
    lion::spawn(async move {
      lion::spawn(first);
      lion::spawn(async move {
        second.await;
        e.store(true, SeqCst);
      });
    });
    sleep(StdDuration::from_secs(1)).await;
  });
  ended.load(SeqCst)
}

/// Whether `lion::spawn` works in a task that starts long after `first` ended.
fn spawn_works_after(first: impl Future<Output = ()> + Send + 'static) -> bool {
  let rt = StealingRuntime::new(1).unwrap();
  rt.handle().spawn(first);
  std::thread::sleep(StdDuration::from_millis(500));
  let works = Arc::new(AtomicBool::new(false));
  let w = works.clone();
  rt.handle().spawn(async move {
    lion::spawn(async {});
    w.store(true, SeqCst);
  });
  std::thread::sleep(StdDuration::from_millis(500));
  works.load(SeqCst)
}

#[test]
fn bug_handle_block_on_in_a_task_breaks_spawn_on_that_worker_for_good() {
  assert!(spawn_works_after(async { lion::runtime::Handle::current().block_on(async {}) }));
}

#[test]
fn control_tokio_refuses_a_nested_block_on() {
  let rt = tokio::runtime::Builder::new_current_thread().build().unwrap();
  let handle = rt.spawn(async { tokio::runtime::Handle::current().block_on(async {}) });
  assert!(rt.block_on(handle).unwrap_err().is_panic());
}

#[test]
fn bug_handle_block_on_in_a_task_breaks_the_next_tasks_sleep() {
  let first = async { lion::runtime::Handle::current().block_on(async {}) };
  assert!(second_task_works(first, async { sleep(StdDuration::from_millis(1)).await }));
}

#[test]
fn bug_nested_stealing_block_on_breaks_the_next_tasks_sleep() {
  let first = async { StealingRuntime::new(1).unwrap().block_on(async {}) };
  assert!(second_task_works(first, async { sleep(StdDuration::from_millis(1)).await }));
}

#[test]
fn control_two_tasks_without_a_nested_runtime() {
  assert!(spawn_works_after(async {}));
  assert!(second_task_works(async {}, async { sleep(StdDuration::from_millis(1)).await }));
}

#[test]
fn bug_stealing_block_on_breaks_a_one_thread_runtime_of_the_same_thread() {
  let one_thread = Runtime::new().unwrap();
  StealingRuntime::new(1).unwrap().block_on(async {});
  one_thread.block_on(sleep(StdDuration::from_millis(1)));
}

/// The older runtimes have this fault, too, but between themselves.
#[test]
fn bug_also_in_base_a_second_one_thread_runtime_breaks_the_first() {
  let first = Runtime::new().unwrap();
  drop(Runtime::new().unwrap());
  first.block_on(sleep(StdDuration::from_millis(1)));
}

// 4. A timer in the wrong reactor's `ReturnedTimers`.

/// A sleep of a one-thread runtime that ran inside a task goes to this thread and is dropped here.
/// Meanwhile tasks sleep on the worker.
fn sleepers_beside_a_foreign_timer(drops_here: bool) -> usize {
  let rt = StealingRuntime::new(1).unwrap();
  let n_done = Arc::new(AtomicUsize::new(0));
  let (to_here, from_task) = mpsc::channel::<Pin<Box<Sleep>>>();
  let n = n_done.clone();
  rt.handle().spawn(async move {
    let deadline = Instant::now() + StdDuration::from_millis(1000);
    for _ in 0..4 {
      let n = n.clone();
      lion::spawn(async move {
        sleep_until(deadline).await;
        n.fetch_add(1, SeqCst);
      });
    }
    lion::task::yield_now().await;
    let inner = Runtime::new().unwrap();
    let sleeps = inner.block_on(async move {
      let mut sleeps: Vec<_> = (0..4).map(|_| Box::pin(sleep_until(deadline))).collect();
      poll_fn(|cx| {
        for sleep in &mut sleeps {
          assert!(sleep.as_mut().poll(cx).is_pending());
        }
        Poll::Ready(())
      })
      .await;
      sleeps
    });
    for sleep in sleeps {
      to_here.send(sleep).unwrap();
    }
    drop(inner);
  });
  let sleeps: Vec<_> = from_task.iter().collect();
  assert_eq!(sleeps.len(), 4);
  if drops_here {
    drop(sleeps);
  } else {
    std::mem::forget(sleeps);
  }
  std::thread::sleep(LONG);
  n_done.load(SeqCst)
}

#[test]
fn bug_a_nested_runtimes_sleep_dropped_elsewhere_cancels_other_tasks_sleeps() {
  assert_eq!(sleepers_beside_a_foreign_timer(true), 4);
}

#[test]
fn control_a_nested_runtimes_sleep_that_is_not_dropped() {
  assert_eq!(sleepers_beside_a_foreign_timer(false), 4);
}

// 5. The runtime is dropped in one of its tasks.

#[test]
fn bug_a_runtime_dropped_in_its_own_task_never_drops_the_others() {
  struct NoteDrop(Arc<AtomicBool>);
  impl Drop for NoteDrop {
    fn drop(&mut self) {
      self.0.store(true, SeqCst);
    }
  }
  let is_dropped = Arc::new(AtomicBool::new(false));
  let note = NoteDrop(is_dropped.clone());
  let rt = StealingRuntime::new(1).unwrap();
  let handle = rt.handle().clone();
  let waiting = handle.spawn(async move {
    let _note = note;
    pending::<()>().await
  });
  handle.spawn(async move { drop(rt) });
  std::thread::sleep(StdDuration::from_secs(1));
  assert!(is_dropped.load(SeqCst));
  drop(waiting);
}

/// Like the test above, for whoever waits for the task that is never dropped.
#[test]
fn control_a_waiting_task_is_dropped_with_the_runtime() {
  let rt = StealingRuntime::new(1).unwrap();
  let waiting = rt.handle().spawn(pending::<()>());
  drop(rt);
  let other = StealingRuntime::new(1).unwrap();
  let result = other.block_on(async { timeout(Duration::from_millis(500), waiting).await });
  assert!(matches!(result, Ok(Err(_))), "the handle hangs or says that the task succeeded");
}

// 6. `try_io` ignores which direction it is for.

#[test]
fn bug_also_in_base_try_io_of_a_write_loses_a_reads_event() {
  use tokio::io::AsyncReadExt;
  let rt = StealingRuntime::new(1).unwrap();
  rt.block_on(async {
    let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let mut stream = lion::net::TcpStream::connect(listener.local_addr().unwrap()).await.unwrap();
    let mut peer = listener.accept().unwrap().0;
    std::io::Write::write_all(&mut peer, b"x").unwrap();
    sleep(StdDuration::from_millis(100)).await;
    let would_block = || Err::<(), _>(std::io::ErrorKind::WouldBlock.into());
    assert!(stream.try_io("a write", would_block).is_err());
    let read = timeout(Duration::from_millis(1000), stream.read_u8()).await;
    assert!(read.is_ok(), "the byte came long ago, but the read waits");
  });
}
