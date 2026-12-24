//! `StealingRuntime` in unusual programs. From the review by exxact_lion_parity.md, which found
//! that each of these went wrong.

use lion::net::UdpSocket;
use lion::time::{sleep, sleep_until, Instant, Sleep};
use lion::{Runtime, StealingRuntime};
use std::future::{pending, poll_fn, Future};
use std::pin::Pin;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::SeqCst};
use std::sync::{mpsc, Arc};
use std::task::{Context, Poll, Wake, Waker};
use std::time::Duration;

/// Miri's own clock runs with the steps that a program makes, many per operation, and jumps ahead
/// when all wait. So long waits cost it nothing, but only without `-Zmiri-disable-isolation`.
const LONG: Duration = Duration::from_secs(if cfg!(miri) { 900 } else { 3 });
/// Enough for any task that does not hang.
const SHORT: Duration = Duration::from_millis(if cfg!(miri) { 300_000 } else { 500 });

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
    sleep(SHORT).await;
  });
  ended.load(SeqCst)
}

/// Whether `lion::spawn` works in a task that starts long after `first` ended.
fn spawn_works_after(first: impl Future<Output = ()> + Send + 'static) -> bool {
  let rt = StealingRuntime::new(1).unwrap();
  rt.handle().spawn(first);
  std::thread::sleep(SHORT);
  let works = Arc::new(AtomicBool::new(false));
  let w = works.clone();
  rt.handle().spawn(async move {
    lion::spawn(async {});
    w.store(true, SeqCst);
  });
  std::thread::sleep(SHORT);
  works.load(SeqCst)
}

/// A runtime of each kind in a task, with sleeps in it.
fn nested_runtimes() {
  for _ in 0..2 {
    lion::runtime::Handle::current().block_on(async {
      sleep(Duration::from_millis(1)).await;
      lion::spawn(async {});
    });
    Runtime::new().unwrap().block_on(sleep(Duration::from_millis(1)));
    let rt = StealingRuntime::new(1).unwrap();
    rt.block_on(rt.handle().spawn(sleep(Duration::from_millis(1)))).unwrap();
  }
}

/// As with Tokio. The task ends, and the worker is as before.
#[test]
fn block_on_in_a_task_panics_there() {
  let attempts: [fn(); 3] = [
    || lion::runtime::Handle::current().block_on(async {}),
    || Runtime::new().unwrap().block_on(async {}),
    || StealingRuntime::new(1).unwrap().block_on(async {}),
  ];
  for attempt in attempts {
    let rt = StealingRuntime::new(1).unwrap();
    assert!(rt.block_on(rt.handle().spawn(async move { attempt() })).is_err());
    assert!(spawn_works_after(async move { attempt() }));
    assert!(second_task_works(async move { attempt() }, sleep(Duration::from_millis(1))));
  }
  let one = Runtime::new().unwrap();
  // Caught there, as a one-thread runtime lets a task's panic out of `block_on`.
  let nested = one.handle().spawn(async {
    std::panic::catch_unwind(|| StealingRuntime::new(1).unwrap().block_on(async {})).is_err()
  });
  assert!(one.block_on(nested).unwrap());
  one.block_on(sleep(Duration::from_millis(1)));
}

#[test]
fn runtimes_inside_block_in_place_leave_the_worker_as_it_was() {
  let nested = || async { lion::task::block_in_place(nested_runtimes) };
  assert!(spawn_works_after(nested()));
  assert!(second_task_works(nested(), sleep(Duration::from_millis(1))));
  let twice = async {
    lion::task::block_in_place(|| {
      let panicked = std::panic::catch_unwind(|| lion::task::block_in_place(|| panic!("inside")));
      assert!(panicked.is_err());
      nested_runtimes();
    });
    sleep(Duration::from_millis(1)).await;
    // It is a task again.
    let refused = std::panic::AssertUnwindSafe(|| Runtime::new().unwrap().block_on(async {}));
    assert!(std::panic::catch_unwind(refused).is_err());
  };
  let rt = StealingRuntime::new(1).unwrap();
  rt.block_on(rt.handle().spawn(twice)).unwrap();
}

#[test]
fn a_stealing_block_on_leaves_a_one_thread_runtime_alone() {
  let one_thread = Runtime::new().unwrap();
  StealingRuntime::new(1).unwrap().block_on(async {});
  one_thread.block_on(sleep(Duration::from_millis(1)));
}

#[test]
fn a_second_one_thread_runtime_leaves_the_first_alone() {
  let first = Runtime::new().unwrap();
  drop(Runtime::new().unwrap());
  first.block_on(sleep(Duration::from_millis(1)));
}

/// A sleep of a one-thread runtime that ran inside a task goes to this thread and is dropped here.
/// Meanwhile tasks sleep on the worker.
fn sleepers_beside_a_foreign_timer() -> usize {
  let rt = StealingRuntime::new(1).unwrap();
  let n_done = Arc::new(AtomicUsize::new(0));
  let (to_here, from_task) = mpsc::channel::<Pin<Box<Sleep>>>();
  let n = n_done.clone();
  rt.handle().spawn(async move {
    let deadline = Instant::now() + 2 * SHORT;
    for _ in 0..4 {
      let n = n.clone();
      lion::spawn(async move {
        sleep_until(deadline).await;
        n.fetch_add(1, SeqCst);
      });
    }
    lion::task::yield_now().await;
    let inner = Runtime::new().unwrap();
    let sleeps = lion::task::block_in_place(|| inner.block_on(async move {
      let mut sleeps: Vec<_> = (0..4).map(|_| Box::pin(sleep_until(deadline))).collect();
      poll_fn(|cx| {
        for sleep in &mut sleeps {
          assert!(sleep.as_mut().poll(cx).is_pending());
        }
        Poll::Ready(())
      })
      .await;
      sleeps
    }));
    for sleep in sleeps {
      to_here.send(sleep).unwrap();
    }
    drop(inner);
  });
  let sleeps: Vec<_> = from_task.iter().collect();
  assert_eq!(sleeps.len(), 4);
  drop(sleeps);
  std::thread::sleep(LONG);
  n_done.load(SeqCst)
}

#[test]
fn a_nested_runtimes_sleep_dropped_elsewhere_leaves_other_sleeps_alone() {
  assert_eq!(sleepers_beside_a_foreign_timer(), 4);
}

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
  std::thread::sleep(Duration::from_millis(50));
  drop(rt);
  n_spawned.load(SeqCst)
}

/// These spawns are refused. A panic instead would abort the process at the second one.
#[test]
fn destructors_may_spawn_at_shutdown() {
  assert_eq!(drop_runtime_with_spawning_destructors(1), 1);
  assert_eq!(drop_runtime_with_spawning_destructors(3), 3);
}

#[derive(Default)]
struct PanickingWaker(AtomicUsize);

impl Wake for PanickingWaker {
  fn wake(self: Arc<Self>) {
    self.0.fetch_add(1, SeqCst);
    panic!("a user's waker");
  }
}

/// All datagrams arrive while the only worker is busy, so one look at the reactor finds them.
fn receivers_beside(waker: Waker) -> usize {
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
    // All of them, however busy the machine is. Each waits for its datagram before the next task or timer runs.
    let mut all = Vec::new();
    while all.len() < 21 {
      sleep(Duration::from_millis(1)).await;
      all.extend(from.try_iter());
    }
    lion::spawn(async move {
      let sender = std::net::UdpSocket::bind("127.0.0.1:0").unwrap();
      for addr in all {
        sender.send_to(b"x", addr).unwrap();
      }
    });
    sleep(SHORT).await;
  });
  n_done.load(SeqCst)
}

/// The OS does not send the other events of that batch again.
#[test]
#[cfg_attr(miri, ignore = "Miri has no UDP")]
fn a_panicking_waker_loses_no_other_socket_event() {
  assert_eq!(receivers_beside(Waker::noop().clone()), 20);
  assert_eq!(receivers_beside(Arc::new(PanickingWaker::default()).into()), 20);
}

#[test]
#[cfg_attr(miri, ignore = "Miri has no UDP")]
fn a_panicking_waker_loses_no_other_wake_of_its_socket() {
  let waker = Arc::new(PanickingWaker::default());
  let panicking: Waker = waker.clone().into();
  let rt = StealingRuntime::new(1).unwrap();
  let n_done = Arc::new(AtomicUsize::new(0));
  let n = n_done.clone();
  rt.block_on(async move {
    let socket = Arc::new(UdpSocket::bind("127.0.0.1:0").await.unwrap());
    let addr = socket.local_addr().unwrap();
    for i in 0..9 {
      let (n, socket, panicking) = (n.clone(), socket.clone(), panicking.clone());
      lion::spawn(async move {
        let mut buf = [0; 8];
        let mut recv = Box::pin(socket.recv_from(&mut buf));
        if i == 4 {
          let _ = recv.as_mut().poll(&mut Context::from_waker(&panicking));
          pending::<()>().await;
        }
        recv.await.unwrap();
        n.fetch_add(1, SeqCst);
      });
    }
    sleep(Duration::from_millis(50)).await;
    let sender = std::net::UdpSocket::bind("127.0.0.1:0").unwrap();
    for _ in 0..8 {
      sender.send_to(b"x", addr).unwrap();
    }
    sleep(SHORT).await;
  });
  assert_eq!((n_done.load(SeqCst), waker.0.load(SeqCst)), (8, 1));
}

struct NoteDrop(mpsc::Sender<()>);

impl Drop for NoteDrop {
  fn drop(&mut self) {
    drop(lion::spawn(async {}));
    self.0.send(()).unwrap();
  }
}

/// It panics in that task, as with Tokio, and the other tasks are dropped nevertheless.
#[test]
#[cfg_attr(miri, ignore = "Miri has no UDP")]
fn a_runtime_dropped_in_its_own_task_drops_the_others() {
  for n_workers in [1, 3] {
    let (tx, dropped) = mpsc::channel();
    let rt = StealingRuntime::new(n_workers).unwrap();
    // Its reactor is on a thread of its own when the runtime is dropped.
    let socket = rt.block_on(UdpSocket::bind("127.0.0.1:0")).unwrap();
    let handle = rt.handle().clone();
    let waiting = handle.spawn(async move {
      let _note = NoteDrop(tx);
      pending::<()>().await
    });
    std::thread::sleep(Duration::from_millis(50));
    // Another worker's poll waits for the task that drops the runtime, which so may not wait for it.
    let (go, wait) = mpsc::channel();
    let busy = (n_workers > 1).then(|| handle.spawn(async move { wait.recv_timeout(LONG).is_ok() }));
    let (ended, dropper) = mpsc::channel();
    let dropping = handle.spawn(async move {
      let panic = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| drop(rt))).unwrap_err();
      let _ = go.send(());
      ended.send(panic.downcast_ref::<&str>().unwrap().contains("own tasks")).unwrap();
    });
    assert!(dropper.recv_timeout(LONG).unwrap());
    dropped.recv_timeout(LONG).expect("the waiting task was not dropped");
    drop(socket);
    let one = Runtime::new().unwrap();
    assert!(one.block_on(lion::time::timeout(LONG, waiting)).unwrap().is_err());
    assert!(busy.is_none_or(|busy| one.block_on(busy).unwrap()));
    one.block_on(dropping).unwrap();
  }
}
