//! Tests of `StealingRuntime`. Nothing in it is proven. Workers sleep without a time limit, so
//! a lost wake hangs a test instead of slowing it down.

use lion::net::{TcpListener, TcpStream, UdpSocket};
use lion::sync::{mpsc, oneshot};
use lion::task::{block_in_place, yield_now};
use lion::time::{sleep, timeout, Duration};
use lion::{spawn, spawn_blocking, StealingRuntime};
use std::collections::HashSet;
use std::future::{poll_fn, Future};
use std::pin::{pin, Pin};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::SeqCst};
use std::sync::{Arc, Mutex};
use std::task::{Context, Poll, Waker};
use std::thread::{self, ThreadId};
use std::time::Instant;
use tokio::io::{AsyncReadExt, AsyncWriteExt};

const SCALE: usize = if cfg!(miri) { 1 } else { 100 };

fn runtime(n_workers: usize) -> StealingRuntime {
  StealingRuntime::new(n_workers).unwrap()
}

fn spin(time: std::time::Duration) {
  let start = Instant::now();
  while start.elapsed() < time {
    std::hint::spin_loop();
  }
}

/// Fails if two threads poll it at once, or if a poll does not see what the last one wrote.
struct Checked<F> {
  future: F,
  is_polled: AtomicBool,
  /// Not atomic, so that Miri notices a missing order between polls.
  n_polls: usize,
  threads: Arc<Mutex<HashSet<ThreadId>>>,
}

impl<F: Future + Unpin> Future for Checked<F> {
  type Output = F::Output;

  fn poll(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<F::Output> {
    assert!(!self.is_polled.swap(true, SeqCst), "two workers poll one task");
    self.n_polls += 1;
    self.threads.lock().unwrap().insert(thread::current().id());
    let result = Pin::new(&mut self.future).poll(cx);
    self.is_polled.store(false, SeqCst);
    result
  }
}

fn checked<F: Future>(future: F, threads: &Arc<Mutex<HashSet<ThreadId>>>) -> Checked<Pin<Box<F>>> {
  Checked {
    future: Box::pin(future),
    is_polled: AtomicBool::new(false),
    n_polls: 0,
    threads: threads.clone(),
  }
}

#[test]
fn block_on_and_spawn_return_results() {
  let rt = runtime(2);
  assert_eq!(rt.block_on(async { spawn(async { 1 }).await.unwrap() + 1 }), 2);
  let task = rt.handle().spawn(async { spawn(async { 3 }).await.unwrap() });
  assert_eq!(rt.block_on(task).unwrap(), 3);
}

/// One worker gets all tasks, then keeps busy until the others have run them.
#[test]
fn idle_workers_take_tasks_from_a_busy_one() {
  let rt = runtime(4);
  let n_tasks = 10 * SCALE;
  let n_run = Arc::new(AtomicUsize::new(0));
  let threads = Arc::new(Mutex::new(HashSet::new()));
  let (n, t) = (n_run.clone(), threads.clone());
  let busy = rt.handle().spawn(async move {
    for _ in 0..n_tasks {
      let n = n.clone();
      drop(spawn(checked(async move { n.fetch_add(1, SeqCst); }, &t)));
    }
    let start = Instant::now();
    while n.load(SeqCst) < n_tasks {
      assert!(start.elapsed().as_secs() < 60, "tasks were left with a busy worker");
      thread::yield_now();
    }
    thread::current().id()
  });
  let busy = rt.block_on(busy).unwrap();
  assert!(!threads.lock().unwrap().contains(&busy));
}

/// The first task of a batch runs first, and the order within a batch is kept.
#[test]
fn one_worker_runs_tasks_in_order() {
  let rt = runtime(1);
  let order = Arc::new(Mutex::new(Vec::new()));
  let o = order.clone();
  rt.block_on(rt.handle().spawn(async move {
    let tasks: Vec<_> = (0..200)
      .map(|i| {
        let o = o.clone();
        spawn(async move { o.lock().unwrap().push(i) })
      })
      .collect();
    for task in tasks {
      task.await.unwrap();
    }
  }))
  .unwrap();
  assert_eq!(*order.lock().unwrap(), (0..200).collect::<Vec<_>>());
}

/// Which tasks run after a yield of the task 0, if 1 to 4 wait in the shared queue then. `n_own` more wait in the
/// worker's own.
fn order_of_yields(n_own: usize) -> Vec<usize> {
  let rt = runtime(1);
  let order = Arc::new(Mutex::new(Vec::new()));
  let push = {
    let order = order.clone();
    move |i| order.lock().unwrap().push(i)
  };
  let (started, is_started) = std::sync::mpsc::channel();
  let (go_on, may_go_on) = std::sync::mpsc::channel::<()>();
  let p = push.clone();
  let yields = rt.handle().spawn(async move {
    started.send(()).unwrap();
    // The worker is busy while the others come to the shared queue.
    may_go_on.recv().unwrap();
    for i in 10..10 + n_own {
      let p = p.clone();
      spawn(async move { p(i) });
    }
    for _ in 0..6 {
      p(0);
      yield_now().await;
    }
  });
  is_started.recv().unwrap();
  let others: Vec<_> = (1..5).map(|i| (i, push.clone())).map(|(i, p)| rt.handle().spawn(async move { p(i) })).collect();
  go_on.send(()).unwrap();
  rt.block_on(async {
    yields.await.unwrap();
    for other in others {
      other.await.unwrap();
    }
  });
  let order = order.lock().unwrap().clone();
  order
}

/// The worker takes all that wait in the shared queue, as it is the only one, and the task goes behind them.
#[test]
fn a_task_that_yields_alone_goes_behind_a_shared_batch() {
  assert_eq!(order_of_yields(0), [0, 1, 2, 3, 4, 0, 0, 0, 0, 0]);
}

/// Then the shared queue waits until the task yields alone, or for the regular look. That may come before any
/// poll but not at two in a row, and takes one task.
#[test]
fn tasks_of_the_own_queue_run_before_shared_ones() {
  let order = order_of_yields(2);
  let (shared, own): (Vec<_>, Vec<_>) = order.iter().copied().partition(|i| (1..5).contains(i));
  assert_eq!(own, [0, 10, 11, 0, 0, 0, 0, 0], "{order:?}");
  assert_eq!(shared, [1, 2, 3, 4], "{order:?}");
  let alone = 1 + order[1..].iter().position(|i| *i == 0).unwrap();
  assert!(order[..alone].windows(2).all(|two| !two.iter().all(|i| (1..5).contains(i))), "{order:?}");
}

/// One worker is held by a long poll with tasks behind it, the other has only a task that never stops yielding.
#[test]
fn a_worker_whose_only_task_yields_helps_a_busy_one() {
  let rt = runtime(2);
  let n_yields = Arc::new(AtomicUsize::new(0));
  let n = n_yields.clone();
  rt.handle().spawn(async move {
    loop {
      n.fetch_add(1, SeqCst);
      yield_now().await;
    }
  });
  let holds = rt.handle().spawn(async move {
    let wait_until = |what: &str, is_true: &dyn Fn() -> bool| {
      let start = Instant::now();
      while !is_true() {
        assert!(start.elapsed().as_secs() < 60, "{what}");
        thread::yield_now();
      }
    };
    // This poll is running, so the task that yields is with the other worker.
    let before = n_yields.load(SeqCst);
    wait_until("the other task runs", &|| n_yields.load(SeqCst) > before + 1);
    let n_done = Arc::new(AtomicUsize::new(0));
    for _ in 0..10 {
      let n_done = n_done.clone();
      spawn(async move { n_done.fetch_add(1, SeqCst) });
    }
    wait_until("the other worker takes all tasks", &|| n_done.load(SeqCst) == 10);
  });
  rt.block_on(holds).unwrap();
}

/// The worker holds the task outside its queue when it notices the shutdown.
#[test]
fn shutdown_drops_a_task_that_yields_alone() {
  for round in 0..if cfg!(miri) { 4 } else { 200 } {
    let rt = runtime(1 + round % 2);
    let alive = Arc::new(());
    let (a, (started, is_started)) = (alive.clone(), std::sync::mpsc::channel());
    rt.handle().spawn(async move {
      let _alive = a;
      started.send(()).unwrap();
      loop {
        yield_now().await;
      }
    });
    is_started.recv().unwrap();
    if round % 4 < 2 {
      drop(rt);
    } else {
      rt.shutdown_timeout(std::time::Duration::from_secs(60));
    }
    assert_eq!(Arc::strong_count(&alive), 1, "round {round}");
  }
}

/// Nobody but the task that yields runs on the worker, and it never stops.
#[test]
fn a_task_from_outside_runs_beside_one_that_yields_for_ever() {
  let rt = runtime(1);
  rt.handle().spawn(async {
    loop {
      yield_now().await;
    }
  });
  for _ in 0..if cfg!(miri) { 3 } else { 100 } {
    let task = rt.handle().spawn(async {
      let from_worker = spawn(async { 1 });
      sleep(Duration::from_millis(1)).await;
      from_worker.await.unwrap()
    });
    assert_eq!(rt.block_on(async { timeout(Duration::from_secs(60), task).await }).unwrap().unwrap(), 1);
  }
}

/// Tasks yield, wake each other and themselves from all sides while workers steal them.
#[test]
fn no_task_is_lost_or_polled_twice_at_once() {
  let n_rounds = if cfg!(miri) { 10 } else { 2_000 };
  for n_workers in [1, 2, 4, 8] {
    let rt = runtime(n_workers);
    let threads = Arc::new(Mutex::new(HashSet::new()));
    let tasks: Vec<_> = (0..if cfg!(miri) { 4 } else { 32 })
      .map(|i| {
        let (to, mut from) = mpsc::channel::<usize>(1 + i % 3);
        let sender = rt.handle().spawn(checked(
          async move {
            for round in 0..n_rounds {
              if round % 7 == i % 7 {
                yield_now().await;
              }
              to.send(round).await.ok().unwrap();
            }
          },
          &threads,
        ));
        let receiver = rt.handle().spawn(checked(
          async move {
            for round in 0..n_rounds {
              assert_eq!(from.recv().await, Some(round));
            }
          },
          &threads,
        ));
        [sender, receiver]
      })
      .collect();
    rt.block_on(async {
      for task in tasks.into_iter().flatten() {
        task.await.unwrap();
      }
    });
  }
}

/// Threads outside wake tasks that go idle at the same moment, with all workers near sleep.
#[test]
fn wakes_from_outside_reach_sleeping_workers() {
  let rt = runtime(3);
  let n_rounds = if cfg!(miri) { 20 } else { 50_000 };
  let senders: Vec<_> = (0..2)
    .map(|_| {
      let (sent, seen) = (Arc::new(AtomicUsize::new(0)), Arc::new(AtomicUsize::new(0)));
      let waker = Arc::new(Mutex::new(None::<Waker>));
      let (s, e, w) = (sent.clone(), seen.clone(), waker.clone());
      drop(rt.handle().spawn(poll_fn(move |cx| {
        *w.lock().unwrap() = Some(cx.waker().clone());
        let sent = s.load(SeqCst);
        e.store(sent, SeqCst);
        if sent == n_rounds { Poll::Ready(()) } else { Poll::Pending }
      })));
      thread::spawn(move || {
        for round in 1..=n_rounds {
          for _ in 0..round % 200 {
            std::hint::spin_loop();
          }
          sent.store(round, SeqCst);
          let waker = waker.lock().unwrap().clone();
          if let Some(waker) = waker {
            waker.wake();
          }
          let start = Instant::now();
          while seen.load(SeqCst) != round {
            assert!(start.elapsed().as_secs() < 60, "wake {round} was lost");
            thread::yield_now();
          }
        }
      })
    })
    .collect();
  senders.into_iter().for_each(|s| s.join().unwrap());
}

#[test]
fn panics_reach_the_join_handle_and_spare_the_workers() {
  struct PanicsOnDrop;
  impl Drop for PanicsOnDrop {
    fn drop(&mut self) {
      panic!("a destructor panics");
    }
  }
  let rt = runtime(2);
  rt.block_on(async {
    for _ in 0..10 {
      assert!(spawn(async { panic!("a task panics") }).await.is_err());
      let _ = spawn(async {
        let _value = PanicsOnDrop;
        yield_now().await;
      })
      .await;
      // Leaks the panic on purpose, which Miri reports.
      if !cfg!(miri) {
        // The error has the value, whose destructor would panic here, too.
        std::mem::forget(spawn(async { std::panic::panic_any(PanicsOnDrop) }).await.unwrap_err());
      }
    }
    let tasks: Vec<_> = (0..100).map(|i| spawn(async move { i })).collect();
    for (i, task) in tasks.into_iter().enumerate() {
      assert_eq!(task.await.unwrap(), i);
    }
  });
}

/// Every task holds its worker until all workers have one, so no worker may sleep while a task
/// is queued behind another.
#[test]
fn no_worker_sleeps_while_a_task_waits() {
  const N: usize = 4;
  let rt = runtime(N);
  for round in 0..if cfg!(miri) { 10 } else { 10_000 } {
    let all_run = Arc::new(std::sync::Barrier::new(N + 1));
    let hold = |all_run: &Arc<std::sync::Barrier>| {
      let all_run = all_run.clone();
      async move {
        all_run.wait();
      }
    };
    if round % 2 == 0 {
      (0..N).for_each(|_| drop(rt.handle().spawn(hold(&all_run))));
    } else {
      let holds: Vec<_> = (0..N).map(|_| hold(&all_run)).collect();
      drop(rt.handle().spawn(async move { holds.into_iter().for_each(|hold| drop(spawn(hold))) }));
    }
    all_run.wait();
  }
}

#[test]
fn busy_workers_run_tasks_from_outside() {
  let rt = runtime(2);
  let stop = Arc::new(AtomicBool::new(false));
  let busy: Vec<_> = (0..6)
    .map(|_| {
      let stop = stop.clone();
      rt.handle().spawn(async move {
        while !stop.load(SeqCst) {
          yield_now().await;
        }
      })
    })
    .collect();
  rt.block_on(rt.handle().spawn(async move { stop.store(true, SeqCst) })).unwrap();
  rt.block_on(async {
    for task in busy {
      task.await.unwrap();
    }
  });
}

/// Shuts down while tasks run, wait, move, spawn, and are woken from outside.
#[test]
fn shutdown_while_stealing_drops_every_task() {
  struct Counted(Arc<AtomicUsize>);
  impl Counted {
    fn new(n: &Arc<AtomicUsize>) -> Self {
      n.fetch_add(1, SeqCst);
      Counted(n.clone())
    }
  }
  impl Drop for Counted {
    fn drop(&mut self) {
      self.0.fetch_sub(1, SeqCst);
    }
  }
  for round in 0..if cfg!(miri) { 3 } else { 300 } {
    let n_alive = Arc::new(AtomicUsize::new(0));
    let rt = runtime(1 + round % 4);
    let wakers = Arc::new(Mutex::new(Vec::<Waker>::new()));
    for i in 0..20 {
      let (counted, n, wakers) = (Counted::new(&n_alive), n_alive.clone(), wakers.clone());
      drop(rt.handle().spawn(async move {
        let _counted = counted;
        for j in 0.. {
          if j % 3 == i % 3 {
            let counted = Counted::new(&n);
            drop(spawn(async move {
              let _counted = counted;
              yield_now().await;
            }));
          }
          if i % 4 == 0 {
            let mut is_first = true;
            poll_fn(|cx| {
              wakers.lock().unwrap().push(cx.waker().clone());
              if std::mem::take(&mut is_first) { Poll::Pending } else { Poll::Ready(()) }
            })
            .await;
          } else {
            yield_now().await;
          }
        }
      }));
    }
    let stop = Arc::new(AtomicBool::new(false));
    let (w, s) = (wakers.clone(), stop.clone());
    let waking = thread::spawn(move || {
      while !s.load(SeqCst) {
        let wakers = std::mem::take(&mut *w.lock().unwrap());
        wakers.into_iter().for_each(Waker::wake);
        thread::yield_now();
      }
    });
    let handle = rt.handle().clone();
    spin(std::time::Duration::from_micros(round as u64 * 10));
    drop(rt);
    // Refused. Its handle says so.
    let late = handle.spawn(async {});
    let mut late = std::pin::pin!(late);
    let poll = late.as_mut().poll(&mut Context::from_waker(Waker::noop()));
    assert!(matches!(poll, Poll::Ready(Err(_))));
    stop.store(true, SeqCst);
    waking.join().unwrap();
    wakers.lock().unwrap().clear();
    assert_eq!(n_alive.load(SeqCst), 0, "round {round}");
  }
}

/// Tasks that hold their worker for a while, so that idle ones steal what is behind them. Fewer
/// than workers: one that has such a task does not steal.
fn keep_busy(rt: &StealingRuntime, n_spinning: usize) -> Arc<AtomicBool> {
  let stop = Arc::new(AtomicBool::new(false));
  for _ in 0..n_spinning {
    let stop = stop.clone();
    drop(rt.handle().spawn(async move {
      while !stop.load(SeqCst) {
        spin(std::time::Duration::from_micros(50));
        yield_now().await;
      }
    }));
  }
  stop
}

#[test]
#[cfg_attr(miri, ignore)]
fn timers_wake_tasks_that_move() {
  let rt = runtime(4);
  let stop = keep_busy(&rt, 2);
  let threads = Arc::new(Mutex::new(HashSet::new()));
  let tasks: Vec<_> = (0..200u64)
    .map(|i| {
      let t = threads.clone();
      rt.handle().spawn(checked(
        async move {
          let mut j = 0;
          // The tasks are short: a woken worker may often come too late to steal any. But not
          // for ever.
          while j < 20 || t.lock().unwrap().len() < 2 {
            j += 1;
            let time = Duration::from_millis(1 + (i + j) % 5);
            let start = Instant::now();
            sleep(time).await;
            assert!(start.elapsed() >= time, "woke early");
            // Leaves a timer behind, often on another worker.
            assert!(timeout(Duration::from_millis(60_000), yield_now()).await.is_ok());
          }
        },
        &threads,
      ))
    })
    .collect();
  rt.block_on(async {
    for task in tasks {
      task.await.unwrap();
    }
  });
  stop.store(true, SeqCst);
}

/// The worker always has tasks, whose polls take 1 ms. 128 of them between two looks at the
/// reactor would be too many.
#[test]
#[cfg_attr(miri, ignore)]
fn a_busy_worker_ends_sleeps_in_time() {
  let rt = runtime(1);
  let stop = Arc::new(AtomicBool::new(false));
  for _ in 0..2 {
    let stop = stop.clone();
    drop(rt.handle().spawn(async move {
      while !stop.load(SeqCst) {
        spin(std::time::Duration::from_millis(1));
        yield_now().await;
      }
    }));
  }
  let task = rt.handle().spawn(async {
    let start = Instant::now();
    for _ in 0..20 {
      sleep(Duration::from_millis(5)).await;
    }
    start.elapsed()
  });
  let elapsed = rt.block_on(task).unwrap();
  stop.store(true, SeqCst);
  // About 160 ms on a free CPU, and 2.5 s without a look at the time.
  assert!(elapsed.as_millis() < 1000, "{elapsed:?}");
}

/// The polls are so long that the worker is to look at the shared queue all the time.
#[test]
#[cfg_attr(miri, ignore)]
fn tasks_from_outside_do_not_starve_the_workers_own() {
  const N_OUTSIDE: usize = 50;
  let long = std::time::Duration::from_micros(1_500);
  let rt = runtime(1);
  let n_own_polls = Arc::new(AtomicUsize::new(0));
  let stop = Arc::new(AtomicBool::new(false));
  let own = || {
    let (n, s) = (n_own_polls.clone(), stop.clone());
    async move {
      while !s.load(SeqCst) {
        n.fetch_add(1, SeqCst);
        spin(long);
        yield_now().await;
      }
    }
  };
  // Two, so that neither yields alone: that one would go behind all the others.
  let (first, second) = (own(), own());
  drop(rt.handle().spawn(async move {
    drop(spawn(second));
    first.await
  }));
  while n_own_polls.load(SeqCst) == 0 {
    thread::yield_now();
  }
  let start = n_own_polls.load(SeqCst);
  let outside: Vec<_> = (0..N_OUTSIDE).map(|_| rt.handle().spawn(async move { spin(long) })).collect();
  rt.block_on(async {
    for task in outside {
      task.await.unwrap();
    }
  });
  let n = n_own_polls.load(SeqCst) - start;
  stop.store(true, SeqCst);
  assert!(n + 1 >= N_OUTSIDE, "{n} own polls among {N_OUTSIDE} others");
}

/// Otherwise each such timeout would keep its task's memory until its time.
#[test]
fn a_sleep_dropped_on_a_worker_leaves_its_old_reactor() {
  struct Noop;
  impl std::task::Wake for Noop {
    fn wake(self: Arc<Self>) {}
  }
  let rt = runtime(1);
  let noop = Arc::new(Noop);
  rt.block_on(async {
    let mut sleep = Box::pin(sleep(Duration::from_millis(3_600_000)));
    let waker = noop.clone().into();
    assert!(sleep.as_mut().poll(&mut Context::from_waker(&waker)).is_pending());
    drop(waker);
    assert_eq!(Arc::strong_count(&noop), 2);
    spawn(async move { drop(sleep) }).await.unwrap();
    // Its reactor looks at the returned timers.
    yield_now().await;
  });
  assert_eq!(Arc::strong_count(&noop), 1);
}

/// Reads and writes of one connection run in two tasks, which move while they wait.
#[test]
#[cfg_attr(miri, ignore)]
fn sockets_wake_tasks_that_move() {
  let rt = runtime(4);
  let stop = keep_busy(&rt, 2);
  let threads = Arc::new(Mutex::new(HashSet::new()));
  let t = threads.clone();
  rt.block_on(async move {
    let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let addr = listener.local_addr().unwrap();
    const N_CONNECTIONS: usize = 50;
    const N_ROUNDS: usize = 200;
    let t2 = t.clone();
    let server = spawn(async move {
      for _ in 0..N_CONNECTIONS {
        let (mut stream, _) = listener.accept().await.unwrap();
        drop(spawn(checked(
          async move {
            let mut buf = [0; 1000];
            loop {
              let n = stream.read(&mut buf).await.unwrap();
              if n == 0 {
                return;
              }
              stream.write_all(&buf[..n]).await.unwrap();
            }
          },
          &t2,
        )));
      }
    });
    let clients: Vec<_> = (0..N_CONNECTIONS)
      .map(|i| {
        let t = t.clone();
        spawn(async move {
          let (mut read, mut write) = TcpStream::connect(addr).await.unwrap().into_split();
          let writer = spawn(checked(
            async move {
              for round in 0..N_ROUNDS {
                let message = [(i + round) as u8; 300];
                write.write_all(&message).await.unwrap();
                if round % 5 == 0 {
                  yield_now().await;
                }
              }
              write
            },
            &t,
          ));
          let reader = spawn(checked(
            async move {
              for round in 0..N_ROUNDS {
                let mut message = [0; 300];
                read.read_exact(&mut message).await.unwrap();
                assert_eq!(message, [(i + round) as u8; 300]);
              }
            },
            &t,
          ));
          reader.await.unwrap();
          drop(writer.await.unwrap());
        })
      })
      .collect();
    for client in clients {
      client.await.unwrap();
    }
    server.await.unwrap();
  });
  stop.store(true, SeqCst);
  assert!(threads.lock().unwrap().len() > 1);
}

/// A worker's reactor notes events while the thread of `block_on` polls the socket over and over.
#[test]
#[cfg_attr(miri, ignore)]
fn no_socket_event_is_lost_during_a_poll_on_another_thread() {
  poll_a_socket_over_and_over(true);
}

/// The socket moves to the worker when it first waits.
#[test]
#[cfg_attr(miri, ignore)]
fn no_socket_event_is_lost_when_a_worker_takes_a_socket_over() {
  poll_a_socket_over_and_over(false);
}

fn poll_a_socket_over_and_over(worker_connects: bool) {
  use std::io::{Read, Write};
  const N_ROUNDS: usize = 20_000;
  let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
  let addr = listener.local_addr().unwrap();
  let peer = thread::spawn(move || {
    let (mut stream, _) = listener.accept().unwrap();
    stream.set_nodelay(true).unwrap();
    let mut byte = [0];
    for _ in 0..N_ROUNDS {
      stream.read_exact(&mut byte).unwrap();
      stream.write_all(&byte).unwrap();
    }
  });
  let rt = runtime(1);
  rt.block_on(async {
    let connect = TcpStream::connect(addr);
    let mut stream = if worker_connects { spawn(connect).await.unwrap() } else { connect.await }.unwrap();
    stream.set_nodelay(true).unwrap();
    let echo = async move {
      let mut byte = [0];
      for round in 0..N_ROUNDS {
        stream.write_all(&[round as u8]).await.unwrap();
        // Then waits in earnest, now and then just when the answer comes.
        let mut n_tries = round % 100;
        let mut read = pin!(stream.read_exact(&mut byte));
        poll_fn(|cx| loop {
          let result = read.as_mut().poll(cx);
          if result.is_ready() || n_tries == 0 {
            return result;
          }
          n_tries -= 1;
        })
        .await
        .unwrap();
        assert_eq!(byte, [round as u8]);
      }
    };
    if worker_connects { echo.await } else { spawn(echo).await.unwrap() }
  });
  peer.join().unwrap();
}

/// Notes the thread of each wake, which for a socket is that of its reactor.
struct NoteWake {
  waker: Waker,
  threads: Mutex<Vec<ThreadId>>,
}

impl std::task::Wake for NoteWake {
  fn wake(self: Arc<Self>) {
    self.threads.lock().unwrap().push(thread::current().id());
    self.waker.wake_by_ref();
  }
}

/// Accepts `n` sockets in `block_on`, whose clients then send twice. Returns the worker that has each.
/// With `one_by_one`, the workers sleep before each. With `is_waker_foreign`, even the first poll has another
/// waker than that of the task.
fn workers_of_new_sockets(rt: &StealingRuntime, n: usize, one_by_one: bool, is_waker_foreign: bool) -> Vec<ThreadId> {
  let workers = rt.block_on(async {
    let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let addr = listener.local_addr().unwrap();
    let clients: Vec<_> = (0..n).map(|_| std::net::TcpStream::connect(addr).unwrap()).collect();
    let mut servers = Vec::new();
    for _ in 0..n {
      if one_by_one {
        sleep(Duration::from_millis(1)).await;
      }
      let (mut stream, _) = listener.accept().await.unwrap();
      servers.push(spawn(async move {
        let mut threads = Vec::new();
        for is_noted in [is_waker_foreign, true] {
          let mut note = None;
          let mut buf = [0];
          let mut read = pin!(stream.read(&mut buf));
          let n_read = poll_fn(|cx| {
            if !is_noted {
              return read.as_mut().poll(cx);
            }
            let new = Arc::new(NoteWake { waker: cx.waker().clone(), threads: Mutex::default() });
            let result = read.as_mut().poll(&mut Context::from_waker(&new.clone().into()));
            if result.is_pending() {
              note = Some(new);
            }
            result
          })
          .await;
          assert_eq!(n_read.unwrap(), 1);
          threads = note.map_or(Vec::new(), |note| note.threads.lock().unwrap().clone());
        }
        threads.last().copied()
      }));
    }
    for _ in 0..2 {
      sleep(Duration::from_millis(10)).await;
      for mut client in &clients {
        std::io::Write::write_all(&mut client, &[1]).unwrap();
      }
    }
    let mut workers = Vec::new();
    for server in servers {
      workers.extend(server.await.unwrap());
    }
    workers
  });
  // None stayed with the reactor of `block_on`. A read whose bytes were there first noted no thread.
  assert!(!workers.contains(&thread::current().id()));
  workers
}

/// Else the few workers that have most sockets are the only ones that wake tasks.
#[test]
fn new_sockets_spread_over_the_workers() {
  let n_tries = if cfg!(miri) { 1 } else { 9 };
  let most = [true, false].map(|one_by_one| {
    let mut most = Vec::new();
    for _ in 0..n_tries {
      let workers = workers_of_new_sockets(&runtime(4), 40, one_by_one, false);
      let n_of = |worker| workers.iter().filter(|w| **w == worker).count();
      most.push(workers.iter().map(|w| n_of(*w)).max().unwrap_or(0));
    }
    most.sort();
    most
  });
  // Mostly 11 of 40. But if all come at once, and the other workers have no core, one takes many. So only the
  // first is certain enough. There, one worker would have all 40 if no task went to another one.
  assert!(cfg!(miri) || most[0][n_tries / 2] <= 14, "most sockets of one worker: {most:?}");
}

/// The runtime ends while tasks still go from one worker to the next. Each is dropped once.
#[test]
fn a_shutdown_finds_tasks_that_are_handed_over() {
  for round in 0..if cfg!(miri) { 4 } else { 200 } {
    let rt = runtime(4);
    let task = Arc::new(());
    let mut clients = Vec::new();
    rt.block_on(async {
      let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
      for _ in 0..12 {
        clients.push(std::net::TcpStream::connect(listener.local_addr().unwrap()).unwrap());
        let (mut stream, _) = listener.accept().await.unwrap();
        let task = task.clone();
        drop(spawn(async move {
          let _task = task;
          let _ = stream.read(&mut [0; 1]).await;
        }));
      }
    });
    spin(std::time::Duration::from_micros(round));
    drop(rt);
    assert_eq!(Arc::strong_count(&task), 1);
  }
}

/// A task whose socket has another waker cannot go to the shared queue, so that socket moves at once.
#[test]
fn new_sockets_work_with_foreign_wakers_and_with_a_single_worker() {
  for (n_workers, is_waker_foreign) in [(1, false), (1, true), (4, true)] {
    workers_of_new_sockets(&runtime(n_workers), 10, false, is_waker_foreign);
  }
}

#[test]
#[cfg_attr(miri, ignore)]
fn a_socket_made_in_block_on_works_afterwards() {
  let rt = runtime(2);
  let (a, b) = rt.block_on(async {
    (UdpSocket::bind("127.0.0.1:0").await.unwrap(), UdpSocket::bind("127.0.0.1:0").await.unwrap())
  });
  let addr = b.local_addr().unwrap();
  let echo = rt.handle().spawn(async move {
    let mut buf = [0; 10];
    for _ in 0..100 {
      assert_eq!(b.recv_from(&mut buf).await.unwrap().0, 3);
    }
  });
  let (tx, rx) = std::sync::mpsc::channel();
  drop(rt.handle().spawn(async move {
    echo.await.unwrap();
    tx.send(()).unwrap();
  }));
  drop(rt.handle().spawn(async move {
    for _ in 0..100 {
      a.send_to(b"abc", addr).await.unwrap();
      sleep(Duration::from_millis(1)).await;
    }
  }));
  rx.recv_timeout(std::time::Duration::from_secs(20)).expect("the socket's events were lost");
  assert_eq!(rt.block_on(async { 1 }), 1);
}

#[test]
fn block_on_can_yield_and_be_woken_by_its_own_poll() {
  let rt = runtime(1);
  rt.block_on(async {
    for _ in 0..10 {
      yield_now().await;
      let mut is_first = true;
      poll_fn(|cx| {
        cx.waker().wake_by_ref();
        if std::mem::take(&mut is_first) { Poll::Pending } else { Poll::Ready(()) }
      })
      .await;
    }
  });
  let panicked = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| rt.block_on(async { panic!("block_on's future panics") })));
  assert!(panicked.is_err());
  let (tx, rx) = oneshot::channel();
  rt.block_on(async {
    drop(spawn(async move { tx.send(5) }));
    assert_eq!(rx.await.ok(), Some(5));
    // Its threads never end, which Miri reports.
    if !cfg!(miri) {
      assert_eq!(spawn_blocking(|| 6).await.unwrap(), 6);
    }
  });
}

/// Two runtimes of this kind, and a one-thread runtime, wake each other's tasks.
#[test]
fn runtimes_wake_each_other() {
  let (a, b) = (runtime(2), runtime(2));
  let n = 5 * SCALE;
  let (to_b, mut from_a) = mpsc::channel(1);
  let (to_a, mut from_b) = mpsc::channel(1);
  let echo = b.handle().spawn(async move {
    while let Some(i) = from_a.recv().await {
      to_a.send(i).await.ok().unwrap();
    }
  });
  let one = lion::Runtime::new().unwrap();
  one.block_on(async {
    a.handle().spawn(async move {
      for i in 0..n {
        to_b.send(i).await.ok().unwrap();
        assert_eq!(from_b.recv().await, Some(i));
      }
    })
    .await
    .unwrap();
    echo.await.unwrap();
    assert_eq!(block_in_place(|| a.block_on(async { spawn(async { 7 }).await.unwrap() })), 7);
    yield_now().await;
    assert_eq!(spawn(async { 8 }).await.unwrap(), 8);
  });
}
