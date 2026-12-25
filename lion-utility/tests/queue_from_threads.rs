//! Several threads at the one queue of a worker: at once, in order, while the worker goes to
//! sleep, and while the runtime goes away. Run these under Miri too.

use lion_executor::{spawn, Runtime};
use std::future::{poll_fn, Future};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::SeqCst};
use std::sync::{mpsc, Arc, Mutex};
use std::task::{Poll, Waker};

const N_THREADS: usize = 3;

struct CountDrop(Arc<AtomicUsize>);

impl Drop for CountDrop {
  fn drop(&mut self) {
    self.0.fetch_add(1, SeqCst);
  }
}

/// Hands its waker over once, and returns when polled again.
fn hand_over_waker(to: mpsc::Sender<Waker>) -> impl Future<Output = ()> + Send {
  let mut is_first = true;
  poll_fn(move |cx| {
    if !std::mem::take(&mut is_first) {
      return Poll::Ready(());
    }
    // If nobody listens any more, nobody will wake this task either.
    let _ = to.send(cx.waker().clone());
    Poll::Pending
  })
}

#[test]
fn spawns_and_wakes_of_all_threads_run_in_the_order_they_came() {
  let log = Arc::new(Mutex::new(Vec::new()));
  let runtime = Runtime::new().unwrap();
  let handle = runtime.handle().clone();
  runtime.block_on(async {
    let (send, wakers) = mpsc::channel();
    let push = |name| {
      let log = log.clone();
      move || log.lock().unwrap().push(name)
    };
    let (first, last) = (push("woken here"), push("woken there"));
    let mut tasks = vec![
      spawn({ let wait = hand_over_waker(send.clone()); async move { wait.await; first() } }),
      spawn({ let wait = hand_over_waker(send); async move { wait.await; last() } }),
    ];
    // Both of them run before this one, which joins behind them.
    spawn(async {}).await.unwrap();
    let here = wakers.recv().unwrap();
    let there = wakers.recv().unwrap();
    let (a, b, c) = (push("spawned there 1"), push("spawned there 2"), push("spawned here"));
    // The worker is in one turn all the time.
    here.wake();
    tasks.extend(std::thread::spawn(move || {
      let one = handle.spawn(async move { a() });
      there.wake();
      [one, handle.spawn(async move { b() })]
    }).join().unwrap());
    tasks.push(spawn(async move { c() }));
    for task in tasks {
      task.await.unwrap();
    }
  });
  let log = log.lock().unwrap();
  assert_eq!(*log, ["woken here", "spawned there 1", "woken there", "spawned there 2", "spawned here"]);
}

/// Each wake comes about when the worker goes to sleep. A lost one would hang this test.
#[test]
fn no_wake_is_lost_while_the_worker_falls_asleep() {
  let n_rounds = if cfg!(miri) { 20 } else { 20_000 };
  let (send, wakers) = mpsc::channel::<Waker>();
  let waker_thread = std::thread::spawn(move || wakers.into_iter().for_each(Waker::wake));
  Runtime::new().unwrap().block_on(async move {
    spawn(async move {
      for _ in 0..n_rounds {
        hand_over_waker(send.clone()).await;
      }
    })
    .await
    .unwrap();
  });
  waker_thread.join().unwrap();
}

/// Whether a spawn or a wake comes before, during or after the end of the runtime, each future is
/// dropped, exactly once.
#[test]
fn spawns_and_wakes_race_with_the_end_of_the_runtime() {
  // The limit on tasks keeps the queue from growing faster than the worker empties it.
  let (n_rounds, max_tasks) = if cfg!(miri) { (4, 20) } else { (500, 1000) };
  for round in 0..n_rounds {
    let runtime = Runtime::new().unwrap();
    let (n_made, n_dropped) = <(Arc<AtomicUsize>, Arc<AtomicUsize>)>::default();
    let stop = Arc::new(AtomicBool::new(false));
    let threads = [(); N_THREADS].map(|_| {
      let (handle, stop) = (runtime.handle().clone(), stop.clone());
      let (n_made, n_dropped) = (n_made.clone(), n_dropped.clone());
      std::thread::spawn(move || {
        let (send, wakers) = mpsc::channel();
        for _ in 0..max_tasks {
          if stop.load(SeqCst) {
            break;
          }
          n_made.fetch_add(1, SeqCst);
          let (guard, wait) = (CountDrop(n_dropped.clone()), hand_over_waker(send.clone()));
          drop(handle.spawn(async move {
            let _guard = guard;
            wait.await;
            std::future::pending::<()>().await
          }));
          wakers.try_iter().for_each(|waker| {
            waker.wake_by_ref();
            waker.wake();
          });
        }
      })
    });
    runtime.block_on(async {
      for _ in 0..round % 7 {
        spawn(async {}).await.unwrap();
      }
    });
    drop(runtime);
    stop.store(true, SeqCst);
    threads.into_iter().for_each(|t| t.join().unwrap());
    assert_eq!(n_made.load(SeqCst), n_dropped.load(SeqCst), "round {round}");
  }
}
