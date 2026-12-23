// A spawn must keep the executor from sleeping, or end its sleep, whichever thread it comes from
// and whatever the executor does just then. If one is missed, the task waits until the park
// times out, after 100 ms, which these tests notice.

use lion_executor::{spawn, Runtime, RuntimeBuilder};
use lion_utility::sync::oneshot;
use lion_utility::time::{sleep, timeout};
use lion_utility::yield_now;
use std::future::{poll_fn, Future};
use std::hint::spin_loop;
use std::pin::pin;
use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};
use std::sync::{Arc, Barrier};
use std::task::{Context, Poll, Wake, Waker};
use std::time::{Duration, Instant};

const ROUNDS: usize = if cfg!(miri) { 10 } else { 20_000 };
const SLOW: Duration = Duration::from_millis(50);

/// The machine may be busy, hence not 0.
fn assert_few(n_slow: usize) {
  assert!(cfg!(miri) || n_slow < 5, "{n_slow} spawns waited for the park");
}

/// After `pop_injection` ran, with no polls left in the tick.
#[test]
fn spawn_after_a_wake_from_another_thread_does_not_wait_for_the_park() {
  let rt = RuntimeBuilder::new().event_interval(1).build().unwrap();
  rt.block_on(async {
    spawn(async {
      let mut times = Vec::new();
      for _ in 0..5 {
        // This wake ends a park and leaves the interrupt flag set.
        let (tx, rx) = oneshot::channel::<()>();
        let t = std::thread::spawn(move || {
          std::thread::sleep(Duration::from_millis(10));
          let _ = tx.send(());
        });
        rx.await.ok();
        t.join().unwrap();
        yield_now().await;
        let start = Instant::now();
        spawn(async {}).await.unwrap();
        times.push(start.elapsed());
      }
      assert!(cfg!(miri) || times.iter().all(|t| *t < SLOW), "{times:?}");
    })
    .await
    .unwrap();
  });
}

/// The own thread, from `block_on`'s future and from a task, at each place in a tick.
#[test]
fn a_spawn_on_the_own_thread_does_not_wait_for_the_park() {
  for interval in [1, 2, 3, 61] {
    let rt = RuntimeBuilder::new().event_interval(interval).build().unwrap();
    let slow = |n: usize| async move {
      for _ in 0..n {
        yield_now().await;
      }
      let start = Instant::now();
      spawn(async {}).await.unwrap();
      let once = start.elapsed();
      // One that nothing here waits for otherwise.
      let (tx, rx) = oneshot::channel();
      drop(spawn(async move { drop(spawn(async move { tx.send(()) })) }));
      rx.await.unwrap();
      (once > SLOW) as usize + (start.elapsed() - once > SLOW) as usize
    };
    let mut n_slow = 0;
    for round in 0..ROUNDS / 100 {
      n_slow += rt.block_on(slow(round % 4));
      n_slow += rt.block_on(rt.spawn(slow(round % 4))).unwrap();
    }
    assert_few(n_slow);
  }
}

/// Between the executor's last look at its queues and its sleep: a timer that is dropped leaves
/// the reactor inside the next park, and its waker's destructor may spawn.
#[test]
fn a_spawn_by_a_destructor_in_the_park_does_not_wait_for_it() {
  struct SpawnOnDrop(std::sync::Mutex<Option<oneshot::Sender<()>>>);
  impl Wake for SpawnOnDrop {
    fn wake(self: Arc<Self>) {}
  }
  impl Drop for SpawnOnDrop {
    fn drop(&mut self) {
      let tx = self.0.get_mut().unwrap().take().unwrap();
      drop(spawn(async move { tx.send(()) }));
    }
  }
  for from_task in [false, true] {
    let round = async {
      let (tx, rx) = oneshot::channel();
      let waker = Waker::from(Arc::new(SpawnOnDrop(std::sync::Mutex::new(Some(tx)))));
      let mut timer = Box::pin(sleep(Duration::from_secs(1000)));
      assert!(timer.as_mut().poll(&mut Context::from_waker(&waker)).is_pending());
      drop(waker);
      let start = Instant::now();
      drop(timer);
      rx.await.unwrap();
      start.elapsed()
    };
    let rt = Runtime::new().unwrap();
    let time = if from_task { rt.block_on(rt.spawn(round)).unwrap() } else { rt.block_on(round) };
    assert!(cfg!(miri) || time < SLOW, "{time:?}");
  }
}

/// Several threads spawn, each at varying times after its last task ran, so as to hit each
/// moment on the executor's way to sleep. With `spawns_too`, the executor's own thread spawns
/// meanwhile: such a spawn sets the interrupt flag, and theirs then write nothing.
fn spawn_from_threads(n_threads: usize, event_interval: usize, spawns_too: bool) {
  let rt = RuntimeBuilder::new().event_interval(event_interval).build().unwrap();
  let start = Arc::new(Barrier::new(n_threads));
  let n_running = Arc::new(AtomicUsize::new(n_threads));
  let (all_done, done) = oneshot::channel::<()>();
  let all_done = Arc::new(std::sync::Mutex::new(Some(all_done)));
  let threads: Vec<_> = (0..n_threads)
    .map(|thread| {
      let handle = rt.handle().clone();
      let (start, n_running, all_done) = (start.clone(), n_running.clone(), all_done.clone());
      std::thread::spawn(move || {
        let n_ran = Arc::new(AtomicUsize::new(0));
        let mut n_slow = 0;
        start.wait();
        for round in 1..=ROUNDS {
          for _ in 0..(round * (thread + 1)) % 200 {
            spin_loop();
          }
          let start = Instant::now();
          let ran = n_ran.clone();
          drop(handle.spawn(async move { ran.store(round, SeqCst) }));
          while n_ran.load(SeqCst) != round {
            assert!(start.elapsed() < Duration::from_secs(60), "spawn {round} was lost");
            std::thread::yield_now();
          }
          n_slow += (start.elapsed() > SLOW) as usize;
        }
        if n_running.fetch_sub(1, SeqCst) == 1 {
          all_done.lock().unwrap().take().unwrap().send(()).unwrap();
        }
        n_slow
      })
    })
    .collect();
  let mut n_slow = 0;
  rt.block_on(async {
    let mut done = pin!(done);
    while spawns_too {
      let is_done = poll_fn(|cx| Poll::Ready(done.as_mut().poll(cx).is_ready())).await;
      if is_done {
        return;
      }
      let start = Instant::now();
      // From a task, and then sometimes a sleep.
      spawn(async { drop(spawn(async {})) }).await.unwrap();
      n_slow += (start.elapsed() > SLOW) as usize;
      if timeout(Duration::from_micros(1), done.as_mut()).await.is_ok() {
        return;
      }
    }
    done.await.unwrap();
  });
  for thread in threads {
    n_slow += thread.join().unwrap();
  }
  assert_few(n_slow);
}

#[test]
fn spawns_from_one_thread_end_the_park() {
  spawn_from_threads(1, 61, false);
}

#[test]
fn spawns_from_several_threads_end_the_park() {
  spawn_from_threads(3, 61, false);
  spawn_from_threads(3, 1, false);
}

#[test]
fn spawns_from_several_threads_and_the_own_one_end_the_park() {
  spawn_from_threads(3, 61, true);
  spawn_from_threads(2, 1, true);
}
