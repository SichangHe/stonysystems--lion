// A wake of `block_on`'s own future must end the executor's wait at once. The executor sleeps
// for up to 100 ms when idle, so a wake it misses shows up as a delay of that length.

use lion_executor::{spawn, Runtime};
use lion_utility::{time::sleep, yield_now};
use std::future::{poll_fn, Future};
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::pin::pin;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use std::task::{Context, Poll, Wake, Waker};
use std::time::{Duration, Instant};

/// Well below the 100 ms sleep, well above scheduling noise.
const LIMIT: Duration = Duration::from_millis(50);

#[derive(Clone, Default)]
struct Signal(Arc<(AtomicBool, Mutex<Option<Waker>>)>);

impl Signal {
  fn send(&self) {
    self.0.0.store(true, Ordering::SeqCst);
    if let Some(waker) = self.0.1.lock().unwrap().take() {
      waker.wake();
    }
  }

  async fn wait(&self) {
    poll_fn(|cx| {
      *self.0.1.lock().unwrap() = Some(cx.waker().clone());
      if self.0.0.load(Ordering::SeqCst) { Poll::Ready(()) } else { Poll::Pending }
    })
    .await
  }
}

/// Runs `round` several times and checks the median, so that one slow round on a busy
/// machine does not fail the test.
fn assert_no_sleep(mut round: impl FnMut()) {
  let mut times: Vec<_> = (0..9)
    .map(|_| {
      let start = Instant::now();
      round();
      start.elapsed()
    })
    .collect();
  times.sort();
  assert!(times[4] < LIMIT, "round times: {times:?}");
}

#[test]
fn wake_from_a_task() {
  let rt = Runtime::new().unwrap();
  assert_no_sleep(|| {
    rt.block_on(async {
      // `spawn` interrupts the next sleep. Yield until that has passed.
      let task = spawn(async {
        for _ in 0..3 {
          yield_now().await;
        }
      });
      task.await.unwrap()
    })
  });
}

#[test]
fn wake_from_another_thread_while_a_task_runs() {
  let rt = Runtime::new().unwrap();
  assert_no_sleep(|| {
    rt.block_on(async {
      let signal = Signal::default();
      let sender = signal.clone();
      drop(spawn(async move { std::thread::spawn(move || sender.send()).join().unwrap() }));
      signal.wait().await;
    })
  });
}

#[test]
fn wake_from_its_own_poll() {
  let rt = Runtime::new().unwrap();
  assert_no_sleep(|| {
    rt.block_on(async {
      let mut left = 3;
      poll_fn(|cx| {
        if left == 0 {
          return Poll::Ready(());
        }
        left -= 1;
        cx.waker().wake_by_ref();
        Poll::Pending
      })
      .await
    })
  });
}

/// Sends from another thread at varying moments around the executor's decision to sleep.
#[test]
fn wake_from_another_thread_around_the_park() {
  let rt = Runtime::new().unwrap();
  let n_rounds = 5_000;
  let mut n_slow = 0;
  for i in 0..n_rounds {
    let signal = Signal::default();
    let ready = Arc::new(AtomicBool::new(false));
    let (sender, go) = (signal.clone(), ready.clone());
    let thread = std::thread::spawn(move || {
      while !go.load(Ordering::SeqCst) {
        std::hint::spin_loop();
      }
      for _ in 0..i % 500 {
        std::hint::spin_loop();
      }
      sender.send();
    });
    let start = Instant::now();
    rt.block_on(async {
      let mut wait = pin!(signal.wait());
      poll_fn(|cx| {
        let result = wait.as_mut().poll(cx);
        ready.store(true, Ordering::SeqCst);
        result
      })
      .await
    });
    n_slow += (start.elapsed() >= LIMIT) as usize;
    thread.join().unwrap();
    assert!(n_slow <= n_rounds / 1000, "{n_slow} of the first {} rounds slept", i + 1);
  }
}

#[test]
fn wake_before_a_nested_block_on() {
  let rt = Runtime::new().unwrap();
  assert_no_sleep(|| {
    let mut first = true;
    rt.block_on(poll_fn(|cx| {
      if !first {
        return Poll::Ready(());
      }
      first = false;
      cx.waker().wake_by_ref();
      rt.block_on(async {});
      Poll::Pending
    }))
  });
}

#[test]
fn wake_before_a_nested_block_on_that_panics() {
  let rt = Runtime::new().unwrap();
  assert_no_sleep(|| {
    let mut first = true;
    rt.block_on(poll_fn(|cx| {
      if !first {
        return Poll::Ready(());
      }
      first = false;
      cx.waker().wake_by_ref();
      let nested = catch_unwind(AssertUnwindSafe(|| rt.block_on(async { panic!("on purpose") })));
      assert!(nested.is_err());
      Poll::Pending
    }))
  });
}

/// Wakes a task when it is dropped.
struct WakesWhenDropped(Waker);

impl Wake for WakesWhenDropped {
  fn wake(self: Arc<Self>) {}
}

impl Drop for WakesWhenDropped {
  fn drop(&mut self) {
    self.0.wake_by_ref();
  }
}

/// The executor keeps the timer that was dropped last until just before its sleep, and the timer's waker
/// with it.
#[test]
fn wake_by_the_waker_of_a_dropped_timer() {
  let rt = Runtime::new().unwrap();
  let wait = || {
    let mut is_first = true;
    poll_fn(move |cx| {
      if !std::mem::take(&mut is_first) {
        return Poll::Ready(());
      }
      let waker = Waker::from(Arc::new(WakesWhenDropped(cx.waker().clone())));
      let mut timer = Box::pin(sleep(Duration::from_secs(10)));
      assert!(timer.as_mut().poll(&mut Context::from_waker(&waker)).is_pending());
      Poll::Pending
    })
  };
  assert_no_sleep(|| rt.block_on(async { spawn(wait()).await.unwrap() }));
  assert_no_sleep(|| rt.block_on(wait()));
}
