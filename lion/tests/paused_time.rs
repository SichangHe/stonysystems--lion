//! Time that is paused, set forward, and jumps to the next timer. The first part is from
//! Tokio's `time_pause.rs` and `test_clock.rs` (MIT, `lion-utility/tests/LICENSE-tokio`).

use lion::runtime::{Builder, Runtime};
use lion::time::{self, Duration, Instant};
use std::future::Future;
use std::pin::{pin, Pin};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::Arc;
use std::task::{Context, Poll, Wake, Waker};

fn ms(n: u64) -> Duration {
  Duration::from_millis(n)
}

#[derive(Default)]
struct Woken(AtomicBool);

impl Wake for Woken {
  fn wake(self: Arc<Self>) {
    self.0.store(true, Ordering::Relaxed);
  }
}

fn poll<F: Future>(future: Pin<&mut F>) -> Poll<F::Output> {
  future.poll(&mut Context::from_waker(Waker::noop()))
}

#[lion::test]
async fn pause_time_in_task() {
  lion::spawn(async { time::pause() }).await.unwrap();
  let now = Instant::now();
  std::thread::sleep(ms(2));
  assert_eq!(now, Instant::now());
}

#[lion::test(flavor = "multi_thread", worker_threads = 2)]
async fn no_pause_with_several_threads() {
  assert!(lion::spawn(async { time::pause() }).await.unwrap_err().is_panic());
}

#[lion::test(start_paused = true)]
async fn start_paused() {
  let now = Instant::now();
  for _ in 0..5 {
    std::thread::sleep(ms(1));
    assert_eq!(now, Instant::now());
  }
}

#[test]
fn paused_time_is_deterministic() {
  #[lion::main(start_paused = true)]
  async fn run() -> Vec<Duration> {
    let (mut x, mut times) = (1u64, vec![]);
    let start = Instant::now();
    for _ in 0..if cfg!(miri) { 20 } else { 10_000 } {
      x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
      time::sleep(Duration::from_micros((x >> 33) % 1_000_000)).await;
      times.push(start.elapsed());
    }
    times
  }
  let real = std::time::Instant::now();
  assert_eq!(run(), run());
  // About three hours of sleep.
  assert!(cfg!(miri) || real.elapsed() < Duration::from_secs(20));
}

#[lion::test(start_paused = true)]
async fn advance_after_poll() {
  time::sleep(ms(1)).await;
  let start = Instant::now();
  let mut sleep = pin!(time::sleep_until(start + ms(300)));
  assert!(poll(sleep.as_mut()).is_pending());
  time::advance(ms(100)).await;
  assert_eq!(start.elapsed(), ms(100));
  assert!(poll(sleep.as_mut()).is_pending());
  time::advance(ms(200)).await;
  sleep.await;
  assert_eq!(start.elapsed(), ms(300));
}

#[lion::test(start_paused = true)]
async fn advance_less_than_a_tick() {
  let start = Instant::now();
  for us in [51_592, 1, 3_141_592] {
    let now = Instant::now();
    time::advance(Duration::from_micros(us)).await;
    assert_eq!(now.elapsed(), Duration::from_micros(us));
  }
  assert_eq!(start.elapsed(), Duration::from_micros(3_193_185));
}

#[lion::test(start_paused = true)]
async fn advance_multi_with_timer() {
  let woken = Arc::new(Woken::default());
  let waker = Waker::from(woken.clone());
  let mut cx = Context::from_waker(&waker);
  let mut sleep = pin!(time::sleep(ms(1)));
  assert!(sleep.as_mut().poll(&mut cx).is_pending());
  for _ in 0..3 {
    time::advance(Duration::from_micros(250)).await;
    assert!(sleep.as_mut().poll(&mut cx).is_pending());
  }
  time::advance(Duration::from_micros(250)).await;
  assert!(woken.0.load(Ordering::Relaxed));
  assert!(sleep.as_mut().poll(&mut cx).is_ready());
}

#[lion::test(start_paused = true)]
async fn interval() {
  let start = Instant::now();
  let mut interval = time::interval_at(start, ms(300));
  for i in 0..4 {
    assert_eq!(interval.tick().await, start + i * ms(300));
  }
  assert_eq!(start.elapsed(), ms(900));
}

#[lion::test(start_paused = true)]
async fn resume_goes_on_from_the_paused_time() {
  let start = Instant::now();
  time::advance(Duration::from_secs(10)).await;
  time::resume();
  let resumed = Instant::now();
  assert!(resumed >= start + Duration::from_secs(10));
  std::thread::sleep(ms(1));
  assert!(resumed.elapsed() >= ms(1));
  time::pause();
  let paused = Instant::now();
  assert!(paused >= resumed + ms(1));
  std::thread::sleep(ms(1));
  assert_eq!(paused, Instant::now());
}

#[lion::test(start_paused = true)]
#[should_panic(expected = "time is already frozen")]
async fn freezing_time_while_frozen_panics() {
  time::pause();
}

#[lion::test]
#[should_panic(expected = "time is not frozen")]
async fn advancing_time_when_time_is_not_frozen_panics() {
  time::advance(ms(1)).await;
}

#[lion::test]
#[should_panic(expected = "time is not frozen")]
async fn resuming_time_when_not_frozen_panics() {
  time::resume();
}

#[test]
#[cfg_attr(miri, ignore = "Miri has no Unix datagrams")]
fn what_is_ready_comes_before_the_next_timer() {
  use lion::net::UnixDatagram;
  paused().block_on(async {
    let start = Instant::now();
    let (a, b) = UnixDatagram::pair().unwrap();
    let mut buf = [0];
    lion::join!(
      async {
        a.send(&[1]).await.unwrap();
        time::sleep(ms(100)).await;
      },
      async {
        b.recv(&mut buf).await.unwrap();
        assert_eq!(start.elapsed(), Duration::ZERO);
      },
    );
    assert_eq!(start.elapsed(), ms(100));
    a.send(&[1]).await.unwrap();
    let task = lion::spawn(async move {
      b.recv(&mut [0]).await.unwrap();
      assert_eq!(start.elapsed(), ms(100));
    });
    time::sleep(ms(100)).await;
    task.await.unwrap();
    assert_eq!(start.elapsed(), ms(200));
  });
}

// From here on not from Tokio.

fn paused() -> Runtime {
  Builder::new_current_thread().enable_all().start_paused(true).build().unwrap()
}

#[lion::test(start_paused = true)]
async fn timers_end_in_order_and_on_time() {
  let start = Instant::now();
  let ends = [70_000, 5, 300, 5, 1].map(|n| {
    lion::spawn(async move {
      time::sleep(ms(n)).await;
      assert_eq!(start.elapsed(), ms(n));
    })
  });
  for end in ends {
    end.await.unwrap();
  }
}

#[lion::test(start_paused = true)]
async fn time_stands_still_while_a_closure_blocks() {
  let start = Instant::now();
  let timer = lion::spawn(time::sleep(Duration::from_secs(5)));
  let inside = lion::task::spawn_blocking(|| {
    std::thread::sleep(ms(30));
    Instant::now()
  });
  // The closure's thread has the runtime's clock too.
  assert_eq!(inside.await.unwrap(), start);
  assert_eq!(start.elapsed(), Duration::ZERO);
  timer.await.unwrap();
  assert_eq!(start.elapsed(), Duration::from_secs(5));
}

#[test]
fn no_timer_ends_early_after_another_runtime_was_ahead() {
  paused().block_on(time::sleep(Duration::from_secs(3600)));
  let ahead = paused();
  ahead.block_on(async {
    time::sleep(Duration::from_secs(3600)).await;
    // One on the real clock, inside.
    lion::task::block_in_place(real_sleep);
  });
  real_sleep();
  let before = std::time::Instant::now();
  ahead.block_on(time::sleep(Duration::from_secs(3600)));
  assert!(before.elapsed() < Duration::from_secs(20));
}

fn real_sleep() {
  let start = std::time::Instant::now();
  Runtime::new().unwrap().block_on(async {
    time::sleep(ms(5)).await;
    assert!(Instant::now().into_std() <= std::time::Instant::now());
  });
  assert!(start.elapsed() >= ms(5));
}

/// The receiver already waits when the message is sent, so only the reactor knows of it.
#[test]
#[cfg_attr(miri, ignore = "Miri has no Unix datagrams")]
fn an_event_comes_before_the_next_timer() {
  use lion::net::UnixDatagram;
  paused().block_on(async {
    let start = Instant::now();
    let (a, b) = UnixDatagram::pair().unwrap();
    let mut buf = [0];
    lion::join!(
      async {
        b.recv(&mut buf).await.unwrap();
        assert_eq!(start.elapsed(), Duration::ZERO);
      },
      async {
        a.send(&[1]).await.unwrap();
        time::sleep(ms(100)).await;
      },
    );
  });
}

/// Nothing to jump to: the runtime waits for the other thread.
#[lion::test(start_paused = true)]
async fn a_wake_from_another_thread_without_timers() {
  let start = Instant::now();
  let (tx, rx) = lion::sync::oneshot::channel();
  std::thread::spawn(move || {
    std::thread::sleep(ms(10));
    tx.send(()).unwrap();
  });
  rx.await.unwrap();
  assert_eq!(start.elapsed(), Duration::ZERO);
}

#[test]
#[should_panic(expected = "outside a runtime")]
fn pause_without_a_runtime_panics() {
  time::pause();
}

#[test]
#[should_panic(expected = "start_paused")]
fn start_paused_with_several_threads_panics() {
  let _ = Builder::new_multi_thread().start_paused(true).build();
}

/// Nobody waits for the closures, so only their end can tell the runtime to go on.
#[test]
#[cfg_attr(miri, ignore)] // It measures time.
fn time_goes_on_when_a_blocking_closure_ends() {
  let start = std::time::Instant::now();
  let rt = lion::runtime::Builder::new_current_thread().start_paused(true).build().unwrap();
  rt.block_on(async {
    for _ in 0..20 {
      drop(lion::task::spawn_blocking(|| std::thread::sleep(std::time::Duration::from_millis(5))));
      lion::time::sleep(std::time::Duration::from_secs(3600)).await;
    }
  });
  assert!(start.elapsed() < std::time::Duration::from_secs(1), "{:?}", start.elapsed());
}
