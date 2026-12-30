//! Timers and sockets that outlive the place where they were made.

use lion_executor::Runtime;
use lion_utility::net::UdpSocket;
use lion_utility::task::yield_now;
use lion_utility::time::{sleep, Duration, Instant, Sleep};
use std::future::{poll_fn, Future};
use std::pin::Pin;
use std::sync::Arc;
use std::task::{Context, Poll, Wake, Waker};

const LONG: Duration = Duration::from_secs(100);

struct Token;

impl Wake for Token {
  fn wake(self: Arc<Self>) {}
}

/// A sleep that is in the timer wheel of `runtime`, with a waker that holds the token.
fn started(runtime: &Runtime, token: &Arc<Token>) -> Sleep {
  let mut sleep = sleep(LONG);
  let waker = Waker::from(token.clone());
  runtime.block_on(async {
    assert!(Pin::new(&mut sleep).poll(&mut Context::from_waker(&waker)).is_pending());
  });
  sleep
}

fn assert_only_owner(token: &Arc<Token>) {
  assert_eq!(Arc::strong_count(token), 1, "a waker is still held");
}

#[test]
fn a_sleep_outlives_its_runtime() {
  let token = Arc::new(Token);
  let runtime = Runtime::new().unwrap();
  let sleep = started(&runtime, &token);
  drop(runtime);
  drop(sleep);
  assert_only_owner(&token);
}

#[test]
fn a_sleep_is_dropped_on_another_thread() {
  let token = Arc::new(Token);
  let runtime = Runtime::new().unwrap();
  let sleep = started(&runtime, &token);
  std::thread::spawn(move || drop(sleep)).join().unwrap();
  runtime.block_on(async {});
  drop(runtime);
  assert_only_owner(&token);
}

#[test]
fn a_sleep_moves_to_another_runtime() {
  let token = Arc::new(Token);
  let first = Runtime::new().unwrap();
  let second = Runtime::new().unwrap();
  let mut sleep = started(&first, &token);
  second.block_on(async {
    Pin::new(&mut sleep).reset(Instant::now() + Duration::from_millis(2));
    (&mut sleep).await;
  });
  drop((first, second, sleep));
  assert_only_owner(&token);
}

#[test]
fn dropped_sleeps_free_their_wakers() {
  let token = Arc::new(Token);
  let runtime = Runtime::new().unwrap();
  let mut sleeps: Vec<Sleep> = (0..50).map(|_| started(&runtime, &token)).collect();
  while let Some(sleep) = sleeps.pop() {
    runtime.block_on(async { drop(sleep) });
  }
  // The last one leaves at the next park, so this sleep must not be over at its first poll.
  runtime.block_on(sleep(Duration::from_millis(if cfg!(miri) { 500 } else { 5 })));
  assert_only_owner(&token);
}

#[test]
fn a_sleep_keeps_no_waker_from_before() {
  let (polled, reset) = (Arc::new(Token), Arc::new(Token));
  let runtime = Runtime::new().unwrap();
  let mut sleeps = [started(&runtime, &polled), started(&runtime, &reset)];
  runtime.block_on(async {
    assert!(Pin::new(&mut sleeps[0]).poll(&mut Context::from_waker(Waker::noop())).is_pending());
    Pin::new(&mut sleeps[1]).reset(Instant::now() + LONG);
    sleep(Duration::from_millis(if cfg!(miri) { 500 } else { 5 })).await;
  });
  assert_only_owner(&polled);
  assert_only_owner(&reset);
}

#[test]
fn a_finished_sleep_can_be_used_again() {
  Runtime::new().unwrap().block_on(async {
    let mut sleep = sleep(Duration::from_millis(1));
    for _ in 0..5 {
      (&mut sleep).await;
      let deadline = Instant::now() + Duration::from_millis(3);
      Pin::new(&mut sleep).reset(deadline);
      (&mut sleep).await;
      assert!(Instant::now() >= deadline);
      Pin::new(&mut sleep).reset(Instant::now() + Duration::from_millis(1));
    }
  });
}

#[test]
fn sleeps_finish_in_time_among_dropped_ones() {
  Runtime::new().unwrap().block_on(async {
    let start = Instant::now();
    let mut kept: Vec<_> = (0..40u64).map(|i| (i, sleep(Duration::from_millis(1 + i * 7 % 40)))).collect();
    let mut dropped: Vec<_> = (0..40u64).map(|i| sleep(Duration::from_millis(1 + i * 3 % 40))).collect();
    poll_fn(|cx| {
      for sleep in &mut dropped {
        let _ = Pin::new(sleep).poll(cx);
      }
      dropped.pop();
      kept.retain_mut(|(i, sleep)| match Pin::new(sleep).poll(cx) {
        Poll::Pending => true,
        Poll::Ready(()) => {
          assert!(Instant::now() >= start + Duration::from_millis(1 + *i * 7 % 40));
          false
        }
      });
      if kept.is_empty() { Poll::Ready(()) } else { Poll::Pending }
    }).await;
    assert!(Instant::now() < start + Duration::from_millis(if cfg!(miri) { 20_000 } else { 1000 }));
  });
}

#[test]
#[cfg_attr(miri, ignore = "Miri has no UDP")]
fn a_socket_outlives_its_runtime_or_leaves_its_thread() {
  let runtime = Runtime::new().unwrap();
  let first = runtime.block_on(UdpSocket::bind("127.0.0.1:0")).unwrap();
  let second = runtime.block_on(UdpSocket::bind("127.0.0.1:0")).unwrap();
  std::thread::spawn(move || drop(first)).join().unwrap();
  runtime.block_on(sleep(Duration::from_millis(2)));
  drop(runtime);
  drop(second);
}

/// As the runtime's timer wheel is dropped, it drops the waker, and that a sleep of the same wheel.
#[test]
fn a_waker_in_a_dropped_runtime_may_own_a_sleep() {
  struct Owns(#[allow(dead_code)] Sleep);
  impl Wake for Owns {
    fn wake(self: Arc<Self>) {}
  }
  let token = Arc::new(Token);
  let runtime = Runtime::new().unwrap();
  let waker = Waker::from(Arc::new(Owns(started(&runtime, &token))));
  let mut outer = sleep(LONG);
  runtime.block_on(async {
    assert!(Pin::new(&mut outer).poll(&mut Context::from_waker(&waker)).is_pending());
  });
  drop(waker);
  drop(runtime);
  assert_only_owner(&token);
  drop(outer);
}

/// The last sleep that was dropped leaves the reactor just before the next `park`.
#[test]
fn a_waker_that_goes_before_a_park_may_own_a_sleep() {
  struct Owns { _sleep: Sleep, _token: Arc<Token> }
  impl Wake for Owns {
    fn wake(self: Arc<Self>) {}
  }
  let (inner, outer) = (Arc::new(Token), Arc::new(Token));
  let runtime = Runtime::new().unwrap();
  let owns = Arc::new(Owns { _sleep: started(&runtime, &inner), _token: outer.clone() });
  let mut sleep = sleep(LONG);
  let start = Instant::now();
  runtime.block_on(async {
    let waker = Waker::from(owns);
    assert!(Pin::new(&mut sleep).poll(&mut Context::from_waker(&waker)).is_pending());
    drop(waker);
    drop(sleep);
    while Arc::strong_count(&outer) > 1 && start.elapsed() < LONG / 10 { yield_now().await; }
  });
  assert_only_owner(&outer);
  assert_only_owner(&inner);
}
