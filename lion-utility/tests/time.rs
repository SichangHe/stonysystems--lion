//! Timers against the real clock.

use lion_executor::{spawn, Runtime};
use lion_utility::time::{
  interval, interval_at, sleep, sleep_until, timeout, timeout_at, Duration, Instant, MissedTickBehavior,
};
use std::future::{pending, Future};
use std::pin::Pin;
use std::task::{Context, Waker};

const MS: Duration = Duration::from_millis(1);

fn run(test: impl Future<Output = ()>) {
  Runtime::new().unwrap().block_on(test);
}

#[test]
fn a_sleep_never_ends_early() {
  run(async {
    for us in [1, 300, 999, 1000, 1001, 2500] {
      let duration = Duration::from_micros(us);
      for _ in 0..50 {
        let start = Instant::now();
        sleep(duration).await;
        assert!(start.elapsed() >= duration, "{duration:?} took {:?}", start.elapsed());
        let deadline = Instant::now() + duration;
        sleep_until(deadline).await;
        assert!(Instant::now() >= deadline);
      }
    }
  });
}

#[test]
fn a_sleep_beyond_the_clock_does_not_end() {
  run(async {
    let forever = spawn(sleep(Duration::MAX));
    assert!(timeout(10 * MS, forever).await.is_err());
    assert!(timeout(Duration::MAX, sleep(MS)).await.is_ok());
    assert!(timeout_at(Instant::now() + 10 * MS, pending::<()>()).await.is_err());
    let mut once = interval(Duration::MAX);
    once.tick().await;
    assert!(timeout(10 * MS, once.tick()).await.is_err());
  });
}

/// It may move to another task while it waits.
#[test]
fn a_sleep_wakes_who_polled_it_last() {
  run(async {
    let mut timer = sleep(if cfg!(miri) { 1000 } else { 200 } * MS);
    assert!(Pin::new(&mut timer).poll(&mut Context::from_waker(Waker::noop())).is_pending());
    timeout(Duration::from_secs(5), spawn(timer)).await.expect("nothing woke it").unwrap();
  });
}

#[test]
fn zero_does_not_sleep() {
  run(async { assert!(Pin::new(&mut sleep(Duration::ZERO)).poll(&mut Context::from_waker(Waker::noop())).is_ready()) });
}

#[test]
fn what_is_ready_is_not_too_late() {
  run(async { assert_eq!(timeout(Duration::ZERO, async { 1 }).await, Ok(1)) });
}

#[test]
fn a_reset_moves_the_deadline() {
  run(async {
    let mut timer = std::pin::pin!(sleep(Duration::from_secs(100)));
    assert!(timeout(5 * MS, timer.as_mut()).await.is_err());
    // Long enough for the check that comes next.
    let deadline = Instant::now() + if cfg!(miri) { 1000 } else { 5 } * MS;
    timer.as_mut().reset(deadline);
    assert!(!timer.is_elapsed() && timer.deadline() == deadline);
    timer.as_mut().await;
    assert!(timer.is_elapsed());
  });
}

#[test]
fn an_interval_ticks_at_once_and_then_once_per_period() {
  run(async {
    let period = Duration::from_micros(2500);
    let start = Instant::now();
    let mut ticks = interval(period);
    let first = ticks.tick().await;
    assert!(first >= start && first <= Instant::now());
    for n in 1..5 {
      assert_eq!(ticks.tick().await, first + n * period);
      assert!(Instant::now() >= first + n * period);
    }
  });
}

/// Three ticks, of which the second comes 25 periods late, and the due time of the next one.
async fn after_a_late_tick(behavior: MissedTickBehavior) -> (Instant, Instant, Instant) {
  let period = 10 * MS;
  let start = Instant::now();
  let mut ticks = interval_at(start, period);
  ticks.set_missed_tick_behavior(behavior);
  ticks.tick().await;
  std::thread::sleep(255 * MS);
  ticks.tick().await;
  let late = Instant::now();
  (start, late, ticks.tick().await)
}

#[test]
fn missed_ticks_follow_the_behavior() {
  run(async {
    let period = 10 * MS;
    let (start, _, next) = after_a_late_tick(MissedTickBehavior::Burst).await;
    assert_eq!(next, start + 2 * period);
    let (start, late, next) = after_a_late_tick(MissedTickBehavior::Delay).await;
    assert!(next > start + 265 * MS && next <= late + period);
    let (start, late, next) = after_a_late_tick(MissedTickBehavior::Skip).await;
    assert!(next <= late + period);
    assert_eq!((next - start).as_nanos() % period.as_nanos(), 0);
  });
}

#[test]
fn an_interval_can_be_reset() {
  run(async {
    let mut ticks = interval(Duration::from_secs(100));
    ticks.tick().await;
    assert!(timeout(5 * MS, ticks.tick()).await.is_err());
    ticks.reset_after(5 * MS);
    ticks.tick().await;
    ticks.reset_immediately();
    ticks.tick().await;
    assert_eq!(ticks.period(), Duration::from_secs(100));
    let mut ticks = interval(MS);
    ticks.tick().await;
    ticks.tick().await;
    let start = Instant::now();
    ticks.reset_at(start);
    assert_eq!((ticks.tick().await, ticks.tick().await), (start, start + MS));
  });
}

#[test]
#[should_panic(expected = "must be non-zero")]
fn an_interval_needs_a_period() {
  interval(Duration::ZERO);
}
