//! The wheel against a plain map, under random use.

use lion_timer_wheel::{Timer, TimerWheel};
use std::collections::BTreeMap;
use std::sync::Arc;
use std::task::{Wake, Waker};
use vstd::prelude::Ghost;

struct Token;

impl Wake for Token {
  fn wake(self: Arc<Self>) {}
}

fn random(state: &mut u64) -> u64 {
  *state ^= *state << 13;
  *state ^= *state >> 7;
  *state ^= *state << 17;
  *state
}

fn check(wheel: &TimerWheel, timer: &Arc<Timer>, deadline: u64, token: &Arc<Token>) {
  let entry = wheel.get(timer).unwrap();
  assert!(Arc::ptr_eq(&entry.timer, timer));
  assert_eq!(entry.deadline, deadline);
  assert!(entry.waker.will_wake(&Waker::from(token.clone())));
}

fn run(seed: u64, steps: usize) {
  let mut state = seed;
  let mut wheel = TimerWheel::new().unwrap();
  let mut now = 0;
  let mut live: BTreeMap<usize, (u64, Arc<Timer>, Arc<Token>)> = BTreeMap::new();
  for step in 0..steps {
    match random(&mut state) % 8 {
      0..=4 => {
        // Near deadlines are likely, but every level gets some.
        let bits = 1 + random(&mut state) % 34;
        let deadline = now + 1 + random(&mut state) % (1 << bits);
        let timer = wheel.new_timer();
        let token = Arc::new(Token);
        let waker = Waker::from(token.clone());
        assert!(wheel.insert(timer.clone(), Ghost::assume_new(), deadline, waker).is_none());
        check(&wheel, &timer, deadline, &token);
        live.insert(step, (deadline, timer, token));
      }
      5..=6 => {
        let from = random(&mut state) as usize % (step + 1);
        let Some(key) = live.range(from..).next().map(|(k, _)| *k) else { continue };
        let (deadline, timer, token) = live.remove(&key).unwrap();
        check(&wheel, &timer, deadline, &token);
        assert_eq!(wheel.remove(&timer, Ghost::assume_new()).unwrap().deadline, deadline);
        assert!(!wheel.contains(&timer));
        assert!(wheel.remove(&timer, Ghost::assume_new()).is_none());
        assert_eq!(Arc::strong_count(&timer), 1);
        drop(timer);
        assert_eq!(Arc::strong_count(&token), 1);
      }
      _ => {
        let bits = 1 + random(&mut state) % 30;
        now += random(&mut state) % (1 << bits);
        while let Some(entry) = wheel.try_pop_expired(now) {
          assert!(entry.deadline <= now);
          assert!(!wheel.contains(&entry.timer));
          let key = live.iter().find(|(_, t)| Arc::ptr_eq(&t.1, &entry.timer)).map(|(k, _)| *k);
          let (deadline, _, token) = live.remove(&key.unwrap()).unwrap();
          assert_eq!(entry.deadline, deadline);
          assert!(entry.waker.will_wake(&Waker::from(token)));
        }
      }
    }
    let first = live.values().map(|t| t.0).min();
    assert!(first.is_none_or(|d| d > now));
    assert_eq!(wheel.next_deadline(), first);
    assert_eq!(wheel.is_empty(), live.is_empty());
  }
  drop(wheel);
  assert!(live.values().all(|t| Arc::strong_count(&t.1) == 1));
}

#[test]
fn agrees_with_a_map() {
  let (seeds, steps) = if cfg!(miri) { (4, 40) } else { (200, 3000) };
  for seed in 1..=seeds {
    run(0x9E37_79B9_7F4A_7C15u64.wrapping_mul(seed), steps);
  }
}

#[test]
fn many_timers_in_one_slot() {
  let mut wheel = TimerWheel::new().unwrap();
  let mut timers: Vec<_> = (0..if cfg!(miri) { 200 } else { 5000 }).map(|_| wheel.new_timer()).collect();
  for timer in &timers {
    wheel.insert(timer.clone(), Ghost::assume_new(), 100, Waker::noop().clone());
  }
  let mut state = 7;
  while timers.len() > 10 {
    let timer = timers.swap_remove(random(&mut state) as usize % timers.len());
    assert!(wheel.remove(&timer, Ghost::assume_new()).is_some());
  }
  let mut fired = 0;
  while let Some(entry) = wheel.try_pop_expired(100) {
    assert!(timers.iter().any(|t| Arc::ptr_eq(t, &entry.timer)));
    fired += 1;
  }
  assert_eq!(fired, 10);
}

#[test]
fn a_wheel_knows_its_timers() {
  let mut wheels: Vec<_> = (0..5).map(|_| TimerWheel::new().unwrap()).collect();
  let timers: Vec<_> = wheels.iter_mut().map(|w| w.new_timer()).collect();
  for (i, wheel) in wheels.iter().enumerate() {
    for (j, timer) in timers.iter().enumerate() {
      assert_eq!(wheel.owns(timer), i == j);
    }
  }
}
