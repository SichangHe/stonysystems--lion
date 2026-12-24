//! A wheel does not use the memory of timers of other wheels, also in safe code that Verus has not checked. Under
//! Miri, a data race here is an error.

use lion_timer_wheel::TimerWheel;
use vstd::prelude::Ghost;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::sync::Arc;
use std::task::Waker;

#[test]
fn a_wheel_does_not_touch_a_timer_of_another_one() {
  let mut own = TimerWheel::new().unwrap();
  let timer = own.new_timer();
  let foreign = timer.clone();
  let other = std::thread::spawn(move || {
    let mut wheel = TimerWheel::new().unwrap();
    for _ in 0..10 {
      assert!(!wheel.owns(&foreign) && !wheel.contains(&foreign) && wheel.get(&foreign).is_none());
      assert!(wheel.remove(&foreign, Ghost::assume_new()).is_none());
    }
    let renew = || wheel.renew(&foreign, Ghost::assume_new(), Ghost::assume_new(), Waker::noop().clone());
    assert!(catch_unwind(AssertUnwindSafe(renew)).is_err());
    wheel.insert(foreign.clone(), Ghost::assume_new(), 100, Waker::noop().clone());
    assert!(!wheel.contains(&foreign));
  });
  for deadline in 100..110 {
    own.insert(timer.clone(), Ghost::assume_new(), deadline, Waker::noop().clone());
    assert!(own.contains(&timer));
    assert!(own.remove(&timer, Ghost::assume_new()).is_some());
  }
  other.join().unwrap();
}
