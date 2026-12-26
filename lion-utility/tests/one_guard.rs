//! A lock that waited gives one guard, also if it is polled again.

use lion_utility::sync::{Mutex, Semaphore};
use std::future::Future;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::pin::pin;
use std::sync::Arc;
use std::task::{Context, Poll, Waker};

/// `waiting` waits until `holder` is dropped. Then its first poll is ready, and another one panics.
fn ready_only_once<F: Future>(waiting: F, holder: impl Sized) -> F::Output {
  let mut waiting = pin!(waiting);
  let mut poll = || waiting.as_mut().poll(&mut Context::from_waker(Waker::noop()));
  assert!(poll().is_pending());
  drop(holder);
  let Poll::Ready(first) = poll() else { panic!("it is free") };
  assert!(catch_unwind(AssertUnwindSafe(poll)).is_err(), "ready twice");
  first
}

#[test]
fn a_lock_gives_one_guard() {
  let mutex = Mutex::new(0);
  let guard = ready_only_once(mutex.lock(), mutex.try_lock().unwrap());
  assert!(mutex.try_lock().is_err());
  drop(guard);
  let _one = mutex.try_lock().unwrap();
  assert!(mutex.try_lock().is_err());
}

#[test]
fn an_owned_lock_gives_one_guard() {
  let mutex = Arc::new(Mutex::new(0));
  let guard = ready_only_once(mutex.clone().lock_owned(), mutex.try_lock().unwrap());
  assert!(mutex.try_lock().is_err());
  drop(guard);
  let _one = mutex.try_lock().unwrap();
  assert!(mutex.try_lock().is_err());
}

#[test]
fn an_acquire_gives_one_permit() {
  let semaphore = Semaphore::new(1);
  let holder = semaphore.try_acquire().unwrap_or_else(|_| panic!("it is free"));
  drop(ready_only_once(semaphore.acquire(), holder));
  assert_eq!(semaphore.available_permits(), 1);
}
