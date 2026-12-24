//! `Notify` and the channels on it. Two threads tell each other of changes, each only after it heard of the last one: if one
//! wake is lost, both wait forever.

use lion_executor::Runtime;
use lion_utility::sync::{broadcast, watch, Notify};
use std::future::Future;
use std::pin::pin;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::sync::{mpsc, Arc};
use std::task::{Context, RawWaker, RawWakerVTable, Waker};
use std::thread;
use std::time::Duration;

const N_ROUNDS: usize = if cfg!(miri) { 20 } else { 100_000 };

/// Runs both sides, each in a runtime of its own.
fn both<A: Future<Output = ()>, B: Future<Output = ()>>(
  a: impl FnOnce() -> A + Send + 'static, b: impl FnOnce() -> B + Send + 'static,
) {
  let (ended, end) = mpsc::channel();
  let ended2 = ended.clone();
  thread::spawn(move || {
    Runtime::new().unwrap().block_on(a());
    ended.send(()).unwrap();
  });
  thread::spawn(move || {
    Runtime::new().unwrap().block_on(b());
    ended2.send(()).unwrap();
  });
  for _ in 0..2 {
    end.recv_timeout(Duration::from_secs(60)).expect("a wake was lost");
  }
}

#[test]
fn watch_loses_no_wake() {
  let ((ping, mut pinged), (pong, mut ponged)) = (watch::channel(0), watch::channel(0));
  both(move || async move {
    for i in 1..=N_ROUNDS {
      ping.send(i).unwrap();
      ponged.changed().await.unwrap();
      assert_eq!(*ponged.borrow(), i);
    }
  }, move || async move {
    for i in 1..=N_ROUNDS {
      pinged.changed().await.unwrap();
      assert_eq!(*pinged.borrow(), i);
      pong.send(i).unwrap();
    }
  });
}

#[test]
fn broadcast_loses_no_wake() {
  let ((ping, mut pinged), (pong, mut ponged)) = (broadcast::channel(1), broadcast::channel(1));
  both(move || async move {
    for i in 1..=N_ROUNDS {
      ping.send(i).unwrap();
      assert_eq!(ponged.recv().await.unwrap(), i);
    }
  }, move || async move {
    for i in 1..=N_ROUNDS {
      assert_eq!(pinged.recv().await.unwrap(), i);
      pong.send(i).unwrap();
    }
  });
}

/// A `Notified` that was made before the change hears of it, however late it is polled.
#[test]
fn notified_sees_a_change_after_it_was_made() {
  let x = Arc::new((AtomicUsize::new(0), Notify::new(), AtomicUsize::new(0), Notify::new()));
  let y = x.clone();
  async fn wait(n: &AtomicUsize, notify: &Notify, i: usize) {
    loop {
      let notified = notify.notified();
      // Only the `Notify` orders the threads.
      if n.load(Relaxed) == i {
        return;
      }
      notified.await;
    }
  }
  both(move || async move {
    for i in 1..=N_ROUNDS {
      x.0.store(i, Relaxed);
      x.1.notify_waiters();
      wait(&x.2, &x.3, i).await;
    }
  }, move || async move {
    for i in 1..=N_ROUNDS {
      wait(&y.0, &y.1, i).await;
      y.2.store(i, Relaxed);
      y.3.notify_waiters();
    }
  });
}

#[test]
fn notify_waiters_reaches_only_earlier_ones() {
  let notify = Notify::new();
  let cx = &mut Context::from_waker(Waker::noop());
  let (before, waiting) = (notify.notified(), notify.notified());
  let (mut before, mut waiting) = (pin!(before), pin!(waiting));
  assert!(waiting.as_mut().poll(cx).is_pending());
  notify.notify_waiters();
  let mut after = pin!(notify.notified());
  assert!(before.as_mut().poll(cx).is_ready() && waiting.as_mut().poll(cx).is_ready());
  assert!(after.as_mut().poll(cx).is_pending());
}

/// Without receivers, `send` does not wait for the value's lock, which the `Ref` holds.
#[test]
fn a_watch_without_receivers_refuses_during_a_borrow() {
  let (ended, end) = mpsc::channel();
  thread::spawn(move || {
    let sender = watch::Sender::new(1);
    let value = sender.borrow();
    ended.send(sender.send(*value + 1).unwrap_err().0).unwrap();
  });
  assert_eq!(end.recv_timeout(Duration::from_secs(10)).expect("deadlock"), 2);
}

/// Where the permit is there already, no code of the user's waker runs.
#[test]
fn a_permit_needs_no_waker() {
  const TABLE: RawWakerVTable = RawWakerVTable::new(|_| panic!("cloned"), |_| (), |_| (), |_| ());
  let waker = unsafe { Waker::new(std::ptr::null(), &TABLE) };
  let notify = Notify::new();
  notify.notify_one();
  assert!(pin!(notify.notified()).poll(&mut Context::from_waker(&waker)).is_ready());
}
