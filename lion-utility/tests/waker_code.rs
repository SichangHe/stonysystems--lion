//! A waker's `clone`, `drop` and `wake` are the user's code, and may use what it waits for.
//! So none may run under a lock.

use lion_utility::sync::{mpsc, oneshot, Mutex, Notify, Semaphore};
use std::future::Future;
use std::pin::{pin, Pin};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;
use std::task::{Context, Poll, RawWaker, RawWakerVTable, Wake, Waker};
use std::time::Duration;

type Code = Arc<dyn Fn() + Send + Sync>;

static TABLE: RawWakerVTable = RawWakerVTable::new(
  |p| {
    // SAFETY: `p` is from `waker` or a clone, and so counts as one reference, which stays.
    let code = unsafe { &*p.cast::<Code>() };
    code();
    RawWaker::new(Box::into_raw(Box::new(code.clone())).cast(), &TABLE)
  },
  |p| run_and_drop(p),
  // SAFETY: as in `clone`.
  |p| unsafe { (*p.cast::<Code>())() },
  |p| run_and_drop(p),
);

fn run_and_drop(p: *const ()) {
  // SAFETY: from `Box::into_raw`, and the last use of this waker.
  let code = unsafe { Box::from_raw(p.cast_mut().cast::<Code>()) };
  code();
}

/// Runs `code` when it is cloned, dropped or woken.
fn waker(code: impl Fn() + Send + Sync + 'static) -> Waker {
  let code: Code = Arc::new(code);
  // SAFETY: `TABLE` keeps the contract, as `Code` may go to other threads.
  unsafe { Waker::from_raw(RawWaker::new(Box::into_raw(Box::new(code)).cast(), &TABLE)) }
}

fn poll<F: Future>(future: Pin<&mut F>, waker: &Waker) -> Poll<F::Output> {
  future.poll(&mut Context::from_waker(waker))
}

/// Fails if `f` hangs. Its thread stays then.
fn ends(f: impl FnOnce() + Send + 'static) {
  let (tx, rx) = std::sync::mpsc::channel();
  std::thread::spawn(move || {
    f();
    tx.send(()).unwrap();
  });
  rx.recv_timeout(Duration::from_secs(20)).expect("hangs or panicked");
}

/// Parks, replaces the waker twice, and either is served or leaves.
fn park_and_replace<F: Future>(mut future: Pin<&mut F>, code: impl Fn() + Clone + Send + Sync + 'static) {
  for _ in 0..3 {
    assert!(poll(future.as_mut(), &waker(code.clone())).is_pending());
  }
}

#[test]
fn semaphore() {
  ends(|| {
    let semaphore = Arc::new(Semaphore::new(1));
    let code = { let s = semaphore.clone(); move || drop(s.available_permits()) };
    let permit = semaphore.try_acquire().unwrap();
    let mut served = Box::pin(semaphore.acquire());
    let mut left = Box::pin(semaphore.acquire());
    park_and_replace(served.as_mut(), code.clone());
    park_and_replace(left.as_mut(), code.clone());
    drop(left);
    drop(permit);
    assert!(poll(served.as_mut(), &waker(code.clone())).is_ready());
    drop(served);
    let _all = semaphore.try_acquire().unwrap();
    let mut sent_away = pin!(semaphore.acquire());
    park_and_replace(sent_away.as_mut(), code.clone());
    semaphore.close();
    assert!(matches!(poll(sent_away.as_mut(), &waker(code)), Poll::Ready(Err(_))));
  });
}

/// The last reference to a waker may own a permit.
#[test]
fn semaphore_permit_in_a_waker() {
  ends(|| {
    for replace in [true, false] {
      let semaphore = Arc::new(Semaphore::new(1));
      let permit = semaphore.clone().try_acquire_owned().unwrap();
      let owner = waker(move || drop(permit.num_permits()));
      let mut acquire = Box::pin(semaphore.acquire());
      assert!(poll(acquire.as_mut(), &owner).is_pending());
      drop(owner);
      if replace {
        assert!(poll(acquire.as_mut(), Waker::noop()).is_pending());
        assert!(poll(acquire.as_mut(), Waker::noop()).is_ready());
      }
      drop(acquire);
      assert_eq!(semaphore.available_permits(), 1);
    }
  });
}

/// A clone may free what is waited for. Then nobody would wake the one that clones.
#[test]
fn clone_frees_the_permit() {
  ends(|| {
    let semaphore = Arc::new(Semaphore::new(1));
    let permit = std::sync::Mutex::new(Some(semaphore.clone().try_acquire_owned().unwrap()));
    let waker = waker(move || {
      let permit = permit.lock().unwrap().take();
      drop(permit);
    });
    assert!(poll(pin!(semaphore.acquire()), &waker).is_ready());
  });
}

#[test]
fn mutex() {
  ends(|| {
    let mutex = Arc::new(Mutex::new(0));
    let code = { let m = mutex.clone(); move || drop(m.try_lock().is_ok()) };
    let guard = mutex.try_lock().unwrap();
    let mut lock = Box::pin(mutex.lock());
    park_and_replace(lock.as_mut(), code.clone());
    drop(guard);
    assert!(poll(lock.as_mut(), &waker(code)).is_ready());
  });
}

#[test]
fn notify() {
  ends(|| {
    let notify = Arc::new(Notify::new());
    // Takes the lock and changes nothing.
    let code = { let n = notify.clone(); move || drop(n.notified()) };
    let mut served = Box::pin(notify.notified());
    let mut left = Box::pin(notify.notified());
    park_and_replace(served.as_mut(), code.clone());
    park_and_replace(left.as_mut(), code.clone());
    drop(left);
    notify.notify_one();
    assert!(poll(served.as_mut(), &waker(code)).is_ready());
  });
}

#[test]
fn channel() {
  ends(|| {
    let (tx, mut rx) = mpsc::channel(1);
    let code = { let tx = tx.downgrade(); move || drop(tx.strong_count()) };
    {
      let mut recv = pin!(rx.recv());
      park_and_replace(recv.as_mut(), code.clone());
      tx.try_send(1).unwrap();
      assert_eq!(poll(recv.as_mut(), &waker(code.clone())), Poll::Ready(Some(1)));
    }
    tx.try_send(2).unwrap();
    let mut served = Box::pin(tx.send(3));
    let mut left = Box::pin(tx.send(4));
    park_and_replace(served.as_mut(), code.clone());
    park_and_replace(left.as_mut(), code.clone());
    drop(left);
    assert_eq!(rx.try_recv().unwrap(), 2);
    assert!(poll(served.as_mut(), &waker(code.clone())).is_ready());
    let mut sent_away = pin!(tx.send(5));
    park_and_replace(sent_away.as_mut(), code.clone());
    rx.close();
    assert!(matches!(poll(sent_away.as_mut(), &waker(code)), Poll::Ready(Err(_))));
  });
}

#[test]
fn single_use_channel() {
  ends(|| {
    let (mut tx, rx) = oneshot::channel::<u8>();
    let rx = Arc::new(std::sync::Mutex::new(rx));
    let (other, mut other_rx) = oneshot::channel::<u8>();
    let other = Arc::new(other);
    let is_closed = { let other = other.clone(); move || drop(other.is_closed()) };
    park_and_replace(Pin::new(&mut other_rx), is_closed);
    let is_empty = { let rx = rx.clone(); move || drop(rx.lock().unwrap().is_empty()) };
    {
      let mut closed = pin!(tx.closed());
      park_and_replace(closed.as_mut(), is_empty.clone());
      rx.lock().unwrap().is_empty();
    }
    tx.send(1).unwrap();
    assert_eq!(rx.lock().unwrap().try_recv().unwrap(), 1);
  });
}

/// Counts how often it was woken.
struct Count(AtomicUsize);

impl Wake for Count {
  fn wake(self: Arc<Self>) {
    self.0.fetch_add(1, Ordering::Relaxed);
  }
}

/// Polls with an old waker, then with a new one, then has `serve` wake it.
fn wakes_only_the_newest<F: Future>(future: F, serve: impl FnOnce()) {
  let [old, new] = [0; 2].map(|_| Arc::new(Count(AtomicUsize::new(0))));
  let mut future = pin!(future);
  for count in [&old, &new] {
    assert!(poll(future.as_mut(), &count.clone().into()).is_pending());
  }
  serve();
  assert_eq!([old, new].map(|count| count.0.load(Ordering::Relaxed)), [0, 1]);
  assert!(poll(future, Waker::noop()).is_ready());
}

/// That `Queue::poll` replaces a waker is not proven.
#[test]
fn newest_waker() {
  let semaphore = Semaphore::new(0);
  wakes_only_the_newest(semaphore.acquire(), || semaphore.add_permits(1));
  let mutex = Mutex::new(0);
  let guard = mutex.try_lock().unwrap();
  wakes_only_the_newest(mutex.lock(), || drop(guard));
  let notify = Notify::new();
  wakes_only_the_newest(notify.notified(), || notify.notify_one());
  let (tx, mut rx) = mpsc::channel(1);
  tx.try_send(1).unwrap();
  wakes_only_the_newest(tx.send(2), || assert_eq!(rx.try_recv().unwrap(), 1));
}
