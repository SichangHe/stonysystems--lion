//! The less common methods of `sync`.

use lion_executor::{spawn, spawn_blocking, Runtime};
use lion_utility::sync::{broadcast, mpsc, oneshot, watch, Mutex, MutexGuard, Notify, OwnedMutexGuard, OwnedRwLockReadGuard, OwnedRwLockWriteGuard, RwLock, Semaphore, TryAcquireError};
use lion_utility::time::{sleep, timeout, Duration};
use mpsc::error::{SendTimeoutError, TryRecvError, TrySendError};
use std::future::Future;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::pin::pin;
use std::sync::Arc;

const SHORT: Duration = Duration::from_millis(20);

fn run(test: impl Future<Output = ()>) {
  let bound = Duration::from_secs(if cfg!(miri) { 300 } else { 20 });
  Runtime::new().unwrap().block_on(timeout(bound, test)).expect("the test hangs");
}

async fn is_pending(future: impl Future) -> bool {
  timeout(SHORT, future).await.is_err()
}

#[test]
fn a_semaphore_serves_large_requests_in_turn() {
  run(async {
    let semaphore = Arc::new(Semaphore::new(3));
    let one = semaphore.acquire().await.unwrap();
    let mut large = pin!(semaphore.acquire_many(3));
    assert!(is_pending(&mut large).await);
    // Two are free, but `large` came first.
    assert_eq!(semaphore.try_acquire().unwrap_err(), TryAcquireError::NoPermits);
    let mut small = pin!(semaphore.clone().acquire_owned());
    assert!(is_pending(&mut small).await);
    drop(one);
    let mut large = large.await.unwrap();
    assert!(is_pending(&mut small).await);
    assert!(large.split(4).is_none());
    let part = large.split(1).unwrap();
    assert_eq!((large.num_permits(), part.num_permits()), (2, 1));
    drop(part);
    small.await.unwrap().forget();
    large.merge(semaphore.try_acquire_many(0).unwrap());
    drop(large);
    assert_eq!(semaphore.available_permits(), 2);
    assert_eq!(semaphore.forget_permits(5), 2);
    assert_eq!(semaphore.available_permits(), 0);
    semaphore.add_permits(1);
    assert_eq!(semaphore.available_permits(), 1);
  });
}

/// Between the semaphore and its user no permit gets lost, whatever the way.
#[test]
fn all_permits_come_back() {
  run(async {
    let semaphore = Semaphore::new(3);
    let mut all = semaphore.try_acquire_many(3).unwrap();
    let two = all.split(2).unwrap();
    assert_eq!((all.num_permits(), two.num_permits()), (1, 2));
    all.merge(two);
    assert_eq!(semaphore.available_permits(), 0);

    // Who was served takes what it was given, also if others are free by now.
    let mut waiter = pin!(semaphore.acquire_many(2));
    assert!(is_pending(&mut waiter).await);
    drop(all);
    semaphore.add_permits(2);
    assert_eq!(semaphore.available_permits(), 3);
    let served = waiter.await.unwrap();
    assert_eq!((served.num_permits(), semaphore.available_permits()), (2, 3));
    drop(served);
    assert_eq!(semaphore.available_permits(), 5);
  });
}

/// Whether or not one permit may count more than `u32::MAX`.
#[test]
#[cfg(target_pointer_width = "64")]
fn a_merge_that_fails_loses_nothing() {
  let semaphore = Semaphore::new(u32::MAX as usize + 2);
  let mut most = semaphore.try_acquire_many(u32::MAX).unwrap();
  let one = semaphore.try_acquire().unwrap();
  assert_eq!(semaphore.available_permits(), 1);
  let _ = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| most.merge(one)));
  drop(most);
  assert_eq!(semaphore.available_permits(), u32::MAX as usize + 2);
}

/// A large request that is given up must not keep holding up the ones behind it.
#[test]
fn a_cancelled_large_request_lets_the_next_ones_go() {
  run(async {
    let semaphore = Arc::new(Semaphore::new(1));
    let large = spawn({
      let semaphore = semaphore.clone();
      async move { timeout(3 * SHORT, semaphore.acquire_many(5)).await.is_err() }
    });
    sleep(SHORT).await;
    let small = spawn({
      let semaphore = semaphore.clone();
      async move { semaphore.acquire().await.map(|_| ()) }
    });
    sleep(SHORT).await;
    assert!(large.await.unwrap());
    small.await.unwrap().unwrap();
    let (tx, mut rx) = mpsc::channel(2);
    tx.send(1).await.unwrap();
    let large = spawn({
      let tx = tx.clone();
      async move { timeout(3 * SHORT, tx.reserve_many(2)).await.is_err() }
    });
    sleep(SHORT).await;
    let small = spawn(async move { tx.send(2).await });
    sleep(SHORT).await;
    assert!(large.await.unwrap());
    small.await.unwrap().unwrap();
    assert_eq!((rx.recv().await, rx.recv().await), (Some(1), Some(2)));
  });
}

#[test]
fn a_closed_semaphore_sends_all_away() {
  run(async {
    let semaphore = Arc::new(Semaphore::new(0));
    let waits = spawn(semaphore.clone().acquire_owned());
    sleep(SHORT).await;
    semaphore.close();
    assert!(waits.await.unwrap().is_err());
    assert!(semaphore.acquire().await.is_err());
    assert_eq!(semaphore.try_acquire().unwrap_err(), TryAcquireError::Closed);
  });
}

/// Miri is slow.
const N: u32 = if cfg!(miri) { 10 } else { 100 };

static COUNT: Mutex<u32> = Mutex::const_new(0);
static LIMIT: Semaphore = Semaphore::const_new(2);
static BELL: Notify = Notify::const_new();

#[test]
fn statics_and_blocking_calls_work_across_threads() {
  let threads: Vec<_> = (0..4)
    .map(|_| {
      std::thread::spawn(|| {
        for _ in 0..N {
          let _permit = LIMIT.blocking_acquire().unwrap();
          *COUNT.blocking_lock() += 1;
        }
      })
    })
    .collect();
  run(async {
    for _ in 0..N {
      *COUNT.lock().await += 1;
    }
    BELL.notify_one();
    BELL.notified().await;
  });
  threads.into_iter().for_each(|thread| thread.join().unwrap());
  assert_eq!(*COUNT.blocking_lock(), 5 * N);
}

#[test]
fn blocking_calls_meet_async_ones() {
  run(async {
    let (tx, mut rx) = mpsc::channel(1);
    let sender = spawn_blocking(move || (0..N).for_each(|i| tx.blocking_send(i).unwrap()));
    for i in 0..N {
      assert_eq!(rx.recv().await, Some(i));
    }
    sender.await.unwrap();
    let (tx, mut rx) = mpsc::unbounded_channel();
    let (answer_tx, answer) = oneshot::channel();
    let receiver = spawn_blocking(move || {
      let first = rx.blocking_recv();
      answer_tx.send(first).unwrap();
      let mut rest = Vec::new();
      while rx.blocking_recv_many(&mut rest, 10) > 0 {}
      rest
    });
    sleep(SHORT).await;
    (0..5).for_each(|i| tx.send(i).unwrap());
    assert_eq!(answer.await.unwrap(), Some(0));
    drop(tx);
    assert_eq!(receiver.await.unwrap(), [1, 2, 3, 4]);
  });
}

/// It would stop the tasks that it waits for.
#[test]
#[should_panic(expected = "Cannot block the current thread")]
fn blocking_calls_in_a_task_panic() {
  run(async {
    let (_tx, mut rx) = mpsc::channel::<()>(1);
    rx.blocking_recv();
  });
}

/// Even if they need not wait, as here.
#[test]
fn each_blocking_call_in_a_task_panics() {
  run(async {
    let (tx, mut rx) = mpsc::channel(2);
    let (unbounded_tx, mut unbounded) = mpsc::unbounded_channel();
    let (oneshot_tx, oneshot) = oneshot::channel();
    let (broadcast_tx, mut broadcast) = broadcast::channel(1);
    let (mutex, semaphore, lock) = (Arc::new(Mutex::new(())), Arc::new(Semaphore::new(9)), Arc::new(RwLock::new(())));
    tx.try_send(()).unwrap();
    unbounded_tx.send(()).unwrap();
    oneshot_tx.send(()).unwrap();
    broadcast_tx.send(()).unwrap();
    macro_rules! panics {
      ($($call:expr;)*) => {$(
        assert!(catch_unwind(AssertUnwindSafe(|| drop($call))).is_err(), stringify!($call));
      )*};
    }
    panics! {
      tx.blocking_send(());
      rx.blocking_recv();
      rx.blocking_recv_many(&mut Vec::new(), 1);
      unbounded.blocking_recv();
      unbounded.blocking_recv_many(&mut Vec::new(), 1);
      oneshot.blocking_recv();
      broadcast.blocking_recv();
      mutex.blocking_lock();
      mutex.clone().blocking_lock_owned();
      semaphore.blocking_acquire();
      semaphore.blocking_acquire_many(1);
      semaphore.clone().blocking_acquire_owned();
      semaphore.clone().blocking_acquire_many_owned(1);
      lock.blocking_read();
      lock.blocking_write();
      lock.clone().blocking_read_owned();
      lock.clone().blocking_write_owned();
      OwnedRwLockReadGuard::rwlock(&lock.clone().try_read_owned().unwrap()).blocking_read();
    }
  });
}

/// The guard or permit is the last that holds the lock. Under Miri this also checks the `unsafe` of `arc_of_tokios`.
#[test]
fn owned_guards_and_permits_keep_what_they_hold() {
  let slice: Arc<Mutex<[u8]>> = Arc::new(Mutex::new([1, 2]));
  let object: Arc<Mutex<dyn ToString + Send>> = Arc::new(Mutex::new(3));
  assert_eq!(slice.clone().try_lock_owned().unwrap()[1], 2);
  assert_eq!(object.blocking_lock_owned().to_string(), "3");
  let permits = Arc::new(Semaphore::new(4));
  drop((permits.clone().try_acquire_owned().unwrap(), permits.clone().try_acquire_many_owned(2).unwrap()));
  drop((permits.clone().blocking_acquire_owned().unwrap(), permits.clone().blocking_acquire_many_owned(2).unwrap()));
  let shared: Arc<RwLock<[u8]>> = Arc::new(RwLock::new([4, 5]));
  shared.clone().try_write_owned().unwrap()[0] = 6;
  shared.clone().blocking_write_owned()[1] = 7;
  assert_eq!((shared.clone().try_read_owned().unwrap()[0], shared.clone().blocking_read_owned()[1]), (6, 7));
  let bell = Arc::new(Notify::new());
  run(async {
    assert_eq!(slice.lock_owned().await[0], 1);
    let mut last = OwnedRwLockWriteGuard::map(shared.clone().write_owned().await, |data| &mut data[1]);
    *last = 8;
    drop(last);
    let guard = OwnedRwLockWriteGuard::downgrade(shared.write_owned().await);
    assert!(OwnedRwLockReadGuard::rwlock(&guard).try_write().is_err());
    assert_eq!(OwnedRwLockReadGuard::map(guard, |data| &data[1..])[..], [8]);
    assert_eq!(permits.clone().acquire_owned().await.unwrap().semaphore().available_permits(), 3);
    assert_eq!(permits.acquire_many_owned(4).await.unwrap().semaphore().available_permits(), 0);
    bell.notify_one();
    bell.notified_owned().await;
  });
}

#[test]
fn a_send_may_wait_for_a_bounded_time() {
  run(async {
    let (tx, mut rx) = mpsc::channel(1);
    tx.try_send(1).unwrap();
    let waits = spawn({ let tx = tx.clone(); async move { tx.send_timeout(2, Duration::from_secs(10)).await } });
    sleep(SHORT).await;
    assert_eq!(rx.recv().await, Some(1));
    waits.await.unwrap().unwrap();
    assert_eq!(rx.recv().await, Some(2));
    drop(rx);
    assert!(matches!(tx.send_timeout(3, SHORT).await, Err(SendTimeoutError::Closed(3))));
  });
}

#[test]
fn a_mutex_guard_can_be_narrowed() {
  run(async {
    let mutex = Arc::new(Mutex::new((1, String::from("a"))));
    let mut text = MutexGuard::map(mutex.lock().await, |data| &mut data.1);
    text.push('b');
    assert!(mutex.try_lock().is_err());
    drop(text);
    let whole = MutexGuard::try_map(mutex.lock().await, |_| None::<&mut u8>).unwrap_err();
    assert_eq!(format!("{whole:?} {mutex:?}"), "(1, \"ab\") Mutex { data: <locked> }");
    drop(whole);
    let mut number = OwnedMutexGuard::map(mutex.clone().lock_owned().await, |data| &mut data.0);
    *number += 1;
    // To another task, with the lock.
    spawn(async move { *number += 1 }).await.unwrap();
    assert_eq!(*mutex.lock().await, (3, String::from("ab")));
    let unsized_: Arc<Mutex<[u8]>> = Arc::new(Mutex::new([1, 2, 3]));
    unsized_.lock().await[0] = 9;
    assert_eq!(unsized_.lock_owned().await[..], [9, 2, 3]);
  });
}

#[test]
fn mpsc_receives_many_and_counts() {
  run(async {
    let (tx, mut rx) = mpsc::channel(4);
    assert_eq!(rx.try_recv(), Err(TryRecvError::Empty));
    let mut permits = tx.reserve_many(3).await.unwrap();
    assert_eq!((tx.capacity(), tx.max_capacity()), (1, 4));
    permits.next().unwrap().send(0);
    permits.next().unwrap().send(1);
    drop(permits);
    assert_eq!((tx.capacity(), rx.len()), (2, 2));
    tx.try_send(2).unwrap();
    tx.try_send(3).unwrap();
    assert!(matches!(tx.try_send(4), Err(TrySendError::Full(4))));
    assert!(matches!(tx.send_timeout(4, SHORT).await, Err(SendTimeoutError::Timeout(4))));
    assert!(tx.reserve_many(5).await.is_err());
    // Two wait, and one call makes place for both.
    let waits: Vec<_> = (4..6).map(|i| spawn({ let tx = tx.clone(); async move { tx.send(i).await } })).collect();
    sleep(SHORT).await;
    let mut got = Vec::new();
    assert_eq!(rx.recv_many(&mut got, 3).await, 3);
    for task in waits {
      task.await.unwrap().unwrap();
    }
    assert_eq!(rx.recv_many(&mut got, 100).await, 3);
    assert_eq!(got, [0, 1, 2, 3, 4, 5]);
    let permit = tx.clone().reserve_owned().await.unwrap();
    assert!(permit.same_channel_as_sender(&tx));
    let tx2 = permit.send(6);
    let weak = tx.downgrade();
    assert_eq!((tx2.strong_count(), tx2.weak_count()), (2, 1));
    drop((tx, tx2));
    assert!(weak.upgrade().is_none());
    assert_eq!((rx.recv().await, rx.recv().await), (Some(6), None));
    assert_eq!(rx.try_recv(), Err(TryRecvError::Disconnected));
    assert_eq!(rx.recv_many(&mut got, 1).await, 0);
  });
}

#[test]
fn senders_hear_that_the_receiver_is_gone() {
  run(async {
    let (tx, rx) = mpsc::unbounded_channel::<()>();
    let mpsc_closed = spawn(async move { tx.closed().await });
    let (mut tx, rx2) = oneshot::channel::<()>();
    assert!(!tx.is_closed());
    let oneshot_closed = spawn(async move { tx.closed().await });
    let (tx, rx3) = watch::channel(());
    let watch_closed = spawn(async move { tx.closed().await });
    let (tx, rx4) = broadcast::channel::<()>(1);
    let broadcast_closed = spawn(async move { tx.closed().await });
    sleep(SHORT).await;
    drop((rx, rx2, rx3, rx4));
    mpsc_closed.await.unwrap();
    oneshot_closed.await.unwrap();
    watch_closed.await.unwrap();
    broadcast_closed.await.unwrap();
  });
}

#[test]
fn a_closed_oneshot_keeps_what_was_sent() {
  let (tx, mut rx) = oneshot::channel();
  assert_eq!(rx.try_recv(), Err(oneshot::error::TryRecvError::Empty));
  tx.send(1).unwrap();
  rx.close();
  assert_eq!(rx.try_recv(), Ok(1));
  assert_eq!(rx.try_recv(), Err(oneshot::error::TryRecvError::Closed));
  let (tx, mut rx) = oneshot::channel();
  rx.close();
  assert_eq!(tx.send(1), Err(1));
}

#[test]
fn notified_can_wait_without_a_poll() {
  run(async {
    let notify = Arc::new(Notify::new());
    let mut first = pin!(notify.clone().notified_owned());
    assert!(!first.as_mut().enable());
    let mut last = pin!(notify.notified());
    assert!(!last.as_mut().enable());
    notify.notify_last();
    last.await;
    assert!(is_pending(&mut first).await);
    notify.notify_one();
    first.await;
  });
}

/// A notification that nobody saw goes on from the same end of the queue.
#[test]
fn a_dropped_waiter_passes_its_notification_on() {
  run(async {
    for is_last in [false, true] {
      let notify = Notify::new();
      let mut waiting: Vec<_> = (0..4).map(|_| Box::pin(notify.notified())).collect();
      assert!(waiting.iter_mut().all(|waiter| !waiter.as_mut().enable()));
      if is_last { notify.notify_last() } else { notify.notify_one() }
      // Twice.
      for _ in 0..2 {
        drop(waiting.remove(if is_last { waiting.len() - 1 } else { 0 }));
      }
      let served: Vec<_> = waiting.iter_mut().map(|waiter| waiter.as_mut().enable()).collect();
      assert_eq!(served, [!is_last, is_last]);
    }
  });
}

#[test]
fn watch_tells_only_of_changes() {
  run(async {
    let (tx, mut rx) = watch::channel(1);
    assert!(!tx.send_if_modified(|_| false));
    assert!(!rx.has_changed().unwrap());
    rx.mark_changed();
    rx.changed().await.unwrap();
    let tx2 = tx.clone();
    let task = spawn(async move { rx.wait_for(|n| *n >= 3).await.map(|n| *n).unwrap() });
    for n in 2..4 {
      sleep(SHORT).await;
      tx2.send_replace(n);
    }
    assert_eq!(task.await.unwrap(), 3);
    let mut rx = tx.subscribe();
    drop(tx);
    assert!(is_pending(rx.changed()).await);
    drop(tx2);
    assert!(rx.changed().await.is_err());
    // The last value is there all the same.
    assert_eq!(*rx.wait_for(|n| *n == 3).await.unwrap(), 3);
    assert!(rx.wait_for(|n| *n == 4).await.is_err());
  });
}

#[test]
fn broadcast_skips_what_was_overwritten() {
  run(async {
    let (tx, mut rx) = broadcast::channel(2);
    let mut rx2 = rx.resubscribe();
    (0..5).for_each(|i| assert_eq!(tx.send(i).unwrap(), 2));
    assert_eq!(rx.len(), 5);
    assert_eq!(rx.recv().await, Err(broadcast::error::RecvError::Lagged(3)));
    assert_eq!((rx.recv().await, rx.recv().await), (Ok(3), Ok(4)));
    let mut late = tx.subscribe();
    drop(tx);
    assert_eq!(late.recv().await, Err(broadcast::error::RecvError::Closed));
    assert_eq!(rx2.try_recv(), Err(broadcast::error::TryRecvError::Lagged(3)));
  });
}
