//! Where channels and `Notify` must do as Tokio's, beyond passing values on.

use lion_executor::{spawn, Runtime};
use lion_utility::sync::{broadcast, mpsc, oneshot, watch, Notify};
use lion_utility::time::{timeout, Duration};
use std::future::Future;

const SHORT: Duration = Duration::from_millis(20);

fn run(test: impl Future<Output = ()>) {
  let bound = Duration::from_secs(if cfg!(miri) { 300 } else { 20 });
  Runtime::new().unwrap().block_on(timeout(bound, test)).expect("the test hangs");
}

/// Although a sender is still there.
#[test]
fn a_closed_mpsc_channel_ends_once_it_is_empty() {
  run(async {
    let (tx, mut rx) = mpsc::channel(4);
    tx.send(1).await.unwrap();
    rx.close();
    assert!(tx.send(2).await.is_err());
    assert_eq!(rx.recv().await, Some(1));
    assert_eq!(rx.recv().await, None);
    let (tx, mut rx) = mpsc::unbounded_channel();
    tx.send(1).unwrap();
    rx.close();
    assert!(tx.send(2).is_err());
    assert_eq!(rx.recv().await, Some(1));
    assert_eq!(rx.recv().await, None);
  });
}

/// A place reserved before the close may still be filled.
#[test]
fn a_closed_mpsc_channel_waits_for_reserved_places() {
  run(async {
    let (tx, mut rx) = mpsc::channel(4);
    let (a, b) = (tx.reserve().await.unwrap(), tx.reserve().await.unwrap());
    rx.close();
    assert!(timeout(SHORT, rx.recv()).await.is_err());
    a.send(1);
    assert_eq!(rx.recv().await, Some(1));
    let waits = spawn(async move { rx.recv().await });
    assert!(timeout(SHORT, std::future::pending::<()>()).await.is_err());
    drop(b);
    assert_eq!(waits.await.unwrap(), None);
  });
}

/// A request in the queue holds the sender for its answer: who waits for that must hear of it.
#[test]
fn a_dropped_mpsc_receiver_drops_what_is_queued() {
  run(async {
    let (tx, rx) = mpsc::channel(4);
    let (request, answer) = oneshot::channel::<()>();
    assert!(tx.send(request).await.is_ok());
    drop(rx);
    assert!(answer.await.is_err());
    let (tx, rx) = mpsc::unbounded_channel();
    let (request, answer) = oneshot::channel::<()>();
    assert!(tx.send(request).is_ok());
    drop(rx);
    assert!(answer.await.is_err());
  });
}

#[test]
fn broadcast_knows_its_receivers() {
  run(async {
    let (tx, mut rx) = broadcast::channel(4);
    let tx2 = tx.clone();
    assert_eq!(tx.receiver_count(), 1);
    assert_eq!(tx2.send(1).unwrap(), 1);
    assert_eq!(rx.try_recv().unwrap(), 1);
    assert!(matches!(rx.try_recv(), Err(broadcast::error::TryRecvError::Empty)));
    drop(rx);
    assert_eq!(tx.receiver_count(), 0);
    assert_eq!(tx.send(2).unwrap_err().0, 2);
    let mut rx = tx.subscribe();
    drop((tx, tx2));
    assert!(matches!(rx.try_recv(), Err(broadcast::error::TryRecvError::Closed)));
  });
}

#[test]
fn watch_tells_that_nobody_listens() {
  let (tx, rx) = watch::channel(0);
  tx.send(1).unwrap();
  drop(rx);
  assert_eq!(tx.send(2).unwrap_err().0, 2);
  assert_eq!(*tx.borrow(), 1);
  assert_eq!(tx.send_replace(3), 1);
  assert_eq!(*tx.subscribe().borrow(), 3);
}

/// In a thread of its own, as a deadlock would stop the whole runtime.
#[test]
fn a_watch_value_can_be_borrowed_twice() {
  let (done, is_done) = std::sync::mpsc::channel();
  std::thread::spawn(move || {
    let (tx, rx) = watch::channel(5);
    let (a, b, c) = (rx.borrow(), rx.borrow(), tx.borrow());
    done.send(*a + *b + *c).unwrap();
  });
  assert_eq!(is_done.recv_timeout(std::time::Duration::from_secs(5)), Ok(15));
}

#[test]
fn notify_keeps_one_permit() {
  run(async {
    let notify = Notify::new();
    notify.notify_one();
    notify.notify_one();
    notify.notified().await;
    assert!(timeout(SHORT, notify.notified()).await.is_err());
  });
}

/// A broadcast value whose `clone` and `drop` use its channel, and which is not `Sync`.
#[test]
fn a_broadcast_value_may_use_its_channel() {
  use lion_utility::sync::broadcast::{channel, Sender};
  struct Message(Option<Sender<Message>>, std::cell::Cell<u32>);
  impl Clone for Message {
    fn clone(&self) -> Self {
      self.1.update(|n| n + 1);
      Message(self.0.clone(), self.1.clone())
    }
  }
  impl Drop for Message {
    fn drop(&mut self) {
      if let Some(sender) = &self.0 {
        assert!(sender.receiver_count() <= 4);
      }
    }
  }
  let (done, is_done) = std::sync::mpsc::channel();
  std::thread::spawn(move || {
    let (tx, rx) = channel(2);
    let receivers: Vec<_> = (0..3).map(|_| tx.subscribe()).chain([rx]).collect();
    // The first one is overwritten.
    for _ in 0..3 {
      assert!(tx.send(Message(Some(tx.clone()), Default::default())).is_ok());
    }
    let threads: Vec<_> = receivers.into_iter().map(|mut rx| {
      std::thread::spawn(move || {
        assert!(rx.blocking_recv().is_err());
        assert!(rx.blocking_recv().is_ok() && rx.try_recv().is_ok());
      })
    }).collect();
    threads.into_iter().for_each(|t| t.join().unwrap());
    assert!(tx.send(Message(None, Default::default())).is_err());
    done.send(()).unwrap();
  });
  is_done.recv_timeout(std::time::Duration::from_secs(20)).expect("hangs or fails");
}
