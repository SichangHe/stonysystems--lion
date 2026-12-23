//! Small programs for Miri with many seeds, from the review of f749e02. (authored by agents)

use lion::StealingRuntime;
use std::future::poll_fn;
use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};
use std::sync::{Arc, Mutex};
use std::task::{Poll, Waker};

/// Two tasks and an outside thread wake each other while two workers steal and shut down.
#[test]
fn spawn_wake_steal_shutdown() {
  let n_dropped = Arc::new(AtomicUsize::new(0));
  struct Note(Arc<AtomicUsize>, Box<usize>);
  impl Drop for Note {
    fn drop(&mut self) {
      self.0.fetch_add(*self.1, SeqCst);
    }
  }
  let slot: Arc<Mutex<Option<Waker>>> = Arc::default();
  let rt = StealingRuntime::new(2).unwrap();
  let handle = rt.handle().clone();
  let outside = {
    let slot = slot.clone();
    std::thread::spawn(move || {
      for _ in 0..4 {
        let waker = slot.lock().unwrap().clone();
        if let Some(waker) = waker {
          waker.wake();
        }
        std::thread::yield_now();
      }
    })
  };
  for _ in 0..3 {
    let (slot, note) = (slot.clone(), Note(n_dropped.clone(), Box::new(1)));
    handle.spawn(async move {
      let note = note;
      let child = lion::spawn(async { 7 });
      lion::task::yield_now().await;
      assert_eq!(child.await.unwrap(), 7);
      // Never ready: other tasks and the thread outside wake it.
      poll_fn(|cx| {
        let _in_poll = &note;
        if let Some(other) = slot.lock().unwrap().replace(cx.waker().clone()) {
          if !other.will_wake(cx.waker()) {
            other.wake();
          }
        }
        Poll::<()>::Pending
      })
      .await;
    });
  }
  assert_eq!(rt.block_on(async { lion::spawn(async { 5 }).await.unwrap() }), 5);
  drop(rt);
  outside.join().unwrap();
  slot.lock().unwrap().take();
  assert_eq!(n_dropped.load(SeqCst), 3);
}

/// A timer registered on one worker is dropped or polled on others.
#[test]
fn timers_move_between_threads() {
  use lion::time::{sleep, timeout, Duration};
  let rt = StealingRuntime::new(2).unwrap();
  rt.block_on(async {
    let tasks: Vec<_> = (0..3)
      .map(|i| {
        lion::spawn(async move {
          let long = Box::pin(sleep(Duration::from_millis(500)));
          let result = timeout(Duration::from_millis(1 + i), long).await;
          lion::spawn(async move { drop(result) }).await.unwrap();
        })
      })
      .collect();
    for task in tasks {
      task.await.unwrap();
    }
  });
}
