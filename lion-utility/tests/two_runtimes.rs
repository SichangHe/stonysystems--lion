// Two runtimes on one thread, taking turns. A wake must reach the runtime that owns the task,
// also when the other one is running at that moment.

use lion_executor::{spawn, Runtime};
use lion_utility::{time::sleep, yield_now};
use std::future::{poll_fn, Future};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::task::{Poll, Waker};
use std::time::Duration;

#[derive(Default)]
struct Shared {
  polls: AtomicUsize,
  waker: Mutex<Option<Waker>>,
}

/// Lets the current runtime run what it has queued. Never sleeps for long.
async fn run_a_while() {
  for _ in 0..20 {
    yield_now().await;
  }
}

fn wake_while_other_runs(yield_after_wake: bool) {
  let first = Runtime::new().unwrap();
  let second = Runtime::new().unwrap();
  let shared = Arc::new(Shared::default());

  let task = shared.clone();
  let _handle = first.handle().spawn(poll_fn(move |cx| {
    *task.waker.lock().unwrap() = Some(cx.waker().clone());
    if task.polls.fetch_add(1, Ordering::SeqCst) == 0 { Poll::Pending } else { Poll::Ready(()) }
  }));
  first.block_on(run_a_while());
  assert_eq!(shared.polls.load(Ordering::SeqCst), 1);

  second.block_on(async {
    shared.waker.lock().unwrap().take().unwrap().wake();
    if yield_after_wake {
      run_a_while().await;
    }
  });
  assert_eq!(shared.polls.load(Ordering::SeqCst), 1, "the wrong runtime polled the task");

  first.block_on(run_a_while());
  assert_eq!(shared.polls.load(Ordering::SeqCst), 2, "the wake was lost");
}

#[test]
fn wake_reaches_its_runtime() {
  wake_while_other_runs(false);
}

#[test]
fn wake_survives_the_other_runtimes_drains() {
  wake_while_other_runs(true);
}

/// A sleep may go to a task on another thread and end there. Its timer stays where it was set, and
/// wakes the task that set it.
#[test]
fn a_sleep_may_be_dropped_by_a_task_of_another_runtime() {
  let (to_other, sleeps) = std::sync::mpsc::channel();
  let other = std::thread::spawn(move || {
    Runtime::new().unwrap().block_on(async move { spawn(async move { drop(sleeps.recv().unwrap()) }).await.unwrap() })
  });
  Runtime::new().unwrap().block_on(async move {
    spawn(async move {
      let mut sleep = Some(Box::pin(sleep(Duration::from_millis(50))));
      poll_fn(|cx| match sleep.take() {
        Some(mut sleep) => {
          assert!(sleep.as_mut().poll(cx).is_pending());
          to_other.send(sleep).unwrap();
          Poll::Pending
        }
        None => Poll::Ready(()),
      })
      .await
    })
    .await
    .unwrap()
  });
  other.join().unwrap();
}
