//! A task that yields goes into the global queue, once, and comes back at a look there.

use lion_executor::{spawn, Runtime, RuntimeBuilder};
use lion_utility::yield_now;
use std::future::{poll_fn, Future};
use std::pin::pin;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::SeqCst};
use std::sync::{Arc, Mutex};
use std::task::{Poll, Waker};

/// Keeps the local queue busy for `n` polls.
async fn turns(n: usize) {
  let mut left = n;
  poll_fn(|cx| {
    if left == 0 {
      return Poll::Ready(());
    }
    left -= 1;
    cx.waker().wake_by_ref();
    Poll::Pending
  })
  .await
}

/// How often a busy task is polled until one that yielded comes back.
fn polls_until_a_yield_ends(runtime: Runtime) -> usize {
  let is_back = Arc::new(AtomicBool::new(false));
  let is_back2 = is_back.clone();
  runtime.block_on(async {
    let yields = spawn(async move {
      yield_now().await;
      is_back2.store(true, SeqCst);
    });
    let busy = spawn(async move {
      let mut n_polls = 0;
      while !is_back.load(SeqCst) && n_polls < 10_000 {
        turns(1).await;
        n_polls += 1;
      }
      n_polls
    });
    yields.await.unwrap();
    busy.await.unwrap()
  })
}

#[test]
fn a_task_that_yielded_comes_back_though_the_local_queue_never_runs_empty() {
  let n_polls = polls_until_a_yield_ends(Runtime::new().unwrap());
  assert!((1..=61).contains(&n_polls), "{n_polls} polls");
  let runtime = RuntimeBuilder::new().global_queue_interval(5).build().unwrap();
  let n_polls = polls_until_a_yield_ends(runtime);
  assert!((1..=5).contains(&n_polls), "{n_polls} polls");
}

#[test]
fn tasks_that_yield_take_turns() {
  let log = Arc::new(Mutex::new(Vec::new()));
  Runtime::new().unwrap().block_on(async {
    let tasks: Vec<_> = (0..3).map(|i| {
      let log = log.clone();
      spawn(async move {
        for _ in 0..3 {
          log.lock().unwrap().push(i);
          yield_now().await;
        }
      })
    }).collect();
    for task in tasks {
      task.await.unwrap();
    }
  });
  assert_eq!(*log.lock().unwrap(), [0, 1, 2, 0, 1, 2, 0, 1, 2]);
}

/// Polls of a task that yields once and then waits, if `wake` gets its waker meanwhile.
/// With `in_its_poll`, that happens in the turn in which it yields, otherwise after it.
fn polls_of_a_woken_yielder(in_its_poll: bool, wake: fn(Waker)) -> usize {
  let n_polls = Arc::new(AtomicUsize::new(0));
  let slot = Arc::new(Mutex::new(None::<Waker>));
  Runtime::new().unwrap().block_on(async {
    let (n_polls2, slot2) = (n_polls.clone(), slot.clone());
    drop(spawn(async move {
      let mut yields = pin!(yield_now());
      poll_fn(|cx| {
        if n_polls2.fetch_add(1, SeqCst) == 0 {
          assert!(yields.as_mut().poll(cx).is_pending());
          if in_its_poll {
            wake(cx.waker().clone());
          } else {
            *slot2.lock().unwrap() = Some(cx.waker().clone());
          }
        }
        Poll::<()>::Pending
      })
      .await
    }));
    spawn(async move {
      if let Some(waker) = slot.lock().unwrap().take() {
        wake(waker);
      }
    })
    .await
    .unwrap();
    turns(200).await;
    spawn(turns(200)).await.unwrap();
  });
  n_polls.load(SeqCst)
}

#[test]
fn a_task_that_yielded_and_is_woken_is_queued_once() {
  let here: fn(Waker) = |waker| {
    waker.wake_by_ref();
    waker.wake();
  };
  let elsewhere: fn(Waker) = |waker| {
    std::thread::spawn(move || {
      waker.wake_by_ref();
      waker.wake();
    })
    .join()
    .unwrap()
  };
  assert_eq!(polls_of_a_woken_yielder(true, here), 2);
  assert_eq!(polls_of_a_woken_yielder(false, here), 2);
  // One batch brings the yield and the wakes behind it.
  assert_eq!(polls_of_a_woken_yielder(false, elsewhere), 2);
}
