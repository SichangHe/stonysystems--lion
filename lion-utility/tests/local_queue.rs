//! Wakes on the executor's thread go straight to the back of its local queue.

use lion_executor::{spawn, Runtime, RuntimeBuilder};
use std::cell::RefCell;
use std::future::{poll_fn, Future};
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::pin::Pin;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::SeqCst};
use std::sync::{Arc, Mutex};
use std::task::{Context, Poll, Waker};
use std::time::Duration;

type Slot = Arc<Mutex<Option<Waker>>>;

fn wake(slot: &Slot) {
  let waker = slot.lock().unwrap().take();
  if let Some(waker) = waker {
    waker.wake();
  }
}

/// Stores its waker in `slot` and returns when polled again.
fn wait_in(slot: Slot) -> impl Future<Output = ()> + Send {
  let mut stored = false;
  poll_fn(move |cx| {
    if std::mem::replace(&mut stored, true) {
      return Poll::Ready(());
    }
    *slot.lock().unwrap() = Some(cx.waker().clone());
    Poll::Pending
  })
}

/// Lets the other tasks run `n` times.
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

#[test]
fn woken_tasks_run_in_wake_order_behind_the_queue() {
  let log = Arc::new(Mutex::new(Vec::new()));
  let (first, second) = (Slot::default(), Slot::default());
  Runtime::new().unwrap().block_on(async {
    let mut tasks = Vec::new();
    for (name, slot) in [("first", &first), ("second", &second)] {
      let (log, slot) = (log.clone(), slot.clone());
      tasks.push(spawn(async move {
        wait_in(slot).await;
        log.lock().unwrap().push(name);
      }));
    }
    {
      let (log, first, second) = (log.clone(), first.clone(), second.clone());
      tasks.push(spawn(async move {
        wake(&second);
        wake(&first);
        turns(1).await;
        log.lock().unwrap().push("waker");
      }));
    }
    let log = log.clone();
    tasks.push(spawn(async move { log.lock().unwrap().push("queued") }));
    for task in tasks {
      task.await.unwrap();
    }
  });
  assert_eq!(*log.lock().unwrap(), ["queued", "second", "first", "waker"]);
}

#[test]
fn a_task_that_always_wakes_itself_starves_no_other_source() {
  let stop = Arc::new(AtomicBool::new(false));
  let slot = Slot::default();
  let other_thread = {
    let slot = slot.clone();
    std::thread::spawn(move || loop {
      std::thread::sleep(Duration::from_millis(20));
      if slot.lock().unwrap().is_some() {
        return wake(&slot);
      }
    })
  };
  Runtime::new().unwrap().block_on(async {
    let busy = {
      let stop = stop.clone();
      spawn(async move {
        while !stop.load(SeqCst) {
          turns(1).await;
        }
      })
    };
    spawn(wait_in(slot)).await.unwrap();
    spawn(async {}).await.unwrap();
    lion_utility::time::sleep(Duration::from_millis(5)).await;
    stop.store(true, SeqCst);
    busy.await.unwrap();
  });
  other_thread.join().unwrap();
}

/// The other thread is done before the busy task goes on, so the number of polls is not a matter of luck.
fn polls_until_a_remote_wake_is_seen(runtime: Runtime) -> usize {
  let slot = Slot::default();
  let is_done = Arc::new(AtomicBool::new(false));
  runtime.block_on(async {
    let (slot2, is_done2) = (slot.clone(), is_done.clone());
    let waits = spawn(async move {
      wait_in(slot2).await;
      is_done2.store(true, SeqCst);
    });
    let busy = spawn(async move {
      while slot.lock().unwrap().is_none() {
        turns(1).await;
      }
      std::thread::spawn(move || wake(&slot)).join().unwrap();
      let mut n_polls = 0;
      while !is_done.load(SeqCst) {
        turns(1).await;
        n_polls += 1;
      }
      n_polls
    });
    waits.await.unwrap();
    busy.await.unwrap()
  })
}

#[test]
fn a_wake_from_another_thread_is_seen_soon_though_the_queue_never_runs_empty() {
  let n_polls = polls_until_a_remote_wake_is_seen(Runtime::new().unwrap());
  assert!(n_polls <= 61, "{n_polls} polls");
}

#[test]
fn users_can_set_how_often_the_worker_looks_at_the_global_queue() {
  let runtime = RuntimeBuilder::new().global_queue_interval(5).global_queue_batch(1).build().unwrap();
  let n_polls = polls_until_a_remote_wake_is_seen(runtime);
  assert!(n_polls <= 5, "{n_polls} polls");
}

#[test]
#[should_panic(expected = "global_queue_interval must be > 0")]
fn zero_turns_between_looks_are_refused() {
  let _ = RuntimeBuilder::new().global_queue_interval(0);
}

#[test]
#[should_panic(expected = "global_queue_batch must be > 0")]
fn an_empty_batch_is_refused() {
  let _ = RuntimeBuilder::new().global_queue_batch(0);
}

/// More tasks than fit one batch, sent while the worker sleeps, all of them get polled.
#[test]
fn many_spawns_and_wakes_from_other_threads_at_once() {
  let runtime = RuntimeBuilder::new().global_queue_batch(7).build().unwrap();
  let handle = runtime.handle().clone();
  let threads: Vec<_> = (0..4).map(|_| {
    let handle = handle.clone();
    std::thread::spawn(move || {
      (0..500).map(|_| {
        let slot = Slot::default();
        let join = handle.spawn(wait_in(slot.clone()));
        (slot, join)
      }).collect::<Vec<_>>()
    })
  }).collect();
  runtime.block_on(async {
    for thread in threads {
      let tasks = thread.join().unwrap();
      let (slots, joins): (Vec<_>, Vec<_>) = tasks.into_iter().unzip();
      let waker = std::thread::spawn(move || {
        for slot in &slots {
          while slot.lock().unwrap().is_none() {
            std::thread::yield_now();
          }
          // The second wake finds the task queued or finished.
          let waker = slot.lock().unwrap().clone().unwrap();
          waker.wake_by_ref();
          wake(slot);
        }
      });
      for join in joins {
        join.await.unwrap();
      }
      waker.join().unwrap();
    }
  });
}

/// Wakes the task in the slot when it is dropped.
struct WakeOnDrop(Slot);

impl Drop for WakeOnDrop {
  fn drop(&mut self) {
    wake(&self.0);
  }
}

struct PanicsAfterWake(Slot);

impl Future for PanicsAfterWake {
  type Output = ();
  fn poll(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<()> {
    cx.waker().wake_by_ref();
    wake(&self.0);
    panic!("after two wakes")
  }
}

#[test]
fn a_wake_from_a_destructor_is_not_lost() {
  let slot = Slot::default();
  Runtime::new().unwrap().block_on(async {
    let waits = spawn(wait_in(slot.clone()));
    turns(2).await;
    let guard = WakeOnDrop(slot.clone());
    spawn(async move { drop(guard) }).await.unwrap();
    waits.await.unwrap();
  });
}

#[test]
fn wakes_before_a_panic_in_a_poll_are_kept() {
  let (slot, n_done) = (Slot::default(), Arc::new(AtomicUsize::new(0)));
  let runtime = Runtime::new().unwrap();
  let tasks = RefCell::new(Vec::new());
  let block_on = |future: Pin<Box<dyn Future<Output = ()>>>| {
    catch_unwind(AssertUnwindSafe(|| runtime.block_on(future))).is_ok()
  };
  let (slot2, n_done2) = (slot.clone(), n_done.clone());
  tasks.borrow_mut().push(runtime.handle().spawn(async move {
    wait_in(slot2).await;
    n_done2.fetch_add(1, SeqCst);
  }));
  block_on(Box::pin(turns(3)));
  runtime.handle().spawn(PanicsAfterWake(slot));
  // Whether a caught panic reaches `block_on` is not this test's concern.
  block_on(Box::pin(turns(3)));
  assert!(block_on(Box::pin(turns(3))));
  assert_eq!(n_done.load(SeqCst), 1);
}

#[test]
fn a_destructor_may_wake_a_queued_or_idle_task_at_shutdown() {
  let slot = Slot::default();
  let runtime = Runtime::new().unwrap();
  runtime.handle().spawn(wait_in(slot.clone()));
  let guard = WakeOnDrop(slot.clone());
  runtime.handle().spawn(async move {
    let _guard = guard;
    std::future::pending::<()>().await
  });
  runtime.block_on(turns(3));
  assert!(slot.lock().unwrap().is_some());
  drop(runtime);
  assert!(slot.lock().unwrap().is_none());
}

#[test]
fn a_task_spawned_on_this_thread_joins_the_local_queue_behind_the_others() {
  let log = Arc::new(Mutex::new(Vec::new()));
  let slots = [Slot::default(), Slot::default()];
  // The worker never looks at the global queue here unless its own is empty.
  let runtime = RuntimeBuilder::new().global_queue_interval(usize::MAX).build().unwrap();
  runtime.block_on(async {
    for (name, slot) in ["woken first", "woken last"].into_iter().zip(&slots) {
      let (log, slot) = (log.clone(), slot.clone());
      drop(spawn(async move {
        wait_in(slot).await;
        log.lock().unwrap().push(name);
      }));
    }
    turns(2).await;
    let log = log.clone();
    let task = spawn(async move {
      wake(&slots[0]);
      let log2 = log.clone();
      drop(spawn(async move { log2.lock().unwrap().push("spawned") }));
      wake(&slots[1]);
      log.lock().unwrap().push("now");
    });
    let _ = task.await;
    turns(3).await;
  });
  assert_eq!(*log.lock().unwrap(), ["now", "woken first", "spawned", "woken last"]);
}

#[test]
fn tasks_of_other_threads_join_in_batches_behind_the_local_ones() {
  let log = Arc::new(Mutex::new(Vec::new()));
  let runtime = RuntimeBuilder::new().global_queue_interval(1).global_queue_batch(2).build().unwrap();
  let handle = runtime.handle().clone();
  runtime.block_on(async {
    let log = log.clone();
    let task = spawn(async move {
      let local = ["a", "b"].map(|name| {
        let log = log.clone();
        spawn(async move {
          for _ in 0..3 {
            log.lock().unwrap().push(name);
            turns(1).await;
          }
        })
      });
      let from_outside = std::thread::spawn(move || {
        ["1", "2", "3", "4"].map(|name| {
          let log = log.clone();
          handle.spawn(async move { log.lock().unwrap().push(name) })
        })
      });
      let from_outside = from_outside.join().unwrap();
      for task in local.into_iter().chain(from_outside) {
        task.await.unwrap();
      }
    });
    task.await.unwrap();
  });
  assert_eq!(*log.lock().unwrap(), ["a", "b", "1", "2", "a", "3", "4", "b", "a", "b"]);
}
