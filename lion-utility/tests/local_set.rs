//! `LocalSet` as programs written for Tokio use it.

use lion_executor::Runtime;
use lion_utility::task::{spawn_local, JoinSet, LocalSet};
use lion_utility::time::{sleep, timeout, Duration};
use lion_utility::yield_now;
use std::cell::{Cell, RefCell};
use std::future::pending;
use std::rc::Rc;

const SHORT: Duration = Duration::from_millis(5);

struct OnDrop(Rc<Cell<u32>>);

impl Drop for OnDrop {
  fn drop(&mut self) {
    self.0.update(|n| n + 1);
  }
}

#[test]
fn a_set_starts_what_was_spawned_before_the_runtime() {
  let set = LocalSet::new();
  let log = Rc::new(RefCell::new(Vec::new()));
  let task = set.spawn_local({
    let log = log.clone();
    async move {
      log.borrow_mut().push("outer");
      let inner = log.clone();
      spawn_local(async move {
        sleep(SHORT).await;
        inner.borrow_mut().push("inner");
      });
      Rc::new(7)
    }
  });
  let aborted = set.spawn_local(pending::<()>());
  aborted.abort();
  let late = set.spawn_local(pending::<()>());
  let rt = Runtime::new().unwrap();
  assert_eq!(*set.block_on(&rt, task).unwrap(), 7);
  assert!(rt.block_on(aborted).unwrap_err().is_cancelled());
  // Started and asleep by now.
  late.abort();
  assert!(rt.block_on(timeout(100 * SHORT, late)).unwrap().unwrap_err().is_cancelled());
  // Waits also for the task that a task spawned.
  rt.block_on(set);
  assert_eq!(*log.borrow(), ["outer", "inner"]);
}

/// Also if the task was spawned before there was a runtime, and while it runs another task.
#[test]
fn a_task_sees_the_id_of_its_handle() {
  let set = LocalSet::new();
  let id = || lion_executor::try_id().unwrap();
  let task = set.spawn_local(async move {
    let first = id();
    yield_now().await;
    let inner = Runtime::new().unwrap();
    let nested = inner.spawn(async move { id() });
    let nested_id = nested.id();
    assert_eq!(inner.block_on(nested).unwrap(), nested_id);
    assert!(first != nested_id && id() == first);
    first
  });
  let failed = set.spawn_local(async { std::panic::resume_unwind(Box::new(())) });
  let (expected, failed_id) = (task.id(), failed.id());
  let rt = Runtime::new().unwrap();
  assert_eq!(set.block_on(&rt, task).unwrap(), expected);
  let error = set.block_on(&rt, failed).map(|()| ()).unwrap_err();
  assert_eq!(error.id(), failed_id);
}

#[test]
fn a_dropped_set_drops_its_futures() {
  let n_dropped = Rc::new(Cell::new(0));
  let guarded = || {
    let guard = OnDrop(n_dropped.clone());
    async move {
      let _guard = guard;
      pending::<()>().await
    }
  };
  let never_started = LocalSet::new();
  let handle = never_started.spawn_local(guarded());
  drop(never_started);
  assert_eq!(n_dropped.get(), 1);
  let rt = Runtime::new().unwrap();
  rt.block_on(async {
    assert!(handle.await.unwrap_err().is_cancelled());
    let set = LocalSet::new();
    let handle = set.spawn_local(guarded());
    set.run_until(async { spawn_local(guarded()) }).await;
    yield_now().await;
    drop(set);
    assert!(handle.await.unwrap_err().is_cancelled());
    yield_now().await;
    assert_eq!(n_dropped.get(), 3);
    // Without a set: the runtime's drop is its end.
    spawn_local(guarded());
  });
  drop(rt);
  assert_eq!(n_dropped.get(), 4);
}

#[test]
fn a_set_forgets_finished_tasks_and_can_go_on() {
  Runtime::new().unwrap().block_on(async {
    let mut set = LocalSet::new();
    let n_run = Rc::new(Cell::new(0));
    for _ in 0..3 {
      for _ in 0..200 {
        let n_run = n_run.clone();
        set.spawn_local(async move { n_run.update(|n| n + 1) });
      }
      (&mut set).await;
    }
    assert_eq!(n_run.get(), 600);
  });
}

#[test]
fn a_join_set_takes_local_tasks() {
  Runtime::new().unwrap().block_on(async {
    let set = LocalSet::new();
    let mut tasks = JoinSet::new();
    tasks.spawn_local_on(async { Rc::new(1) }, &set);
    let _guard = set.enter();
    tasks.spawn_local(async { Rc::new(2) });
    assert_eq!(tasks.join_all().await.iter().map(|n| **n).sum::<i32>(), 3);
  });
}

#[test]
fn a_set_keeps_only_the_last_waker() {
  use std::future::Future;
  use std::sync::atomic::{AtomicU32, Ordering::Relaxed};
  use std::sync::Arc;
  use std::task::{Context, Wake, Waker};
  struct Count(AtomicU32);
  impl Wake for Count {
    fn wake(self: Arc<Self>) {
      self.0.fetch_add(1, Relaxed);
    }
  }
  Runtime::new().unwrap().block_on(async {
    let mut set = LocalSet::new();
    let task = set.spawn_local(yield_now());
    let counts: Vec<_> = (0..10).map(|_| Arc::new(Count(AtomicU32::new(0)))).collect();
    for count in &counts {
      let waker = Waker::from(count.clone());
      assert!(std::pin::Pin::new(&mut set).poll(&mut Context::from_waker(&waker)).is_pending());
    }
    assert!(counts[..9].iter().all(|count| Arc::strong_count(count) == 1));
    task.await.unwrap();
    let n_wakes: Vec<_> = counts.iter().map(|count| count.0.load(Relaxed)).collect();
    assert_eq!(n_wakes, [0, 0, 0, 0, 0, 0, 0, 0, 0, 1]);
  });
}
