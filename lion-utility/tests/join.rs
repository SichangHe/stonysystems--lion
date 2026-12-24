//! `JoinHandle`, `AbortHandle` and `JoinSet`.
//! Tests marked `tokio` are adapted from Tokio 1.55.0, tests/task_abort.rs and
//! tests/task_join_set.rs, see LICENSE-tokio.

use lion_executor::{spawn, spawn_blocking, try_id, AbortHandle, Runtime};
use lion_utility::sync::oneshot;
use lion_utility::task::JoinSet;
use lion_utility::time::sleep;
use lion_utility::yield_now;
use std::future::{pending, Future};
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::sync::mpsc;
use std::sync::Arc;
use std::time::Duration;

/// Fails instead of hanging.
fn run(test: impl Future<Output = ()> + Send + 'static) {
  let (tx, rx) = mpsc::channel();
  let thread = std::thread::spawn(move || {
    Runtime::new().unwrap().block_on(test);
    tx.send(()).unwrap();
  });
  if let Err(mpsc::RecvTimeoutError::Timeout) = rx.recv_timeout(Duration::from_secs(20)) {
    panic!("the test hangs");
  }
  if let Err(e) = thread.join() {
    std::panic::resume_unwind(e);
  }
}

struct PanicOnDrop;
impl Drop for PanicOnDrop {
  fn drop(&mut self) {
    panic!("Well what did you expect would happen...");
  }
}

// tokio
#[test]
fn abort_wakes_a_task_whose_handle_is_dropped() {
  run(async {
    let alive = Arc::new(());
    let weak = Arc::downgrade(&alive);
    let handle = spawn(async move {
      let _alive = alive;
      sleep(Duration::from_secs(100)).await
    });
    sleep(Duration::from_millis(10)).await;
    handle.abort();
    drop(handle);
    sleep(Duration::from_millis(10)).await;
    assert!(weak.upgrade().is_none());
  });
}

// tokio
#[test]
fn an_aborted_task_that_panics_on_drop_gives_the_panic() {
  run(async {
    let handle = spawn(async {
      let _panics = PanicOnDrop;
      pending::<()>().await
    });
    yield_now().await;
    yield_now().await;
    handle.abort();
    assert!(handle.await.unwrap_err().is_panic());
  });
}

// tokio
#[test]
fn errors_name_the_task_and_the_panic() {
  run(async {
    let handle = spawn(async { panic!("Format-args payload: {}", 1234) });
    let id = handle.id();
    let e = handle.await.map(|()| ()).unwrap_err();
    assert_eq!(e.id(), id);
    assert_eq!(e.to_string(), format!("task {id} panicked with message \"Format-args payload: 1234\""));
    assert_eq!(format!("{e:?}"), format!("JoinError::Panic({id:?}, \"Format-args payload: 1234\", ...)"));

    let handle = spawn(async { std::panic::panic_any(1234i32) });
    let id = handle.id();
    let e = handle.await.map(|()| ()).unwrap_err();
    assert_eq!(e.to_string(), format!("task {id} panicked"));
    assert_eq!(*e.into_panic().downcast::<i32>().unwrap(), 1234);

    let handle = spawn(pending::<()>());
    handle.abort();
    let id = handle.id();
    let e = handle.await.unwrap_err();
    assert_eq!(e.to_string(), format!("task {id} was cancelled"));
    assert!(e.try_into_panic().unwrap_err().is_cancelled());
  });
}

#[test]
fn a_task_knows_its_id() {
  run(async {
    let handle = spawn(async { try_id().unwrap() });
    let id = handle.id();
    assert_eq!(handle.abort_handle().id(), id);
    assert_eq!(handle.await.unwrap(), id);
  });
  assert!(try_id().is_none());
}

/// Also if it ends before `spawn` returns, which is likely from another thread.
#[test]
fn an_error_has_the_id_of_the_handle() {
  run(async {
    let handle = lion_executor::ExecutorHandle::current();
    let (done, all_done) = oneshot::channel();
    std::thread::spawn(move || {
      let n = if cfg!(miri) { 3 } else { 20_000 };
      let is_wrong = |_: &i32| {
        // Without the panic hook, which would print.
        let task = handle.spawn(async { std::panic::resume_unwind(Box::new(())) });
        let id = task.id();
        while !task.is_finished() {
          // Not only spinning: on one CPU, the runtime would wait for the end of this thread's turn each time.
          std::thread::yield_now();
        }
        let result: Result<(), _> = Runtime::new().unwrap().block_on(task);
        result.unwrap_err().id() != id
      };
      done.send((0..n).filter(is_wrong).count()).unwrap();
    });
    assert_eq!(all_done.await.unwrap(), 0);
  });
}

/// Cloning a waker can run any code. Here it waits for the task.
#[test]
fn a_waker_is_not_cloned_under_the_lock() {
  use std::task::{Context, RawWaker, RawWakerVTable, Waker};
  thread_local!(static ON_CLONE: std::cell::RefCell<Option<Box<dyn FnOnce()>>> = const { std::cell::RefCell::new(None) });
  fn clone(_: *const ()) -> RawWaker {
    if let Some(f) = ON_CLONE.take() {
      f();
    }
    RawWaker::new(std::ptr::null(), &TABLE)
  }
  static TABLE: RawWakerVTable = RawWakerVTable::new(clone, |_| (), |_| (), |_| ());
  run(async {
    let (go, wait) = mpsc::channel::<()>();
    let mut task = spawn_blocking(move || wait.recv().unwrap());
    let observer = task.abort_handle();
    let waker = unsafe { Waker::from_raw(clone(std::ptr::null())) };
    ON_CLONE.set(Some(Box::new(move || {
      go.send(()).unwrap();
      while !observer.is_finished() {
        std::thread::yield_now();
      }
    })));
    assert!(std::pin::Pin::new(&mut task).poll(&mut Context::from_waker(&waker)).is_ready());
  });
}

#[test]
fn is_finished_follows_the_task() {
  run(async {
    let (tx, rx) = oneshot::channel::<()>();
    let handle = spawn(async { rx.await.unwrap() });
    let abort = handle.abort_handle();
    yield_now().await;
    yield_now().await;
    assert!(!handle.is_finished() && !abort.is_finished());
    tx.send(()).unwrap();
    while !handle.is_finished() {
      yield_now().await;
    }
    assert!(abort.is_finished());
    abort.abort();
    handle.await.unwrap();
    assert!(abort.is_finished());
  });
}

#[test]
fn a_dropped_handle_does_not_keep_the_output() {
  run(async {
    let output = Arc::new(());
    let weak = Arc::downgrade(&output);
    let handle = spawn(async move { output });
    let abort = handle.abort_handle();
    drop(handle);
    while !abort.is_finished() {
      yield_now().await;
    }
    assert!(weak.upgrade().is_none());

    // Also if the task ended first, and if the output panics.
    let handle = spawn(async { PanicOnDrop });
    while !handle.is_finished() {
      yield_now().await;
    }
    assert!(catch_unwind(AssertUnwindSafe(|| drop(handle))).is_err());
    drop(spawn(async { PanicOnDrop }));
    assert_eq!(spawn(async { 3 }).await.unwrap(), 3);
  });
}

#[test]
fn a_task_can_abort_itself() {
  run(async {
    let (tx, rx) = oneshot::channel::<AbortHandle>();
    let handle = spawn(async {
      rx.await.unwrap().abort();
      pending::<()>().await
    });
    assert!(tx.send(handle.abort_handle()).is_ok());
    assert!(handle.await.unwrap_err().is_cancelled());
  });
}

#[test]
fn spawning_on_a_runtime_that_is_gone_is_cancelled() {
  let gone = Runtime::new().unwrap();
  let handle = gone.handle().clone();
  drop(gone);
  run(async move { assert!(handle.spawn(async {}).await.unwrap_err().is_cancelled()) });
}

// tokio
// Miri is too slow for the order of the timers.
#[test]
#[cfg_attr(miri, ignore)]
fn a_join_set_gives_what_ended_first() {
  run(async {
    let mut set = JoinSet::new();
    for i in 0..10 {
      set.spawn(async move { i });
      assert_eq!(set.len(), 1 + i);
    }
    set.detach_all();
    assert_eq!(set.len(), 0);
    assert!(set.join_next().await.is_none());
    for _ in 0..2 {
      for i in 0..10u64 {
        set.spawn(async move {
          sleep(Duration::from_millis(20 * (10 - i))).await;
          i as usize
        });
      }
      let mut ended = Vec::new();
      while let Some(i) = set.join_next().await.transpose().unwrap() {
        ended.push(i);
      }
      assert_eq!(ended, (0..10).rev().collect::<Vec<_>>());
    }
  });
}

// tokio
#[test]
fn dropping_a_join_set_aborts() {
  run(async {
    let mut set = JoinSet::new();
    let mut recvs = Vec::new();
    for _ in 0..16 {
      let (send, recv) = oneshot::channel::<()>();
      recvs.push(recv);
      set.spawn(async {
        pending::<()>().await;
        drop(send);
      });
    }
    drop(set);
    for recv in recvs {
      assert!(recv.await.is_err());
    }
  });
}

// tokio
#[test]
fn aborted_tasks_leave_a_join_set() {
  run(async {
    let mut set = JoinSet::new();
    let mut n_live = 16;
    for i in 0..16 {
      let abort = set.spawn(async move {
        if i % 2 != 0 {
          pending::<()>().await;
        }
        i
      });
      if i % 2 != 0 {
        abort.abort();
      }
    }
    while let Some(result) = set.join_next().await {
      match result {
        Ok(i) => assert_eq!(i % 2, 0),
        Err(e) => assert!(e.is_cancelled()),
      }
      n_live -= 1;
    }
    assert_eq!(n_live, 0);
  });
}

// tokio
#[test]
fn a_join_set_reports_cancelled_when_its_runtime_is_gone() {
  let mut set = JoinSet::new();
  let gone = Runtime::new().unwrap();
  set.spawn_on(pending::<()>(), gone.handle());
  drop(gone);
  run(async move {
    assert!(set.join_next().await.unwrap().unwrap_err().is_cancelled());
    assert!(set.join_next().await.is_none());
  });
}

// tokio
#[test]
fn join_all_gives_outputs_or_panics() {
  run(async {
    let mut outputs = (0..5).map(|i| async move { i }).collect::<JoinSet<_>>().join_all().await;
    outputs.sort();
    assert_eq!(outputs, (0..5).collect::<Vec<_>>());
  });
  let rt = Runtime::new().unwrap();
  let panics = || rt.block_on(async {
    let mut set = JoinSet::new();
    set.spawn(async { panic!("expected") });
    set.join_all().await.len()
  });
  assert!(catch_unwind(AssertUnwindSafe(panics)).is_err());
}

#[test]
fn a_join_set_takes_blocking_closures_and_tries() {
  run(async {
    let mut set = JoinSet::new();
    let (tx, rx) = mpsc::channel::<()>();
    set.spawn_blocking(move || rx.recv().unwrap());
    assert!(set.try_join_next().is_none());
    tx.send(()).unwrap();
    set.join_next().await.unwrap().unwrap();
    set.spawn_blocking(|| panic!("expected"));
    assert!(set.join_next().await.unwrap().unwrap_err().is_panic());
    set.spawn(pending());
    set.shutdown().await;
    assert!(set.is_empty() && spawn_blocking(|| ()).await.is_ok());
  });
}
