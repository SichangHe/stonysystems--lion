//! `JoinHandle`, `AbortHandle` and `JoinSet`.
//! Tests marked `tokio` are adapted from Tokio 1.55.0, tests/task_abort.rs and
//! tests/task_join_set.rs, see LICENSE-tokio.

use lion_executor::{spawn, spawn_blocking, AbortHandle, Runtime};
use lion_utility::sync::oneshot;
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

/// Also if it ends before `spawn` returns, which is likely from another thread.
#[test]
fn an_error_has_the_id_of_the_handle() {
  let rt = Runtime::new().unwrap();
  let handle = rt.handle().clone();
  rt.block_on(async {
    let (done, all_done) = oneshot::channel();
    std::thread::spawn(move || {
      let n = if cfg!(miri) { 3 } else { 20_000 };
      let is_wrong = |_: &i32| {
        // Without the panic hook, which would print.
        let task = handle.spawn(async { std::panic::resume_unwind(Box::new(())) });
        let id = task.id();
        while !task.is_finished() {
          // Both threads may share a CPU: with `spin_loop` this would then use up its time slice each time.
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

/// Its wake must not reach the queue, which holds the task as a new one.
#[test]
fn an_abort_from_another_thread_may_come_before_the_first_poll() {
  let rt = Runtime::new().unwrap();
  for _ in 0..3 {
    let kept = rt.handle().spawn(async { sleep(Duration::from_millis(1)).await; 1 });
    rt.block_on(yield_now());
    let task = rt.handle().spawn(async { 2 });
    let abort = task.abort_handle();
    std::thread::spawn(move || abort.abort()).join().unwrap();
    assert!(rt.block_on(task).unwrap_err().is_cancelled());
    assert_eq!(rt.block_on(kept).unwrap(), 1);
  }
  let task = rt.handle().spawn(async { 2 });
  let abort = task.abort_handle();
  std::thread::spawn(move || abort.abort()).join().unwrap();
  drop(rt);
  assert!(Runtime::new().unwrap().block_on(task).unwrap_err().is_cancelled());
}

/// The abort and the first poll at the same time: whoever comes second sees the other.
#[test]
fn an_abort_races_with_the_first_poll() {
  let n = if cfg!(miri) { 20 } else { 20_000 };
  let (tx, aborts) = mpsc::channel::<AbortHandle>();
  let aborter = std::thread::spawn(move || aborts.iter().for_each(|task| task.abort()));
  let rt = Runtime::new().unwrap();
  for _ in 0..n {
    let task = rt.handle().spawn(pending::<()>());
    tx.send(task.abort_handle()).unwrap();
    assert!(rt.block_on(task).unwrap_err().is_cancelled());
  }
  drop(tx);
  aborter.join().unwrap();
}
