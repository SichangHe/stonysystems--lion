//! Which runtime `spawn`, timers and sockets use.

use lion_executor::{spawn, spawn_blocking, ExecutorHandle, Runtime};
use lion_utility::net::{TcpListener, TcpStream};
use lion_utility::time::sleep;
use lion_utility::yield_now;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::future::Future;
use std::pin::pin;
use std::sync::mpsc;
use std::task::{Context, Waker};
use std::time::Duration;

const SHORT: Duration = Duration::from_millis(5);

/// Fails instead of hanging.
fn run(test: impl FnOnce() + Send + 'static) {
  let (tx, rx) = mpsc::channel();
  let thread = std::thread::spawn(move || {
    test();
    tx.send(()).unwrap();
  });
  if let Err(mpsc::RecvTimeoutError::Timeout) = rx.recv_timeout(Duration::from_secs(20)) {
    panic!("the test hangs");
  }
  if let Err(e) = thread.join() {
    std::panic::resume_unwind(e);
  }
}

#[test]
fn each_of_two_runtimes_has_its_own_timers_and_tasks() {
  run(|| {
    let (first, second) = (Runtime::new().unwrap(), Runtime::new().unwrap());
    for rt in [&first, &second, &first] {
      rt.block_on(async {
        sleep(SHORT).await;
        spawn(sleep(SHORT)).await.unwrap();
      });
      assert_eq!(rt.block_on(rt.spawn(async { sleep(SHORT).await; 3 })).unwrap(), 3);
    }
    drop(second);
    first.block_on(async { spawn(sleep(SHORT)).await.unwrap() });
    drop(first);
  });
}

#[test]
fn runtimes_may_be_dropped_in_any_order() {
  run(|| {
    let (first, second) = (Runtime::new().unwrap(), Runtime::new().unwrap());
    drop(first.spawn(sleep(Duration::from_secs(100))));
    first.block_on(async { yield_now().await; yield_now().await });
    drop(first);
    second.block_on(sleep(SHORT));
  });
}

/// What a guard entered stays usable, though nothing runs it.
#[test]
fn a_guard_outlives_its_runtime() {
  let rt = Runtime::new().unwrap();
  let handle = rt.handle().clone();
  let guard = handle.enter();
  drop(rt);
  let mut cx = Context::from_waker(Waker::noop());
  let mut timer = pin!(sleep(Duration::from_secs(100)));
  assert!(timer.as_mut().poll(&mut cx).is_pending());
  let _socket = TcpListener::from_std(std::net::TcpListener::bind("127.0.0.1:0").unwrap()).unwrap();
  drop(guard);
  assert!(ExecutorHandle::try_current().is_err());
}

#[test]
fn guards_in_the_wrong_order_panic_and_nothing_dangles() {
  let (first, second) = (Runtime::new().unwrap(), Runtime::new().unwrap());
  let (first_handle, second_handle) = (first.handle().clone(), second.handle().clone());
  let guard = first_handle.enter();
  let inner = second_handle.enter();
  assert!(catch_unwind(AssertUnwindSafe(|| drop(guard))).is_err());
  drop((first, second, inner));
  // The first reactor is the current one again, and leaked.
  let mut cx = Context::from_waker(Waker::noop());
  assert!(pin!(sleep(Duration::from_secs(100))).poll(&mut cx).is_pending());
  let rt = Runtime::new().unwrap();
  rt.block_on(async { spawn(sleep(SHORT)).await.unwrap() });
}

#[test]
fn a_nested_runtime_gives_the_outer_one_back() {
  run(|| {
    let outer = Runtime::new().unwrap();
    outer.block_on(async {
      spawn(async {
        Runtime::new().unwrap().block_on(async { spawn(sleep(SHORT)).await.unwrap() });
        sleep(SHORT).await;
        spawn(sleep(SHORT)).await.unwrap();
      }).await.unwrap();
    });
  });
}

#[test]
fn there_is_no_runtime_outside_block_on() {
  let rt = Runtime::new().unwrap();
  assert!(ExecutorHandle::try_current().unwrap_err().is_missing_context());
  assert!(catch_unwind(|| drop(spawn(async {}))).is_err());
  let guard = rt.enter();
  let task = spawn(async { 3 });
  let timer = async { sleep(SHORT).await };
  drop(guard);
  assert!(ExecutorHandle::try_current().is_err());
  rt.block_on(async { timer.await; assert_eq!(task.await.unwrap(), 3) });
}

/// Sockets register when they are made, so `enter` must be enough for that.
#[test]
fn enter_is_enough_to_make_sockets() {
  run(|| {
    let rt = Runtime::new().unwrap();
    let guard = rt.handle().enter();
    let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let listener = TcpListener::from_std(listener).unwrap();
    drop(guard);
    rt.block_on(async {
      let addr = listener.local_addr().unwrap();
      let client = spawn(async move { TcpStream::connect(addr).await.unwrap() });
      listener.accept().await.unwrap();
      client.await.unwrap();
    });
  });
}

#[test]
fn blocking_closures_know_their_runtime() {
  run(|| {
    let rt = Runtime::new().unwrap();
    rt.block_on(async {
      let on_runtime = std::thread::current().id();
      let spawned = spawn_blocking(|| {
        let handle = ExecutorHandle::current();
        // The blocking thread has the timer, the runtime's thread the task.
        handle.block_on(async {
          sleep(SHORT).await;
          spawn(async { sleep(SHORT).await; std::thread::current().id() }).await.unwrap()
        })
      });
      assert_eq!(spawned.await.unwrap(), on_runtime);
    });
  });
}

#[test]
fn a_handle_can_block_inside_a_task() {
  run(|| {
    let rt = Runtime::new().unwrap();
    rt.block_on(async {
      let task = spawn(async {
        let inner = ExecutorHandle::current().block_on(async {
          sleep(SHORT).await;
          spawn(async { 3 })
        });
        sleep(SHORT).await;
        inner.await.unwrap()
      });
      assert_eq!(task.await.unwrap(), 3);
    });
  });
}

#[test]
fn a_runtime_refuses_to_run_inside_its_own_task() {
  run(|| {
    let rt = std::rc::Rc::new(Runtime::new().unwrap());
    thread_local!(static RT: std::cell::RefCell<Option<std::rc::Rc<Runtime>>> = const { std::cell::RefCell::new(None) });
    RT.set(Some(rt.clone()));
    let nested = rt.spawn(async {
      let rt = RT.take().unwrap();
      catch_unwind(AssertUnwindSafe(|| rt.block_on(sleep(SHORT)))).is_err()
    });
    assert!(rt.block_on(nested).unwrap());
  });
}

/// `spawn` on a runtime that is gone drops the future.
#[test]
fn a_refused_future_may_enter_a_runtime() {
  struct Enters(ExecutorHandle, mpsc::Sender<bool>);
  impl Drop for Enters {
    fn drop(&mut self) {
      let result = catch_unwind(AssertUnwindSafe(|| drop(self.0.enter())));
      self.1.send(result.is_ok()).unwrap();
    }
  }
  let handle = Runtime::new().unwrap().handle().clone();
  let (tx, rx) = mpsc::channel();
  let enters = Enters(handle.clone(), tx);
  let _guard = handle.enter();
  drop(spawn(async move { drop(enters) }));
  assert!(rx.recv().unwrap());
}

/// Destructors run while the runtime is dropped, and may spawn.
#[test]
fn a_destructor_may_spawn_at_shutdown() {
  struct Spawns(mpsc::Sender<bool>);
  impl Drop for Spawns {
    fn drop(&mut self) {
      let result = catch_unwind(|| drop(spawn(async {})));
      self.0.send(result.is_ok()).unwrap();
    }
  }
  let (tx, rx) = mpsc::channel();
  let rt = Runtime::new().unwrap();
  let spawns = Spawns(tx);
  drop(rt.spawn(async move { let _spawns = spawns; std::future::pending::<()>().await }));
  rt.block_on(async { yield_now().await; yield_now().await });
  drop(rt);
  assert!(rx.recv().unwrap());
}
