//! `Handle::current` names the runtime that runs the caller, and `Handle::block_on` works on it.

use lion::io::AsyncReadExt;
use lion::net::TcpStream;
use lion::runtime::{Handle, MultiRuntime};
use lion::sync::oneshot;
use lion::task::{block_in_place, spawn_blocking, yield_now};
use lion::time::{sleep, timeout};
use lion::RuntimeBuilder;
use std::future::pending;
use std::io::{ErrorKind, Write};
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::sync::{mpsc, Arc, Barrier};
use std::thread;
use std::time::Duration;

const SHORT: Duration = Duration::from_millis(20);
const BOUND: Duration = Duration::from_secs(if cfg!(miri) { 200 } else { 5 });

fn in_time<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> T {
  let (tell, told) = mpsc::channel();
  let runs = thread::spawn(move || tell.send(f()).unwrap());
  match told.recv_timeout(BOUND) {
    Ok(result) => result,
    Err(mpsc::RecvTimeoutError::Timeout) => panic!("it hangs"),
    Err(_) => std::panic::resume_unwind(runs.join().unwrap_err()),
  }
}

/// To be called with a runtime.
fn pair() -> (TcpStream, std::net::TcpStream) {
  let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
  let ours = std::net::TcpStream::connect(listener.local_addr().unwrap()).unwrap();
  (TcpStream::from_std(ours).unwrap(), listener.accept().unwrap().0)
}

/// Reads a byte that comes only once this has to wait.
async fn waits_for_its_socket() -> u8 {
  let (mut ours, mut theirs) = pair();
  assert!(timeout(SHORT, ours.read_u8()).await.is_err());
  theirs.write_all(b"x").unwrap();
  ours.read_u8().await.unwrap()
}

async fn waits_for_its_tasks() -> u8 {
  let first = lion::spawn(async { yield_now().await; lion::spawn(async { sleep(SHORT).await; 3 }).await.unwrap() });
  let second = Handle::current().spawn(async { 4 });
  first.await.unwrap() + second.await.unwrap()
}

/// Nobody is left to run what the closures wait for.
#[test]
fn all_workers_may_wait_in_block_in_place() {
  for n_workers in [1, 2] {
    in_time(move || {
      let rt = MultiRuntime::new(n_workers).unwrap();
      let all_wait = Arc::new(Barrier::new(n_workers));
      for _ in 0..3 {
        let tasks: Vec<_> = (0..n_workers).map(|_| {
          let all_wait = all_wait.clone();
          rt.handle().spawn(async move {
            // The handle may also come from outside of the closure.
            let handle = Handle::current();
            block_in_place(|| {
              all_wait.wait();
              let n = Handle::current().block_on(waits_for_its_tasks());
              all_wait.wait();
              n + handle.block_on(waits_for_its_socket())
            })
          })
        }).collect();
        rt.block_on(async { for task in tasks { assert_eq!(task.await.unwrap(), 7 + b'x') } });
      }
    });
  }
}

/// The closure waits for its task, and that one for a socket that is made outside of the closure. If the socket needs the worker that
/// waits for the closure, there is an error, no hang. `is_registered`: that worker has the socket already. `is_sent`: a byte comes, at any
/// time. Else none comes before the closure ends, so that the task has to wait also if it runs late.
fn a_task_of_the_closure_reads_from_outside(n_workers: usize, is_registered: bool, is_sent: bool) -> std::io::Result<u8> {
  in_time(move || {
    // Else another worker may steal the task between its first wait and the closure. Then the socket needs no worker that waits.
    let builder = if is_registered { RuntimeBuilder::new().never_steal() } else { RuntimeBuilder::new() };
    let rt = MultiRuntime::with_workers(n_workers, builder).unwrap();
    rt.block_on(rt.handle().spawn(async move {
      let (mut ours, mut theirs) = pair();
      if is_registered {
        assert!(timeout(SHORT, ours.read_u8()).await.is_err());
      }
      let sends = thread::spawn(move || {
        if is_sent {
          thread::sleep(SHORT * 5);
          theirs.write_all(b"x").unwrap();
        }
        theirs
      });
      let read = block_in_place(|| Handle::current().block_on(async { lion::spawn(async move { ours.read_u8().await }).await.unwrap() }));
      drop(sends.join().unwrap());
      read
    })).unwrap()
  })
}

#[test]
fn a_new_socket_goes_to_a_worker_that_does_not_wait_for_its_task() {
  assert_eq!(a_task_of_the_closure_reads_from_outside(1, false, false).unwrap_err().kind(), ErrorKind::Unsupported);
  for _ in 0..4 {
    assert_eq!(a_task_of_the_closure_reads_from_outside(2, false, true).unwrap(), b'x');
  }
}

#[test]
fn a_socket_of_the_worker_that_waits_gives_an_error_in_the_task_too() {
  for n_workers in [1, 2] {
    assert_eq!(a_task_of_the_closure_reads_from_outside(n_workers, true, false).unwrap_err().kind(), ErrorKind::Unsupported);
  }
}

/// As above, but the closure spawns by itself, or with the handle from outside in the inner `block_on`.
#[test]
fn what_the_closure_spawns_runs_while_all_workers_wait() {
  for n_workers in [1, 2] {
    in_time(move || {
      let rt = MultiRuntime::new(n_workers).unwrap();
      let all_wait = Arc::new(Barrier::new(n_workers));
      let spawns: [fn(Handle) -> u8; 4] = [
        |handle| { let task = handle.spawn(waits_for_its_tasks()); handle.block_on(task).unwrap() },
        |handle| { let task = lion::spawn(waits_for_its_tasks()); handle.block_on(task).unwrap() },
        |handle| handle.block_on(async { handle.spawn(waits_for_its_tasks()).await.unwrap() }),
        |handle| {
          let (tell, told) = mpsc::channel();
          handle.spawn(async move { tell.send(waits_for_its_tasks().await).unwrap() });
          told.recv().unwrap()
        },
      ];
      for spawns in spawns {
        let tasks: Vec<_> = (0..n_workers).map(|_| {
          let all_wait = all_wait.clone();
          rt.handle().spawn(async move {
            let handle = Handle::current();
            block_in_place(|| {
              all_wait.wait();
              let n = spawns(handle);
              all_wait.wait();
              n
            })
          })
        }).collect();
        rt.block_on(async { for task in tasks { assert_eq!(task.await.unwrap(), 7) } });
      }
    });
  }
}

/// Neither a hang nor a panic, also inside `block_on`.
#[test]
fn what_the_closure_spawns_after_the_runtimes_end_is_cancelled() {
  in_time(|| {
    let rt = MultiRuntime::new(1).unwrap();
    let (tell, told) = mpsc::channel();
    let (tell_start, starts) = mpsc::channel();
    drop(rt.handle().spawn(async move {
      let handle = Handle::current();
      block_in_place(|| {
        let ends = handle.spawn(pending::<()>());
        tell_start.send(()).unwrap();
        while !ends.is_finished() { thread::sleep(Duration::from_millis(1)) }
        let late = handle.spawn(async {});
        tell.send(handle.block_on(late).unwrap_err().is_cancelled()).unwrap();
        tell.send(handle.block_on(async { handle.spawn(async {}).await.unwrap_err().is_cancelled() })).unwrap();
      })
    }));
    starts.recv().unwrap();
    drop(rt);
    assert_eq!(told.iter().collect::<Vec<_>>(), [true, true]);
  });
}

#[test]
fn spawn_works_in_spawn_blocking() {
  in_time(|| {
    let id = || async { yield_now().await; thread::current().id() };
    let rt = MultiRuntime::new(1).unwrap();
    let worker = rt.block_on(rt.handle().spawn(id())).unwrap();
    let starts = move || {
      // As `Handle::current`, it does not mean this one.
      let _own = lion::Runtime::new().unwrap();
      lion::spawn(id())
    };
    assert_eq!(rt.block_on(async { spawn_blocking(starts).await.unwrap().await.unwrap() }), worker);
    let one = lion::Runtime::new().unwrap();
    assert_eq!(one.block_on(async { spawn_blocking(starts).await.unwrap().await.unwrap() }), thread::current().id());
  });
}

#[test]
fn a_closure_in_the_closure_may_do_the_same() {
  in_time(|| {
    let rt = MultiRuntime::new(1).unwrap();
    let inner = || Handle::current().block_on(waits_for_its_tasks());
    let outer = move || Handle::current().block_on(async move { lion::spawn(async move { block_in_place(inner) }).await.unwrap() });
    // Of the first worker, which waits for both closures.
    let first = rt.handle().clone();
    let inner_of_first = move || first.executor_handle().block_on(waits_for_its_tasks());
    let outer_of_first = || Handle::current().block_on(async move { lion::spawn(async move { block_in_place(inner_of_first) }).await.unwrap() });
    assert_eq!(rt.block_on(rt.handle().spawn(async move { block_in_place(outer_of_first) })).unwrap(), 7);
    assert_eq!(rt.block_on(rt.handle().spawn(async move { block_in_place(outer) })).unwrap(), 7);
    assert_eq!(rt.block_on(async { block_in_place(outer) }), 7);
  });
}

/// A task that a call has left waits in `block_in_place`, and calls in turn. The thread that waits for this must not get its tasks.
#[test]
fn a_call_gets_no_stand_in_that_waits_for_it() {
  in_time(|| {
    let rt = MultiRuntime::new(1).unwrap();
    let first = rt.handle().executor_handle().clone();
    let (go_on, may_go_on) = mpsc::channel();
    let (tell_start, starts) = mpsc::channel();
    let left = rt.block_on(rt.handle().spawn(async move {
      block_in_place(move || {
        let first2 = first.clone();
        first.block_on(async move {
          let left = lion::spawn(async move {
            block_in_place(move || {
              tell_start.send(()).unwrap();
              may_go_on.recv().unwrap();
              first2.block_on(waits_for_its_tasks())
            })
          });
          // So that it copies who waits during this call.
          starts.recv().unwrap();
          left
        })
      })
    })).unwrap();
    go_on.send(()).unwrap();
    assert_eq!(rt.block_on(left).unwrap(), 7);
  });
}

/// Tasks and sockets, but only until the runtime ends.
#[test]
fn what_starts_in_block_on_lives_on() {
  for in_place in [true, false] {
    in_time(move || {
      let rt = MultiRuntime::new(1).unwrap();
      let starts = || Handle::current().block_on(async {
        let (go_on, may_go_on) = oneshot::channel::<()>();
        let (mut ours, theirs) = pair();
        assert!(timeout(SHORT, ours.read_u8()).await.is_err());
        (go_on, lion::spawn(async { may_go_on.await.unwrap(); sleep(SHORT).await; 5 }), lion::spawn(pending::<()>()), ours, theirs)
      });
      let task = rt.handle().spawn(async move { if in_place { block_in_place(starts) } else { spawn_blocking(starts).await.unwrap() } });
      let (go_on, task, waits, mut ours, mut theirs) = rt.block_on(task).unwrap();
      go_on.send(()).unwrap();
      assert_eq!(rt.block_on(task).unwrap(), 5);
      theirs.write_all(b"x").unwrap();
      assert_eq!(rt.block_on(ours.read_u8()).unwrap(), b'x');
      // Does not keep the runtime.
      let _handle = rt.block_on(async { Handle::current() });
      drop(rt);
      assert!(lion::Runtime::new().unwrap().block_on(waits).unwrap_err().is_cancelled());
    });
  }
}

/// The runtime cannot wait for its threads there, but its tasks end.
#[test]
fn a_runtime_dropped_inside_block_on_ends_those_tasks_too() {
  in_time(|| {
    let rt = MultiRuntime::new(1).unwrap();
    let starts = || Handle::current().block_on(async { lion::spawn(pending::<()>()) });
    let waits = rt.block_on(rt.handle().spawn(async move { block_in_place(starts) })).unwrap();
    lion::Runtime::new().unwrap().block_on(async {
      assert!(catch_unwind(AssertUnwindSafe(|| drop(rt))).is_err());
      assert!(waits.await.unwrap_err().is_cancelled());
    });
  });
}

/// It ends when the closure is done, and with it what that has started.
#[test]
fn a_runtime_may_end_during_block_in_place() {
  in_time(|| {
    let rt = MultiRuntime::new(1).unwrap();
    let (tell, told) = mpsc::channel();
    drop(rt.handle().spawn(async move {
      block_in_place(|| Handle::current().block_on(async {
        tell.send(lion::spawn(pending::<()>())).unwrap();
        sleep(SHORT * 5).await;
      }))
    }));
    let waits = told.recv().unwrap();
    let _handle = rt.block_on(async { Handle::current() });
    drop(rt);
    assert!(lion::Runtime::new().unwrap().block_on(waits).unwrap_err().is_cancelled());
  });
}

#[test]
fn spawn_blocking_works_for_the_runtime() {
  in_time(|| {
    let rt = MultiRuntime::new(1).unwrap();
    let worker = rt.block_on(rt.handle().spawn(async { thread::current().id() })).unwrap();
    let runs_at = || Handle::current().block_on(async { lion::spawn(async { yield_now().await; thread::current().id() }).await.unwrap() });
    assert_eq!(rt.block_on(async { spawn_blocking(runs_at).await.unwrap() }), worker);
    // One thread: it runs the task while it is in `block_on`.
    let one = lion::Runtime::new().unwrap();
    assert_eq!(one.block_on(async { spawn_blocking(runs_at).await.unwrap() }), thread::current().id());
    let (go_on, may_go_on) = oneshot::channel::<()>();
    let starts = || Handle::current().block_on(async { lion::spawn(async { may_go_on.await.unwrap(); 5 }) });
    let task = one.block_on(async { spawn_blocking(starts).await.unwrap() });
    go_on.send(()).unwrap();
    assert_eq!(one.block_on(task).unwrap(), 5);
  });
}

#[test]
fn a_thread_without_a_runtime_has_no_current_one() {
  let message = |panic: Box<dyn std::any::Any + Send>| *panic.downcast::<String>().unwrap();
  // Built, but not entered.
  let one = lion::Runtime::new().unwrap();
  let has_none = || assert!(Handle::try_current().unwrap_err().to_string().contains("no Lion runtime"));
  has_none();
  assert!(message(catch_unwind(Handle::current).map(drop).unwrap_err()).contains("no Lion runtime"));
  let rt = MultiRuntime::new(1).unwrap();
  rt.block_on(async {
    let handle = Handle::current();
    let other = thread::spawn(move || {
      assert!(Handle::try_current().is_err());
      handle.block_on(waits_for_its_tasks())
    });
    assert_eq!(spawn_blocking(|| other.join().unwrap()).await.unwrap(), 7);
  });
  has_none();
  // The threads that run closures are used again.
  one.block_on(async { for _ in 0..10 { spawn_blocking(|| drop(Handle::current())).await.unwrap() } });
  for _ in 0..10 {
    one.block_on(spawn_blocking(|| assert!(Handle::try_current().is_err() && catch_unwind(|| lion::spawn(async {})).is_err()))).unwrap();
  }
}

#[test]
fn block_on_in_a_task_panics() {
  let tries = || catch_unwind(|| Handle::current().block_on(async {})).unwrap_err();
  let says = |panic: Box<dyn std::any::Any + Send>| assert!(panic.downcast_ref::<&str>().unwrap().contains("inside another one"));
  let rt = MultiRuntime::new(1).unwrap();
  says(rt.block_on(async { tries() }));
  says(rt.block_on(rt.handle().spawn(async move { tries() })).unwrap());
  let one = lion::Runtime::new().unwrap();
  says(one.block_on(async { tries() }));
  says(one.block_on(async move { lion::spawn(async move { tries() }).await.unwrap() }));
}
