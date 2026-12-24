//! Which threads `runtime::Builder` and the macros start, and where the tasks of the handles run.

use lion::runtime::{Builder, MultiRuntime, RuntimeInstance};
use std::collections::HashSet;
use std::sync::mpsc;
use std::thread::{self, ThreadId};
use std::time::Duration;

async fn thread_id() -> ThreadId {
  thread::current().id()
}

#[test]
fn worker_threads_does_not_make_one_thread_several() {
  let rt = Builder::new_current_thread().worker_threads(3).build().unwrap();
  assert!(matches!(rt, RuntimeInstance::Single(_)));
  assert_eq!(rt.block_on(async { rt.handle().spawn(thread_id()).await.unwrap() }), thread::current().id());
}

#[test]
fn worker_threads_counts_the_caller() {
  for n in 1..4 {
    let RuntimeInstance::Multi(rt) = Builder::new_multi_thread().worker_threads(n).build().unwrap() else {
      panic!("one thread only");
    };
    let threads = rt.block_on(async {
      let mut threads = HashSet::new();
      for task in (0..2 * n).map(|_| rt.handle().spawn(thread_id())).collect::<Vec<_>>() {
        threads.insert(task.await.unwrap());
      }
      threads
    });
    assert!(threads.len() == n && threads.contains(&thread::current().id()), "{n}: {threads:?}");
  }
}

#[test]
#[should_panic(expected = "Worker threads cannot be set to 0")]
fn no_worker_threads() {
  Builder::new_multi_thread().worker_threads(0);
}

#[lion::test(flavor = "multi_thread", worker_threads = 2)]
async fn a_test_may_use_several_threads() {
  assert_eq!(lion::spawn(thread_id()).await.unwrap(), thread::current().id());
}

/// The known problem that `MultiRuntime` describes. Whoever repairs it changes this test.
#[test]
fn tasks_of_the_caller_stand_still_outside_of_block_on() {
  let rt = MultiRuntime::new(2).unwrap();
  let (tx, rx) = mpsc::channel();
  let mut tasks: Vec<_> = (0..2).map(|_| {
    let tx = tx.clone();
    rt.handle().spawn(async move { tx.send(thread::current().id()).unwrap() })
  }).collect();
  // The first is the caller's.
  assert_ne!(rx.recv_timeout(Duration::from_secs(5)).unwrap(), thread::current().id());
  assert!(rx.recv_timeout(Duration::from_millis(50)).is_err());
  rt.block_on(tasks.remove(0)).unwrap();
  assert_eq!(rx.recv_timeout(Duration::from_secs(5)).unwrap(), thread::current().id());
  let waits = rt.handle().spawn(async {});
  drop(rt);
  assert!(Builder::new_current_thread().build().unwrap().block_on(waits).unwrap_err().is_cancelled());
}
