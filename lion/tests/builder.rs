//! Which threads `runtime::Builder` starts, and where the tasks of the handles run.

use lion::runtime::{Builder, MultiRuntime, RuntimeInstance};
use lion::spawn;
use lion::RuntimeBuilder;
use std::collections::HashSet;
use std::sync::mpsc;
use std::thread::{self, ThreadId};
use std::time::Duration;

/// Tasks stay where they are given.
fn that_never_steals(n: usize) -> MultiRuntime {
  MultiRuntime::with_workers(n, RuntimeBuilder::new().never_steal()).unwrap()
}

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
fn worker_threads_does_not_count_the_caller() {
  for n in 1..4 {
    let RuntimeInstance::Multi(rt) = Builder::new_multi_thread().worker_threads(n).never_steal().build().unwrap() else {
      panic!("one thread only");
    };
    let threads = rt.block_on(async {
      let mut threads = HashSet::new();
      for task in (0..2 * n).map(|_| rt.handle().spawn(thread_id())).collect::<Vec<_>>() {
        threads.insert(task.await.unwrap());
      }
      threads
    });
    assert!(threads.len() == n && !threads.contains(&thread::current().id()), "{n}: {threads:?}");
  }
}

#[test]
#[should_panic(expected = "Worker threads cannot be set to 0")]
fn no_worker_threads() {
  Builder::new_multi_thread().worker_threads(0);
}

/// The tasks need a sleep, a channel and a turn after a pause.
#[test]
fn tasks_go_on_outside_of_block_on() {
  let rt = MultiRuntime::new(2).unwrap();
  let (tx, rx) = mpsc::channel();
  let (go_on, may_go_on) = lion::sync::oneshot::channel();
  // Spawned with the handle, by a task, and in `block_on`.
  let tx1 = tx.clone();
  drop(rt.handle().spawn(async move {
    lion::time::sleep(Duration::from_millis(20)).await;
    lion::spawn(async move { tx1.send(thread_id().await).unwrap() }).await.unwrap();
  }));
  rt.block_on(async {
    drop(lion::spawn(async move {
      may_go_on.await.unwrap();
      lion::task::yield_now().await;
      tx.send(thread_id().await).unwrap();
    }));
  });
  assert!(rx.recv_timeout(Duration::from_secs(5)).unwrap() != thread::current().id());
  go_on.send(()).unwrap();
  assert!(rx.recv_timeout(Duration::from_secs(5)).unwrap() != thread::current().id());
}

#[test]
fn spawn_in_block_on_goes_to_the_workers_in_turn() {
  let rt = that_never_steals(2);
  let ids = rt.block_on(async { [spawn(thread_id()).await, spawn(thread_id()).await, spawn(thread_id()).await].map(Result::unwrap) });
  assert!(ids[0] != ids[1] && ids[0] == ids[2] && !ids.contains(&thread::current().id()));
}

/// In a task, `lion::spawn` gives the new one to its worker.
#[test]
fn spawn_in_a_task_stays_on_its_worker() {
  let rt = that_never_steals(3);
  let ids = rt.block_on(rt.handle().spawn(async { (thread_id().await, spawn(thread_id()).await.unwrap()) })).unwrap();
  assert_eq!(ids.0, ids.1);
}

#[test]
fn tasks_are_cancelled_when_the_runtime_is_dropped() {
  let rt = MultiRuntime::new(2).unwrap();
  let handle = rt.handle().clone();
  let (tx, rx) = mpsc::channel();
  let waits: Vec<_> = (0..4).map(|_| handle.spawn(std::future::pending::<()>())).collect();
  let polled: Vec<_> = (0..2).map(|_| {
    let tx = tx.clone();
    handle.spawn(async move {
      tx.send(()).unwrap();
      thread::sleep(Duration::from_millis(50));
      5
    })
  }).collect();
  for _ in 0..2 { rx.recv_timeout(Duration::from_secs(5)).unwrap(); }
  drop(rt);
  let late = handle.spawn(async {});
  Builder::new_current_thread().build().unwrap().block_on(async {
    // The poll that was under way ended.
    for task in polled { assert_eq!(task.await.unwrap(), 5); }
    for task in waits.into_iter().chain([late]) { assert!(task.await.unwrap_err().is_cancelled()); }
  });
}
