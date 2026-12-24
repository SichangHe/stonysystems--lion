//! Which threads `runtime::Builder` starts, and where the tasks of the handles run.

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
fn worker_threads_does_not_count_the_caller() {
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
    assert!(threads.len() == n && !threads.contains(&thread::current().id()), "{n}: {threads:?}");
  }
}

#[test]
#[should_panic(expected = "Worker threads cannot be set to 0")]
fn no_worker_threads() {
  Builder::new_multi_thread().worker_threads(0);
}

#[test]
fn tasks_go_on_outside_of_block_on() {
  let rt = MultiRuntime::new(2).unwrap();
  let (tx, rx) = mpsc::channel();
  for _ in 0..2 {
    let tx = tx.clone();
    drop(rt.handle().spawn(async move {
      lion::time::sleep(Duration::from_millis(5)).await;
      tx.send(thread::current().id()).unwrap()
    }));
  }
  let ids = [(); 2].map(|_| rx.recv_timeout(Duration::from_secs(5)).unwrap());
  assert!(ids[0] != ids[1] && !ids.contains(&thread::current().id()));
}
