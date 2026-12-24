//! `spawn_local` keeps a task on its thread.

use lion::runtime::{Builder, MultiRuntime};
use lion::task::{spawn_local, LocalSet};
use std::thread::{self, ThreadId};

async fn thread_id() -> ThreadId {
  lion::task::yield_now().await;
  thread::current().id()
}

async fn local_ids() -> [ThreadId; 3] {
  let set = LocalSet::new();
  let set = &set;
  let tasks = [spawn_local(thread_id()), set.spawn_local(thread_id()), spawn_local(async { spawn_local(thread_id()).await.unwrap() })];
  set.run_until(async move {
    let [a, b, c] = tasks;
    [a.await.unwrap(), b.await.unwrap(), c.await.unwrap()]
  }).await
}

#[test]
fn local_tasks_run_on_the_thread_of_block_on() {
  let here = [thread::current().id(); 3];
  assert_eq!(Builder::new_current_thread().build().unwrap().block_on(local_ids()), here);
  for n in 1..4 {
    assert_eq!(MultiRuntime::new(n).unwrap().block_on(local_ids()), here);
  }
}

#[test]
fn a_task_of_a_runtime_of_one_thread_may_spawn_local_ones() {
  let rt = Builder::new_current_thread().build().unwrap();
  assert_eq!(rt.block_on(rt.handle().spawn(local_ids())).unwrap(), [thread::current().id(); 3]);
}

#[test]
fn spawn_local_on_a_worker_panics() {
  let rt = MultiRuntime::new(2).unwrap();
  let calls: [fn(); 2] = [|| drop(spawn_local(async {})), || drop(LocalSet::new().spawn_local(async {}))];
  // The first of two is the caller's.
  for call in calls {
    let mut tasks: Vec<_> = (0..2).map(|_| rt.handle().spawn(async move { call() })).collect();
    let error = rt.block_on(tasks.pop().unwrap()).unwrap_err();
    let message = *error.into_panic().downcast::<&str>().unwrap();
    assert!(message.contains("`spawn_local` on a worker"), "{message}");
  }
}
