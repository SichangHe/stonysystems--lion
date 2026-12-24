//! Threads that call `block_on` of a runtime of several threads, and where it may not be called or dropped.

use lion::runtime::{Builder, MultiRuntime};
use lion::spawn;
use lion::task::{block_in_place, spawn_blocking, yield_now, LocalSet};
use lion::time::{sleep, timeout};
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::sync::{mpsc, Arc, Barrier};
use std::thread;
use std::time::{Duration, Instant};

const SHORT: Duration = Duration::from_millis(5);
const N_ROUNDS: i32 = if cfg!(miri) { 3 } else { 100 };
const BOUND: Duration = Duration::from_secs(5);

fn runtime(n: usize) -> Arc<MultiRuntime> {
  Arc::new(MultiRuntime::new(n).unwrap())
}

fn message(panic: Box<dyn std::any::Any + Send>) -> String {
  panic.downcast_ref::<String>().cloned().unwrap_or_else(|| panic.downcast_ref::<&str>().unwrap().to_string())
}

/// Waits for a timer, a task, and another thread.
async fn use_all() {
  sleep(SHORT).await;
  assert_eq!(spawn(async { sleep(SHORT).await; 3 }).await.unwrap(), 3);
  spawn_blocking(|| ()).await.unwrap();
}

#[test]
fn several_threads_call_block_on_at_once() {
  let rt = runtime(2);
  let all_inside = Arc::new(Barrier::new(4));
  let threads: Vec<_> = (0..4).map(|_| {
    let (rt, all_inside) = (rt.clone(), all_inside.clone());
    thread::spawn(move || for _ in 0..3 {
      rt.block_on(async { all_inside.wait(); use_all().await });
    })
  }).collect();
  threads.into_iter().for_each(|thread| thread.join().unwrap());
}

/// One wakes the other.
#[test]
fn two_calls_of_block_on_talk() {
  let rt = runtime(1);
  let ((to, mut from), (back, mut answer)) = (lion::sync::mpsc::channel(1), lion::sync::mpsc::channel(1));
  let rt2 = rt.clone();
  let other = thread::spawn(move || rt2.block_on(async { for _ in 0..N_ROUNDS { back.send(from.recv().await.unwrap() + 1).await.unwrap(); } }));
  rt.block_on(async { for i in 0..N_ROUNDS { to.send(i).await.unwrap(); assert_eq!(timeout(BOUND, answer.recv()).await.unwrap(), Some(i + 1)); } });
  other.join().unwrap();
}

#[test]
fn one_thread_uses_two_runtimes() {
  let (first, second) = (runtime(1), runtime(1));
  let id = || async { thread::current().id() };
  let of = |rt: &MultiRuntime| rt.block_on(async { use_all().await; spawn(id()).await.unwrap() });
  let (a, b) = (of(&first), of(&second));
  assert!(a != b && a == of(&first));
  drop(first);
  assert_eq!(b, of(&second));
}

#[test]
fn block_on_inside_another_one_panics() {
  let (rt, other) = (runtime(2), runtime(1));
  let inside = |rt: Arc<MultiRuntime>| move || message(catch_unwind(AssertUnwindSafe(|| rt.block_on(async {}))).unwrap_err());
  let says = |message: String| assert!(message.contains("inside another one or in a task"), "{message}");
  for inner in [&rt, &other] {
    let (first, second) = (inside(inner.clone()), inside(inner.clone()));
    says(rt.block_on(async move { first() }));
    says(rt.block_on(rt.handle().spawn(async move { second() })).unwrap());
    let one = Builder::new_current_thread().build().unwrap();
    says(one.block_on(async { inside(inner.clone())() }));
    rt.block_on(use_all());
  }
}

#[test]
fn block_on_in_block_in_place_works() {
  let rt = runtime(2);
  let rt2 = rt.clone();
  rt.block_on(async { block_in_place(|| rt2.block_on(sleep(SHORT))) });
  let rt2 = rt.clone();
  rt.block_on(rt.handle().spawn(async move { block_in_place(|| rt2.block_on(sleep(SHORT))) })).unwrap();
}

#[test]
fn a_panic_in_block_on_leaves_the_runtime_whole() {
  let rt = runtime(2);
  let (tx, rx) = mpsc::channel();
  let panic = catch_unwind(AssertUnwindSafe(|| rt.block_on(async {
    drop(spawn(async move { sleep(SHORT).await; tx.send(5).unwrap() }));
    yield_now().await;
    panic!("mine")
  })));
  assert_eq!(message(panic.unwrap_err()), "mine");
  assert_eq!(rx.recv_timeout(BOUND).unwrap(), 5);
  rt.block_on(use_all());
}

/// There, its worker could wait for itself.
#[test]
fn dropping_the_runtime_inside_block_on_panics() {
  let outer = runtime(2);
  let drops = |rt: Arc<MultiRuntime>| move || catch_unwind(AssertUnwindSafe(|| drop(rt))).map_err(message).unwrap_err();
  let says = |message: String| assert!(message.contains("dropped inside `block_on`"), "{message}");
  let first = drops(runtime(2));
  says(outer.block_on(async move { first() }));
  // By a task of its own. All tasks end nevertheless.
  let own = runtime(2);
  let handle = own.handle().clone();
  let waits = handle.spawn(std::future::pending::<()>());
  let (go_on, may_go_on) = lion::sync::oneshot::channel();
  let last = drops(own.clone());
  let task = handle.spawn(async move { may_go_on.await.unwrap(); last() });
  drop(own);
  go_on.send(()).unwrap();
  outer.block_on(async {
    says(timeout(BOUND, task).await.unwrap().unwrap());
    assert!(timeout(BOUND, waits).await.unwrap().unwrap_err().is_cancelled());
  });
}

/// The process would abort if the drop panicked as well.
#[test]
fn a_panic_may_drop_the_runtime_inside_block_on() {
  let (outer, rt) = (runtime(1), runtime(1));
  let panic = catch_unwind(AssertUnwindSafe(|| outer.block_on(async move { let _rt = rt; panic!("mine") })));
  assert_eq!(message(panic.unwrap_err()), "mine");
}

#[test]
fn the_runtime_may_be_dropped_where_a_thread_may_wait() {
  let outer = runtime(1);
  let (first, second, unused) = (runtime(2), runtime(2), runtime(2));
  outer.block_on(async move {
    block_in_place(|| drop(first));
    spawn_blocking(move || drop(second)).await.unwrap();
  });
  drop(unused);
}

#[test]
fn spawn_needs_block_on_or_a_handle() {
  thread::spawn(|| {
    let rt = runtime(1);
    rt.block_on(use_all());
    assert!(catch_unwind(|| drop(spawn(async {}))).is_err());
    rt.block_on(rt.handle().spawn(async {})).unwrap();
  }).join().unwrap();
}

#[test]
fn local_tasks_rest_until_the_next_block_on() {
  thread::spawn(|| {
    let rt = runtime(1);
    let set = LocalSet::new();
    let early = set.spawn_local(async { sleep(SHORT).await; thread::current().id() });
    rt.block_on(async {});
    assert_eq!(rt.block_on(set.run_until(async { timeout(BOUND, early).await.unwrap() })).unwrap(), thread::current().id());
    // One that is left ends with its set, one without a set with the thread.
    let left = set.spawn_local(std::future::pending::<()>());
    let free = rt.block_on(async { yield_now().await; lion::task::spawn_local(std::future::pending::<()>()) });
    [left, free]
  }).join().unwrap().map(|task| assert!(runtime(1).block_on(task).unwrap_err().is_cancelled()));
}

#[test]
fn block_on_in_a_destructor_of_the_thread() {
  struct Late(Arc<MultiRuntime>, mpsc::Sender<i32>);
  impl Drop for Late {
    fn drop(&mut self) {
      let n = self.0.block_on(async { sleep(SHORT).await; spawn(async { 4 }).await.unwrap() });
      self.1.send(n).unwrap();
    }
  }
  thread_local!(static LATE: std::cell::RefCell<Option<Late>> = const { std::cell::RefCell::new(None) });
  let rt = runtime(1);
  // Used before or after `block_on`, so that its destructor runs after or before that of the thread's executor.
  for late_first in [true, false] {
    let (tx, rx) = mpsc::channel();
    let rt = rt.clone();
    thread::spawn(move || {
      let set = |rt: &Arc<MultiRuntime>| LATE.set(Some(Late(rt.clone(), tx)));
      if late_first { set(&rt); rt.block_on(async {}); } else { rt.block_on(async {}); set(&rt); }
    }).join().unwrap();
    assert_eq!(rx.recv_timeout(BOUND).unwrap(), 4);
  }
}

/// Its thread fires them.
#[test]
fn timers_in_block_on_do_not_wait_for_the_workers() {
  let rt = runtime(1);
  let (tx, rx) = mpsc::channel();
  let busy = rt.handle().spawn(async move { rx.recv_timeout(BOUND).unwrap() });
  let start = Instant::now();
  rt.block_on(async { sleep(SHORT).await; tx.send(()).unwrap(); busy.await.unwrap() });
  assert!(start.elapsed() < BOUND);
}
