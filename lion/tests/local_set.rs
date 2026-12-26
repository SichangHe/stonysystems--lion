//! A `LocalSet` keeps its early tasks until it runs, and ends its tasks when it is dropped.

use lion::runtime::{Builder, MultiRuntime, RuntimeInstance};
use lion::task::{block_in_place, spawn_blocking, spawn_local, yield_now, LocalSet};
use lion::time::{sleep, timeout};
use std::future::{pending, Future};
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::pin::Pin;
use std::sync::mpsc::{channel, Receiver, RecvTimeoutError::Disconnected, Sender};
use std::sync::{Arc, Mutex};
use std::task::{Context, Poll};
use std::thread;
use std::time::Duration;

const SHORT: Duration = Duration::from_millis(20);
const BOUND: Duration = Duration::from_secs(if cfg!(miri) { 200 } else { 5 });

fn one() -> RuntimeInstance {
  Builder::new_current_thread().build().unwrap()
}

fn several() -> RuntimeInstance {
  Builder::new_multi_thread().worker_threads(2).build().unwrap()
}

/// Fails instead of a hang.
fn in_time<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> T {
  let (tell, told) = channel();
  drop(thread::spawn(move || tell.send(f())));
  told.recv_timeout(BOUND).expect("panics or hangs")
}

fn message(panic: Box<dyn std::any::Any + Send>) -> String {
  panic.downcast_ref::<String>().cloned().unwrap_or_else(|| panic.downcast_ref::<&str>().unwrap().to_string())
}

#[test]
fn early_tasks_wait_for_the_first_run() {
  for of_set in [one, several] {
    // Another runtime of the thread, which does not run, lives, or comes later.
    for (before, between) in [(false, false), (true, false), (false, true)] {
      in_time(move || {
        let _other = before.then(one);
        let set = LocalSet::new();
        let order = Arc::new(Mutex::new(Vec::new()));
        let tasks: Vec<_> = (0..3).map(|i| {
          let order = order.clone();
          set.spawn_local(async move { order.lock().unwrap().push(i); sleep(SHORT / 10).await; thread::current().id() })
        }).collect();
        let _other = between.then(one);
        let rt = of_set();
        set.block_on(&rt, async { for task in tasks { assert_eq!(task.await.unwrap(), thread::current().id()); } });
        assert_eq!(*order.lock().unwrap(), [0, 1, 2]);
        // Now it has a queue. Also outside of `block_on`.
        let late = set.spawn_local(async { 5 });
        assert_eq!(rt.block_on(set.run_until(late)).unwrap(), 5);
      });
    }
  }
}

#[test]
fn an_early_task_may_be_aborted() {
  in_time(|| {
    let set = LocalSet::new();
    let task = set.spawn_local(async {});
    task.abort();
    let later = set.spawn_local(pending::<()>());
    assert!(set.block_on(&several(), async { yield_now().await; later.abort(); later.await }).unwrap_err().is_cancelled());
    assert!(set.block_on(&several(), task).unwrap_err().is_cancelled());
  });
}

fn holds(end: Sender<()>) -> impl Future<Output = ()> + Send {
  async move { let _end = end; pending().await }
}

fn is_gone(end: Receiver<()>) {
  assert_eq!(end.recv_timeout(SHORT), Err(Disconnected));
}

/// Without another `block_on`: else whoever waits for one of its channels would wait until then.
#[test]
fn dropping_the_set_drops_its_tasks() {
  for of_set in [one, several] {
    in_time(move || {
      let (rt, set) = (of_set(), LocalSet::new());
      let ends: Vec<_> = (0..4).map(|_| channel()).collect();
      let (mut starts, ends): (Vec<_>, Vec<_>) = ends.into_iter().unzip();
      let early = set.spawn_local(holds(starts.pop().unwrap()));
      let free = set.block_on(&rt, async {
        // One of a task of the set, too.
        let (a, b) = (starts.pop().unwrap(), starts.pop().unwrap());
        set.spawn_local(async move { drop(spawn_local(holds(a))) }).await.unwrap();
        let free = spawn_local(holds(b));
        yield_now().await;
        yield_now().await;
        free
      });
      // It never starts.
      let last = set.spawn_local(holds(starts.pop().unwrap()));
      drop(set);
      ends.into_iter().for_each(is_gone);
      assert!([&early, &free, &last].iter().all(|task| task.is_finished()));
      for task in [early, free, last] {
        assert!(rt.block_on(task).unwrap_err().is_cancelled());
      }
    });
  }
}

#[test]
fn a_set_that_never_ran_drops_its_tasks() {
  let (set, (start, end)) = (LocalSet::new(), channel());
  let task = set.spawn_local(holds(start));
  drop(set);
  is_gone(end);
  assert!(one().block_on(task).unwrap_err().is_cancelled());
}

/// The poll that drops it goes on to its next wait.
#[test]
fn a_task_may_drop_its_set() {
  in_time(|| {
    let rt = several();
    let set = Arc::new(LocalSet::new());
    let (start, end) = channel();
    let last = set.clone();
    let ((go_on, may_go_on), (tell, told)) = (lion::sync::oneshot::channel::<()>(), channel());
    let task = set.spawn_local(async move {
      may_go_on.await.unwrap();
      drop(last);
      tell.send(()).unwrap();
      holds(start).await
    });
    rt.block_on(set.run_until(yield_now()));
    drop(set);
    let run = async { go_on.send(()).unwrap(); timeout(BOUND, task).await.unwrap() };
    assert!(rt.block_on(run).unwrap_err().is_cancelled());
    told.try_recv().unwrap();
    is_gone(end);
  });
}

/// By the destructor of a task.
#[test]
fn a_task_that_comes_as_the_set_is_dropped_is_cancelled() {
  struct Spawns(Sender<lion::JoinHandle<()>>, Option<Sender<()>>);
  impl Drop for Spawns {
    fn drop(&mut self) { self.0.send(spawn_local(holds(self.1.take().unwrap()))).unwrap() }
  }
  let (set, (tell, told), (start, end)) = (LocalSet::new(), channel(), channel());
  let spawns = Spawns(tell, Some(start));
  let _guard = set.enter();
  drop(set.spawn_local(async move { let _spawns = spawns; pending::<()>().await }));
  drop(set);
  is_gone(end);
  let task = told.try_recv().unwrap();
  assert!(task.is_finished());
  assert!(one().block_on(task).unwrap_err().is_cancelled());
}

/// Spawns as it is dropped. The new task holds the second sender.
struct SpawnsLate(Sender<lion::JoinHandle<()>>, Option<Sender<()>>);

impl Drop for SpawnsLate {
  fn drop(&mut self) {
    self.0.send(spawn_local(holds(self.1.take().unwrap()))).unwrap()
  }
}

#[test]
fn a_task_of_a_destructor_ends_with_the_set() {
  for (is_aborted, in_block_on) in [(true, true), (false, true), (false, false)] {
    in_time(move || {
      let (rt, set, (tell, told), (start, end)) = (several(), LocalSet::new(), channel(), channel());
      let late = SpawnsLate(tell, Some(start));
      let task = set.spawn_local(async move { let _late = late; pending::<()>().await });
      set.block_on(&rt, yield_now());
      let task = if is_aborted {
        assert!(set.block_on(&rt, async { task.abort(); task.await }).unwrap_err().is_cancelled());
        drop(set);
        None
      } else {
        if in_block_on { rt.block_on(async { drop(set) }) } else { drop(set) }
        Some(task)
      };
      is_gone(end);
      for task in [Some(told.try_recv().unwrap()), task].into_iter().flatten() {
        assert!(rt.block_on(task).unwrap_err().is_cancelled());
      }
    });
  }
}

#[test]
fn a_task_of_a_future_that_panics_is_in_the_set() {
  struct Panics(#[allow(dead_code)] SpawnsLate);
  impl Future for Panics {
    type Output = ();

    fn poll(self: Pin<&mut Self>, _: &mut Context<'_>) -> Poll<()> { panic!("mine") }
  }
  let (rt, set, (tell, told), (start, end)) = (several(), LocalSet::new(), channel(), channel());
  let task = set.spawn_local(Panics(SpawnsLate(tell, Some(start))));
  assert!(set.block_on(&rt, task).unwrap_err().is_panic());
  drop(set);
  is_gone(end);
  assert!(rt.block_on(told.try_recv().unwrap()).unwrap_err().is_cancelled());
}

/// In the rest of the poll in which a task dropped its set, and under a guard that outlives the set.
#[test]
fn a_set_that_is_gone_takes_no_task() {
  in_time(|| {
    let (rt, set, (tell, told)) = (several(), Arc::new(LocalSet::new()), channel());
    let last = set.clone();
    let (go_on, may_go_on) = lion::sync::oneshot::channel::<()>();
    drop(set.spawn_local(async move { may_go_on.await.unwrap(); drop(last); tell.send(spawn_local(async {})).unwrap() }));
    rt.block_on(set.run_until(yield_now()));
    drop(set);
    rt.block_on(async { go_on.send(()).unwrap(); yield_now().await; yield_now().await });
    assert!(rt.block_on(told.try_recv().unwrap()).unwrap_err().is_cancelled());
    let set = LocalSet::new();
    let _guard = set.enter();
    drop(set);
    assert!(rt.block_on(async { spawn_local(async {}).await }).unwrap_err().is_cancelled());
  });
}

#[test]
fn an_aborted_task_drops_its_values() {
  let (rt, set, (start, end)) = (several(), LocalSet::new(), channel());
  let task = set.spawn_local(holds(start));
  set.block_on(&rt, async { yield_now().await; task.abort(); assert!(task.await.unwrap_err().is_cancelled()) });
  is_gone(end);
}

/// A second panic would end the process.
#[test]
fn a_future_that_a_worker_refuses_may_panic() {
  struct Bad;
  impl Drop for Bad {
    fn drop(&mut self) { panic!("mine") }
  }
  let rt = several();
  let spawns = async { let bad = Bad; drop(LocalSet::new().spawn_local(async move { let _bad = bad; })) };
  assert_eq!(message(rt.block_on(rt.handle().spawn(spawns)).unwrap_err().into_panic()), "mine");
}

#[test]
fn a_panic_as_the_set_drops_a_task_goes_to_its_handle() {
  struct Bad;
  impl Drop for Bad {
    fn drop(&mut self) { panic!("mine") }
  }
  let (set, (start, end)) = (LocalSet::new(), channel());
  let bad = Bad;
  let task = set.spawn_local(async move { let _bad = bad; pending::<()>().await });
  let _other = set.spawn_local(holds(start));
  drop(set);
  is_gone(end);
  assert_eq!(message(one().block_on(task).unwrap_err().into_panic()), "mine");
}

#[test]
fn a_set_stays_with_its_first_runtime() {
  in_time(|| {
    let set = LocalSet::new();
    let (rt, other) = (one(), one());
    set.block_on(&rt, async {});
    let moves = |other: &RuntimeInstance| message(catch_unwind(AssertUnwindSafe(|| set.block_on(other, async {}))).unwrap_err());
    for other in [&other, &several()] {
      assert!(moves(other).contains("ran in another runtime or on another thread"));
    }
    thread::scope(|s| assert!(s.spawn(|| moves(&several())).join().unwrap().contains("ran in another")));
    set.block_on(&rt, async {});
    // Its runtime ends, and its tasks with it.
    let task = set.spawn_local(pending::<()>());
    drop(rt);
    assert!(other.block_on(task).unwrap_err().is_cancelled());
    // One thread runs them for both of these.
    let set = LocalSet::new();
    let task = set.spawn_local(async { sleep(SHORT).await; 5 });
    set.block_on(&several(), yield_now());
    assert_eq!(set.block_on(&several(), task).unwrap(), 5);
  });
}

#[test]
fn a_worker_runs_no_set() {
  let rt = several();
  let error = rt.block_on(rt.handle().spawn(async { LocalSet::new().run_until(async {}).await })).unwrap_err();
  assert!(message(error.into_panic()).contains("on a worker"));
}

/// An inner `block_on` runs the queue of its own runtime only.
#[test]
fn spawn_local_in_an_inner_runtime_uses_that_one() {
  in_time(|| {
    let (rt, set) = (one(), LocalSet::new());
    let inner = || one().block_on(async { spawn_local(async { 5 }).await.unwrap() });
    assert_eq!(set.block_on(&rt, async { inner() }), 5);
  });
}

#[test]
fn finished_tasks_are_forgotten() {
  let (rt, set) = (one(), LocalSet::new());
  let alive = Arc::new(());
  set.block_on(&rt, async {
    for _ in 0..200 {
      let alive = alive.clone();
      set.spawn_local(async move { drop(alive) }).await.unwrap();
    }
  });
  assert!(set.n_held() < 100);
  assert_eq!(Arc::strong_count(&alive), 1);
}

/// The worker in `block_in_place` runs no task until this is over.
#[test]
fn spawn_in_block_in_place_uses_another_worker() {
  in_time(|| {
    let rt = Arc::new(MultiRuntime::new(2).unwrap());
    let rt2 = rt.clone();
    let task = rt.handle().spawn(async move {
      block_in_place(|| rt2.block_on(async {
        for _ in 0..8 {
          lion::spawn(async {}).await.unwrap();
          rt2.handle().spawn(async {}).await.unwrap();
        }
      }))
    });
    rt.block_on(task).unwrap();
  });
}

#[test]
fn a_task_may_drop_its_runtime_in_spawn_blocking() {
  in_time(|| {
    let rt = Arc::new(MultiRuntime::new(2).unwrap());
    let handle = rt.handle().clone();
    let ((go_on, may_go_on), (tell, told)) = (lion::sync::oneshot::channel::<()>(), channel());
    let last = rt.clone();
    drop(handle.spawn(async move {
      may_go_on.await.unwrap();
      drop(spawn_blocking(move || { drop(last); tell.send(()).unwrap() }));
    }));
    drop(rt);
    go_on.send(()).unwrap();
    told.recv_timeout(BOUND).unwrap();
  });
}
