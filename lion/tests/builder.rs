//! What `runtime::Builder` sets, and `RuntimeMetrics`.

use lion::runtime::{Builder, Runtime};
use lion::task::spawn_blocking;
use lion::time::{sleep, Duration};
use std::collections::HashSet;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::sync::{Arc, Barrier, Mutex};

fn thread_name() -> String {
  std::thread::current().name().unwrap_or_default().to_owned()
}

#[test]
fn threads_have_their_name() {
  let rt = Builder::new_multi_thread().worker_threads(2).thread_name("mine").build().unwrap();
  let names = rt.block_on(async {
    let mut names = vec![spawn_blocking(thread_name).await.unwrap()];
    for _ in 0..4 {
      names.push(rt.spawn(async { thread_name() }).await.unwrap());
    }
    names
  });
  assert_eq!(names, ["mine"; 5]);
}

#[test]
fn the_name_function_is_called_for_each_thread() {
  let n = AtomicUsize::new(0);
  let rt = Builder::new_current_thread().thread_name_fn(move || format!("t{}", n.fetch_add(1, Relaxed))).build().unwrap();
  let both = Arc::new(Barrier::new(2));
  let names: HashSet<_> = rt.block_on(async {
    let tasks = [0, 1].map(|_| {
      let both = both.clone();
      spawn_blocking(move || {
        both.wait();
        thread_name()
      })
    });
    let mut names = HashSet::new();
    for task in tasks {
      names.insert(task.await.unwrap());
    }
    names
  });
  assert_eq!(names, HashSet::from(["t0".to_owned(), "t1".to_owned()]));
}

#[test]
fn hooks_run_on_each_thread() {
  let log = Arc::new(Mutex::new(vec![]));
  let note = |what: &'static str| {
    let log = log.clone();
    move || log.lock().unwrap().push((std::thread::current().id(), what))
  };
  let rt = Builder::new_multi_thread()
    .worker_threads(2)
    .on_thread_start(note("start"))
    .on_thread_stop(note("stop"))
    .thread_keep_alive(Duration::from_secs(3600))
    .build()
    .unwrap();
  let blocking = rt.block_on(async { spawn_blocking(|| std::thread::current().id()).await.unwrap() });
  drop(rt);
  let has = |log: &[_], what| log.contains(&(blocking, what));
  assert!(has(&log.lock().unwrap(), "start"));
  // The other ends soon after the runtime, not only after the hour.
  while !has(&log.lock().unwrap(), "stop") {
    std::thread::sleep(Duration::from_millis(1));
  }
  assert_eq!(log.lock().unwrap().len(), 6);
}

#[test]
fn no_more_blocking_threads_than_asked() {
  let rt = Builder::new_current_thread().max_blocking_threads(2).build().unwrap();
  let (n_now, n_most) = (Arc::new(AtomicUsize::new(0)), Arc::new(AtomicUsize::new(0)));
  rt.block_on(async {
    let tasks: Vec<_> = (0..10).map(|_| {
      let (n_now, n_most) = (n_now.clone(), n_most.clone());
      spawn_blocking(move || {
        n_most.fetch_max(n_now.fetch_add(1, Relaxed) + 1, Relaxed);
        std::thread::sleep(Duration::from_millis(5));
        n_now.fetch_sub(1, Relaxed);
      })
    }).collect();
    for task in tasks {
      task.await.unwrap();
    }
  });
  assert_eq!(n_most.load(Relaxed), 2);
}

#[test]
fn worker_threads_does_not_make_one_thread_several() {
  let rt = Builder::new_current_thread().worker_threads(3).event_interval(1).build().unwrap();
  assert_eq!(rt.metrics().num_workers(), 1);
  let rt = Builder::new_multi_thread().worker_threads(3).build().unwrap();
  assert_eq!(rt.metrics().num_workers(), 3);
}

/// After Tokio's `num_alive_tasks`.
#[test]
fn alive_tasks_are_counted() {
  for builder in [&mut Builder::new_current_thread(), Builder::new_multi_thread().worker_threads(2)] {
    let rt = builder.build().unwrap();
    let metrics = rt.metrics();
    assert_eq!(metrics.num_alive_tasks(), 0);
    let inside = metrics.clone();
    rt.block_on(rt.spawn(async move { assert_eq!(inside.num_alive_tasks(), 1) })).unwrap();
    assert_eq!(metrics.num_alive_tasks(), 0);
    rt.block_on(async {
      let panics = rt.spawn(async { panic!("on purpose") });
      assert!(panics.await.is_err());
      let aborted = rt.spawn(sleep(Duration::from_secs(1000)));
      assert_eq!(metrics.num_alive_tasks(), 1);
      aborted.abort();
      assert!(aborted.await.unwrap_err().is_cancelled());
    });
    assert_eq!(metrics.num_alive_tasks(), 0);
    let _ = rt.spawn(sleep(Duration::from_secs(1000)));
    let _ = rt.spawn(sleep(Duration::from_secs(1000)));
    assert_eq!(metrics.num_alive_tasks(), 2);
    drop(rt);
    assert_eq!(metrics.num_alive_tasks(), 0);
  }
}

/// More closures than cores, each waiting for the next one, which only starts because of the
/// pool itself: the runtime's thread sleeps, or is busy and never looks.
#[test]
fn a_chain_of_blocked_closures_ends() {
  let n = (std::thread::available_parallelism().unwrap().get() + 40).min(500);
  for is_busy in [false, true] {
    // With its own pool.
    let rt = Builder::new_current_thread().thread_name("chain").build().unwrap();
    rt.block_on(async {
      let (first, ended) = std::sync::mpsc::channel();
      let mut done = first;
      let mut last = None;
      for i in 0..n {
        let (next, wait) = std::sync::mpsc::channel();
        last = Some(spawn_blocking(move || {
          if i + 1 < n {
            wait.recv().unwrap();
          }
          done.send(()).unwrap();
        }));
        done = next;
      }
      if is_busy {
        let start = std::time::Instant::now();
        while ended.try_recv().is_err() {
          assert!(start.elapsed() < Duration::from_secs(60));
        }
      }
      last.unwrap().await.unwrap();
      if !is_busy {
        spawn_blocking(move || ended.recv().unwrap()).await.unwrap();
      }
    });
  }
}

/// A task keeps each worker busy for 2 s.
#[test]
#[cfg_attr(miri, ignore)] // It measures time.
fn shutdown_waits_no_longer_than_asked() {
  let shutdowns: [(fn(Runtime), _); 3] = [
    (|rt| rt.shutdown_background(), 0..500),
    (|rt| rt.shutdown_timeout(Duration::from_millis(500)), 400..1500),
    (|rt| rt.shutdown_timeout(Duration::from_secs(1000)), 1500..10_000),
  ];
  let threads = shutdowns.map(|(shut_down, bounds_ms)| std::thread::spawn(move || {
    let rt = Builder::new_multi_thread().worker_threads(3).build().unwrap();
    let (tx, rx) = std::sync::mpsc::channel();
    for _ in 0..3 {
      let tx = tx.clone();
      rt.spawn(async move {
        tx.send(()).unwrap();
        std::thread::sleep(Duration::from_secs(2));
      });
    }
    (0..3).for_each(|_| rx.recv().unwrap());
    let start = std::time::Instant::now();
    shut_down(rt);
    let time_ms = start.elapsed().as_millis();
    assert!(bounds_ms.contains(&time_ms), "{time_ms} ms, not {bounds_ms:?}");
  }));
  threads.map(|thread| thread.join().unwrap());
}

#[test]
fn tasks_run_without_block_on() {
  for n_workers in [1, 3] {
    let rt = Builder::new_multi_thread().worker_threads(n_workers).build().unwrap();
    let (tx, rx) = std::sync::mpsc::channel();
    let here = std::thread::current().id();
    for _ in 0..4 {
      let tx = tx.clone();
      rt.spawn(async move { tx.send(std::thread::current().id()).unwrap() });
    }
    let threads: HashSet<_> = (0..4).map(|_| rx.recv_timeout(Duration::from_secs(10)).unwrap()).collect();
    assert!(threads.len() == n_workers && !threads.contains(&here));
    // From a handle, also on another thread.
    let handle = rt.handle().clone();
    let task = std::thread::spawn(move || handle.spawn(async move { tx.send(std::thread::current().id()).unwrap() }));
    assert_ne!(rx.recv_timeout(Duration::from_secs(10)).unwrap(), here);
    task.join().unwrap();
    // Where `block_on` runs, or `enter` was called, the current handle is still this thread's.
    let current = rt.block_on(async {
      lion::runtime::Handle::current().spawn(async { std::thread::current().id() }).await
    });
    assert_eq!(current.unwrap(), here);
    let _guard = rt.handle().enter();
    let entered = lion::spawn(async { std::thread::current().id() });
    assert_eq!(rt.block_on(entered).unwrap(), here);
  }
}
