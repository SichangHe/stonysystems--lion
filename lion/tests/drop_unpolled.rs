//! Tasks that were never polled when their runtime ends. Their destructors run in the runtime, too.

use lion::runtime::{Builder, Handle, Runtime};
use lion::time::sleep;
use std::future::pending;
use std::sync::atomic::{AtomicBool, Ordering::SeqCst};
use std::sync::{mpsc, Arc};
use std::time::Duration;

const BOUND: Duration = Duration::from_secs(if cfg!(miri) { 1000 } else { 5 });

/// Reports whether there was a current runtime, and whether `block_on` worked. Then spawns
/// another such task, `n_more` times.
struct OnDrop {
  n_more: usize,
  report: mpsc::Sender<&'static str>,
}

impl Drop for OnDrop {
  fn drop(&mut self) {
    let Ok(handle) = Handle::try_current() else {
      self.report.send("no runtime").unwrap();
      return;
    };
    handle.block_on(sleep(Duration::from_millis(1)));
    self.report.send("ok").unwrap();
    if self.n_more > 0 {
      drop(lion::spawn(never_polled(OnDrop { n_more: self.n_more - 1, report: self.report.clone() })));
    }
  }
}

async fn never_polled(guard: OnDrop) {
  guard.report.send("polled").unwrap();
  pending::<()>().await;
}

fn all_ok(reports: mpsc::Receiver<&'static str>, n: usize) {
  let reports: Vec<_> = (0..n).map(|_| reports.recv_timeout(BOUND).expect("a task was not dropped")).collect();
  assert_eq!(reports, vec!["ok"; n]);
}

fn one() -> Runtime {
  Builder::new_current_thread().enable_all().build().unwrap()
}

#[test]
fn in_a_runtime_of_one_thread() {
  let (runtime, (report, reports)) = (one(), mpsc::channel());
  for _ in 0..2 {
    drop(runtime.spawn(never_polled(OnDrop { n_more: 2, report: report.clone() })));
  }
  drop(runtime);
  all_ok(reports, 6);
}

/// What the destructor of a task that was polled spawns is never polled.
#[test]
fn spawned_by_the_destructor_of_another_task() {
  let (runtime, (report, reports)) = (one(), mpsc::channel());
  let guard = OnDrop { n_more: 2, report };
  drop(runtime.spawn(async move {
    let _guard = guard;
    pending::<()>().await;
  }));
  runtime.block_on(lion::task::yield_now());
  drop(runtime);
  all_ok(reports, 3);
}

/// The destructor waits for a task that it spawns. That one can only be cancelled.
#[test]
fn a_destructor_waits_for_what_it_spawns() {
  struct Waits(mpsc::Sender<bool>);
  impl Drop for Waits {
    fn drop(&mut self) {
      let result = Handle::current().block_on(async {
        lion::time::timeout(BOUND / 2, lion::spawn(pending::<()>())).await
      });
      self.0.send(result.is_ok_and(|task| task.unwrap_err().is_cancelled())).unwrap();
    }
  }
  for is_polled in [false, true] {
    let (runtime, (report, reports)) = (one(), mpsc::channel());
    let guard = Waits(report);
    drop(runtime.spawn(async move {
      let _guard = guard;
      pending::<()>().await;
    }));
    if is_polled {
      runtime.block_on(lion::task::yield_now());
    }
    drop(runtime);
    assert_eq!(reports.recv_timeout(BOUND), Ok(true), "polled: {is_polled}");
  }
}

/// The worker is in a long poll when the tasks come and the runtime ends. It has one poll per turn.
#[test]
fn on_a_worker() {
  let runtime = Builder::new_multi_thread().worker_threads(1).event_interval(1).enable_all().build().unwrap();
  let (report, reports) = mpsc::channel();
  let (started, wait_started) = mpsc::channel();
  let go_on = Arc::new(AtomicBool::new(false));
  drop(runtime.spawn({
    let go_on = go_on.clone();
    async move {
      started.send(()).unwrap();
      while !go_on.load(SeqCst) {
        std::thread::yield_now();
      }
    }
  }));
  wait_started.recv_timeout(BOUND).unwrap();
  for _ in 0..2 {
    drop(runtime.spawn(never_polled(OnDrop { n_more: 2, report: report.clone() })));
  }
  runtime.shutdown_background();
  go_on.store(true, SeqCst);
  all_ok(reports, 6);
}
