use std::thread;
use lion_executor::{block_on_beside, is_inside_block_on, ExecutorHandle, JoinHandle, Newcomer, RuntimeBuilder, Seat, StandIn, Workers};
use std::sync::Arc;
use std::future::Future;
use lion_utility_verified::sync::oneshot;

/// Gives tasks to the workers in turn.
#[derive(Clone)]
pub struct MultiHandle(ExecutorHandle);

impl MultiHandle {
  pub fn spawn<T: Send + 'static>(&self, future: impl Future<Output = T> + Send + 'static) -> JoinHandle<T> {
    self.0.spawn(future)
  }

  /// Does the same.
  pub fn executor_handle(&self) -> &ExecutorHandle {
    &self.0
  }
}

/// Several threads, the workers, that run all tasks, whether or not somebody is inside `block_on`. The thread that calls
/// `block_on` is none of them: it runs the future that it is given, and the tasks of `spawn_local`.
///
/// `lion::spawn` gives a task to the workers in turn if it is called in `block_on`, and to its own worker if it is called
/// in a task. A worker without tasks takes some that wait at another one (`runtime::Builder::never_steal` forbids it), so a task may move
/// to another thread between two polls. When the runtime is dropped, each worker may first go on for up to one turn of polls, and then all tasks are cancelled.
/// The drop waits for that. Inside `block_on`, also in a task, it panics instead, and the workers end by themselves.
///
/// **Each worker watches only its own sockets.** While a task runs for long without a pause, all sockets of its worker wait,
/// also those of tasks that run on other workers. So give long work to `spawn_blocking`.
///
/// A socket gets its worker when somebody first has to wait for it: the one whose task waits. If that is no task on a worker of
/// its runtime, a worker in turn gets it. It stays there. So an error of the OS that it cannot watch the socket comes
/// from that wait, not when the socket is made.
pub struct MultiRuntime {
  handle: MultiHandle,
  _threads: Threads,
}

struct Threads {
  workers: Arc<Workers>,
  threads: Vec<thread::JoinHandle<()>>,
  shutdown_txs: Vec<oneshot::Sender<()>>,
}

impl MultiRuntime {
  /// Starts `num_threads` workers.
  pub fn new(num_threads: usize) -> std::io::Result<Self> {
    Self::with_workers(num_threads, RuntimeBuilder::new())
  }

  /// `worker` says how to build each of them.
  pub fn with_workers(num_threads: usize, worker: RuntimeBuilder) -> std::io::Result<Self> {
    assert!(num_threads >= 1, "need at least 1 thread");
    let workers = Arc::new(Workers::default());
    let mut threads = Threads { workers: workers.clone(), threads: Vec::new(), shutdown_txs: Vec::new() };
    let mut all = Vec::with_capacity(num_threads);
    // If this fails halfway, they go before `threads`, so that no worker waits for its seat.
    let mut seat_txs = Vec::with_capacity(num_threads);
    for _ in 0..num_threads {
      // Park-friendly shutdown: the oneshot receiver registers a waker and the
      // idle worker parks in the reactor; a self-waking flag poll here would
      // busy-spin the worker thread at 100% CPU.
      let (shutdown_tx, shutdown_rx) = oneshot::channel::<()>();
      let (tx, rx) = std::sync::mpsc::channel::<Newcomer>();
      let (seat_tx, seat_rx) = std::sync::mpsc::channel::<Seat>();
      let (workers, worker) = (workers.clone(), worker.clone());
      threads.threads.push(thread::spawn(move || {
        let (starting, newcomer) = worker.start_worker().expect("failed to create worker runtime");
        tx.send(newcomer).unwrap();
        let Ok(seat) = seat_rx.recv() else { return };
        let _ = starting.finish(seat, workers).block_on(shutdown_rx);
      }));
      threads.shutdown_txs.push(shutdown_tx);
      seat_txs.push(seat_tx);
      all.push(rx.recv().expect("worker failed to start"));
    }
    for (seat_tx, seat) in seat_txs.into_iter().zip(workers.start(all)) {
      // The worker waits for it.
      let _ = seat_tx.send(seat);
    }
    workers.stand_ins.start_with(|| Ok(Box::new(MultiRuntime::new(1)?)));
    Ok(MultiRuntime { handle: MultiHandle(ExecutorHandle::in_turn(workers)), _threads: threads })
  }

  pub fn handle(&self) -> &MultiHandle {
    &self.handle
  }

  /// Any number of threads may be inside at once.
  ///
  /// # Panics
  ///
  /// Inside another `block_on`, also in a task. `block_in_place` makes it possible. But a worker that waits in `block_in_place` for
  /// this call runs no task meanwhile. `spawn` in `future` leaves it out, unless there is no other: **with one
  /// worker, do not wait there for a task**, as that would never end. Nor for one that is on that worker already. `Handle::block_on`
  /// has no such limit for the tasks that `future` spawns.
  pub fn block_on<F: Future>(&self, future: F) -> F::Output {
    block_on_beside(&self.handle.0, future)
  }
}

impl StandIn for MultiRuntime {
  fn handle(&self) -> &ExecutorHandle {
    &self.handle.0
  }
}

impl Drop for Threads {
  fn drop(&mut self) {
    self.workers.stand_ins.end();
    for tx in self.shutdown_txs.drain(..) {
      let _ = tx.send(());
    }
    if is_inside_block_on() {
      // A worker that waits for itself would wait for ever. A second panic would end the process.
      assert!(thread::panicking(), "a runtime of several threads is dropped inside `block_on`: drop it outside, or in `spawn_blocking`");
      return;
    }
    for thread in self.threads.drain(..) {
      let _ = thread.join();
    }
  }
}
