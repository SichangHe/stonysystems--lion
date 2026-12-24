use std::thread;
use lion_executor::{ExecutorHandle, JoinHandle, Runtime, RuntimeBuilder};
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
/// in a task. When the runtime is dropped, each worker ends the poll that it is in, and all tasks are cancelled.
///
/// **Each worker watches only its own sockets.** While a task runs for long without a pause, all sockets of its worker wait,
/// also those of tasks that run on other workers. So give long work to `spawn_blocking`.
///
/// TODO: a socket that is made in `block_on` stands still once that has returned, also for tasks on the workers. And
/// a server that accepts there gets the events of all connections on a thread that serves none.
pub struct MultiRuntime {
  main_runtime: Runtime,
  handle: MultiHandle,
  _workers: Workers,
}

struct Workers {
  threads: Vec<thread::JoinHandle<()>>,
  shutdown_txs: Vec<oneshot::Sender<()>>,
}

impl MultiRuntime {
  /// Starts `num_threads` workers.
  pub fn new(num_threads: usize) -> std::io::Result<Self> {
    assert!(num_threads >= 1, "need at least 1 thread");
    let mut workers = Workers { threads: Vec::new(), shutdown_txs: Vec::new() };
    let mut handles = Vec::with_capacity(num_threads);
    for _ in 0..num_threads {
      // Park-friendly shutdown: the oneshot receiver registers a waker and the
      // idle worker parks in the reactor; a self-waking flag poll here would
      // busy-spin the worker thread at 100% CPU.
      let (shutdown_tx, shutdown_rx) = oneshot::channel::<()>();
      let (tx, rx) = std::sync::mpsc::channel::<ExecutorHandle>();
      workers.threads.push(thread::spawn(move || {
        let rt = RuntimeBuilder::new().worker().build().expect("failed to create worker runtime");
        tx.send(rt.handle().clone()).unwrap();
        let _ = rt.block_on(shutdown_rx);
      }));
      workers.shutdown_txs.push(shutdown_tx);
      handles.push(rx.recv().expect("worker failed to start"));
    }
    let handle = ExecutorHandle::in_turn(handles);
    let main_runtime = RuntimeBuilder::new().spawn_to(handle.clone()).build()?;
    Ok(MultiRuntime { main_runtime, handle: MultiHandle(handle), _workers: workers })
  }

  pub fn handle(&self) -> &MultiHandle {
    &self.handle
  }

  pub fn block_on<F: Future>(&self, future: F) -> F::Output {
    self.main_runtime.block_on(future)
  }
}

impl Drop for Workers {
  fn drop(&mut self) {
    for tx in self.shutdown_txs.drain(..) {
      let _ = tx.send(());
    }
    for thread in self.threads.drain(..) {
      let _ = thread.join();
    }
  }
}
