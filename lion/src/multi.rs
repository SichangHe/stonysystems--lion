use std::thread;
use lion_executor::{ExecutorHandle, JoinHandle, Role, Runtime, RuntimeBuilder};
use std::future::Future;
use lion_utility_verified::sync::oneshot;

/// Spreads tasks over the workers, which always run.
#[derive(Clone)]
pub struct MultiHandle(ExecutorHandle);

impl MultiHandle {
  pub fn spawn<T: Send + 'static>(&self, future: impl Future<Output = T> + Send + 'static) -> JoinHandle<T> {
    self.0.spawn(future)
  }

  /// The same.
  pub fn executor_handle(&self) -> &ExecutorHandle {
    &self.0
  }
}

/// `num_threads` workers, which run all tasks. The thread that calls `block_on` comes on top, and runs only the future
/// that it is given. TRIAL: not for merging.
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
        let rt = RuntimeBuilder::new().role(Role::Worker).build().expect("failed to create worker runtime");
        tx.send(rt.handle().clone()).unwrap();
        let _ = rt.block_on(shutdown_rx);
      }));
      workers.shutdown_txs.push(shutdown_tx);
      handles.push(rx.recv().expect("worker failed to start"));
    }
    let main_runtime = RuntimeBuilder::new().role(Role::Caller).spawn_on(handles).build()?;
    let handle = MultiHandle(main_runtime.handle().clone());
    Ok(MultiRuntime { main_runtime, handle, _workers: workers })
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
