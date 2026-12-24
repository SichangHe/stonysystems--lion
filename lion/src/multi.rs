use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::thread;
use lion_executor::{ExecutorHandle, JoinHandle, Role, Runtime, RuntimeBuilder};
use std::future::Future;
use lion_utility_verified::sync::oneshot;

struct MultiHandleInner {
  handles: Vec<ExecutorHandle>,
  next: AtomicUsize,
}

/// Spreads tasks over all threads in turn, also over the one that calls `block_on`.
#[derive(Clone)]
pub struct MultiHandle {
  inner: Arc<MultiHandleInner>,
}

impl MultiHandle {
  pub fn spawn<T: Send + 'static>(&self, future: impl Future<Output = T> + Send + 'static) -> JoinHandle<T> {
    let idx = self.inner.next.fetch_add(1, Ordering::Relaxed) % self.inner.handles.len();
    self.inner.handles[idx].spawn(future)
  }

  /// Of the thread that calls `block_on`.
  pub fn executor_handle(&self) -> &ExecutorHandle {
    &self.inner.handles[0]
  }
}

/// Several threads that run tasks. One of them is the thread that calls `block_on`.
///
/// **A task given to that thread runs only while somebody is inside `block_on`.** `handle` gives it one of `num_threads`
/// tasks. Outside of `block_on` such a task stands still, even if its sleep is over, and whoever waits for it
/// waits, too. If the runtime is dropped, the task is cancelled. In Tokio such tasks go on.
///
/// TODO: let these tasks go on. With all tasks on threads besides the caller, echo lost 13 to 46% where the caller
/// accepts the connections: its reactor has all sockets but it serves none, so half of its CPU time is unused while the
/// others are full. Better then: let the events of a socket go to the thread that serves it. Smaller, but only for
/// new tasks: `MultiHandle::spawn` leaves out the caller's thread while nobody is inside `block_on`.
pub struct MultiRuntime {
  main_runtime: Runtime,
  workers: Vec<thread::JoinHandle<()>>,
  handle: MultiHandle,
  shutdown_txs: Vec<oneshot::Sender<()>>,
}

impl MultiRuntime {
  /// `num_threads` counts the thread that calls `block_on`, so this starts one less.
  pub fn new(num_threads: usize) -> std::io::Result<Self> {
    assert!(num_threads >= 1, "need at least 1 thread");

    let main_runtime = RuntimeBuilder::new().role(Role::Worker).build()?;
    let mut handles = vec![main_runtime.handle().clone()];

    let mut shutdown_txs = Vec::with_capacity(num_threads - 1);
    let mut workers = Vec::with_capacity(num_threads - 1);

    for _ in 1..num_threads {
      // Park-friendly shutdown: the oneshot receiver registers a waker and the
      // idle worker parks in the reactor; a self-waking flag poll here would
      // busy-spin the worker thread at 100% CPU.
      let (shutdown_tx, shutdown_rx) = oneshot::channel::<()>();
      let (tx, rx) = std::sync::mpsc::channel::<ExecutorHandle>();

      let worker = thread::spawn(move || {
        let rt = RuntimeBuilder::new().role(Role::Worker).build().expect("failed to create worker runtime");
        tx.send(rt.handle().clone()).unwrap();
        let _ = rt.block_on(shutdown_rx);
      });

      let worker_handle = rx.recv().expect("worker failed to start");
      handles.push(worker_handle);
      shutdown_txs.push(shutdown_tx);
      workers.push(worker);
    }

    let handle = MultiHandle {
      inner: Arc::new(MultiHandleInner {
        handles,
        next: AtomicUsize::new(0),
      }),
    };

    Ok(MultiRuntime {
      main_runtime,
      workers,
      handle,
      shutdown_txs,
    })
  }

  pub fn handle(&self) -> &MultiHandle {
    &self.handle
  }

  pub fn block_on<F: Future>(&self, future: F) -> F::Output {
    self.main_runtime.block_on(future)
  }
}

impl Drop for MultiRuntime {
  fn drop(&mut self) {
    for tx in self.shutdown_txs.drain(..) {
      let _ = tx.send(());
    }
    for worker in self.workers.drain(..) {
      let _ = worker.join();
    }
  }
}
