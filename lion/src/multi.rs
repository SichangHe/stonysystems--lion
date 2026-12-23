use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::thread;
use lion_executor::blocking::{BlockingPool, ThreadConfig};
use lion_executor::{ExecutorHandle, JoinHandle, Runtime, RuntimeBuilder};
use std::future::Future;
use lion_utility_verified::sync::oneshot;

struct MultiHandleInner {
  handles: Vec<ExecutorHandle>,
  next: AtomicUsize,
}

#[derive(Clone)]
pub struct MultiHandle {
  inner: Arc<MultiHandleInner>,
}

impl MultiHandle {
  pub fn spawn<T: Send + 'static>(&self, future: impl Future<Output = T> + Send + 'static) -> JoinHandle<T> {
    let idx = self.inner.next.fetch_add(1, Ordering::Relaxed) % self.inner.handles.len();
    self.inner.handles[idx].spawn(future)
  }

  pub(crate) fn handles(&self) -> &[ExecutorHandle] {
    &self.inner.handles
  }
}

pub struct MultiRuntime {
  main_runtime: Runtime,
  workers: Vec<thread::JoinHandle<()>>,
  handle: MultiHandle,
  shutdown_txs: Vec<oneshot::Sender<()>>,
}

impl MultiRuntime {
  pub fn new(num_threads: usize) -> std::io::Result<Self> {
    Self::with_config(num_threads, None, &ThreadConfig::named("lion-worker"), None)
  }

  /// `threads` is not for the calling thread, which is one of the `num_threads`.
  pub(crate) fn with_config(
    num_threads: usize,
    event_interval: Option<usize>,
    threads: &ThreadConfig,
    pool: Option<BlockingPool>,
  ) -> std::io::Result<Self> {
    assert!(num_threads >= 1, "need at least 1 thread");

    let new_runtime = move || {
      let mut builder = RuntimeBuilder::new().can_pause(false);
      if let Some(interval) = event_interval {
        builder = builder.event_interval(interval);
      }
      if let Some(pool) = &pool {
        builder = builder.blocking_pool(pool.clone());
      }
      builder.build()
    };
    let main_runtime = new_runtime()?;
    let mut handles = vec![main_runtime.handle().clone()];

    let mut shutdown_txs = Vec::with_capacity(num_threads - 1);
    let mut workers = Vec::with_capacity(num_threads - 1);

    for _ in 1..num_threads {
      // Park-friendly shutdown: the oneshot receiver registers a waker and the
      // idle worker parks in the reactor; a self-waking flag poll here would
      // busy-spin the worker thread at 100% CPU.
      let (shutdown_tx, shutdown_rx) = oneshot::channel::<()>();
      let (tx, rx) = std::sync::mpsc::channel::<ExecutorHandle>();

      let new_runtime = new_runtime.clone();
      let worker = threads.spawn(move || {
        let rt = new_runtime().expect("failed to create worker runtime");
        tx.send(rt.handle().clone()).unwrap();
        let _ = rt.block_on(shutdown_rx);
      })?;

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

  /// The one on the thread that made this.
  pub fn main_runtime(&self) -> &Runtime {
    &self.main_runtime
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
