use std::sync::{mpsc, Arc};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::thread;
use std::time::Duration;
use lion_executor::blocking::{BlockingPool, ThreadConfig};
use lion_executor::{ExecutorHandle, Group, JoinHandle, Runtime, RuntimeBuilder, Whole};
use std::future::Future;
use lion_utility_verified::sync::oneshot;

struct MultiHandleInner {
  handles: Vec<ExecutorHandle>,
  next: AtomicUsize,
}

/// Spreads tasks over the workers, which always run.
#[derive(Clone)]
pub struct MultiHandle {
  inner: Arc<MultiHandleInner>,
}

impl MultiHandle {
  pub fn spawn<T: Send + 'static>(&self, future: impl Future<Output = T> + Send + 'static) -> JoinHandle<T> {
    let idx = self.inner.next.fetch_add(1, Ordering::Relaxed) % self.inner.handles.len();
    self.inner.handles[idx].spawn(future)
  }
}

pub struct MultiRuntime {
  main_runtime: Runtime,
  workers: Vec<thread::JoinHandle<()>>,
  handle: MultiHandle,
  outside: ExecutorHandle,
  shutdown_txs: Vec<oneshot::Sender<()>>,
  /// Each worker has a sender until its runtime is gone. Nothing is sent.
  workers_gone: mpsc::Receiver<()>,
}

impl MultiRuntime {
  pub fn new(num_threads: usize) -> std::io::Result<Self> {
    Self::with_config(num_threads, None, &ThreadConfig::named("lion-worker"), None, None)
  }

  /// Starts `num_threads` threads, which `threads` is for. The one that calls `block_on` comes on top.
  pub(crate) fn with_config(
    num_threads: usize,
    event_interval: Option<usize>,
    threads: &ThreadConfig,
    pool: Option<BlockingPool>,
    name: Option<String>,
  ) -> std::io::Result<Self> {
    assert!(num_threads >= 1, "need at least 1 worker");

    let (group, whole) = (Group::new(), Whole::new(num_threads, name));
    let new_runtime = move |is_worker| {
      let mut builder = RuntimeBuilder::new().can_pause(false).group(group, is_worker).part_of(whole.clone());
      if let Some(interval) = event_interval {
        builder = builder.event_interval(interval);
      }
      if let Some(pool) = &pool {
        builder = builder.blocking_pool(pool.clone());
      }
      builder.build()
    };
    let main_runtime = new_runtime(false)?;
    let mut handles = Vec::with_capacity(num_threads);
    let mut shutdown_txs = Vec::with_capacity(num_threads);
    let mut workers = Vec::with_capacity(num_threads);
    let (running, workers_gone) = mpsc::channel();

    for _ in 0..num_threads {
      // Park-friendly shutdown: the oneshot receiver registers a waker and the
      // idle worker parks in the reactor; a self-waking flag poll here would
      // busy-spin the worker thread at 100% CPU.
      let (shutdown_tx, shutdown_rx) = oneshot::channel::<()>();
      let (tx, rx) = mpsc::channel::<ExecutorHandle>();

      let new_runtime = new_runtime.clone();
      let running = running.clone();
      let worker = threads.spawn(move || {
        // Dropped after the runtime.
        let _running = running;
        let rt = new_runtime(true).expect("failed to create worker runtime");
        tx.send(rt.handle().clone()).unwrap();
        let _ = rt.block_on(shutdown_rx);
      })?;

      let worker_handle = rx.recv().expect("worker failed to start");
      handles.push(worker_handle);
      shutdown_txs.push(shutdown_tx);
      workers.push(worker);
    }

    drop(running);
    let outside = main_runtime.handle().spawning_on(&handles[0]);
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
      outside,
      shutdown_txs,
      workers_gone,
    })
  }

  pub fn handle(&self) -> &MultiHandle {
    &self.handle
  }

  /// Of the main runtime, but its `spawn` gives tasks to a worker, which always runs.
  pub(crate) fn outside(&self) -> &ExecutorHandle {
    &self.outside
  }

  /// The one on the thread that made this. Its tasks run only during `block_on`.
  pub fn main_runtime(&self) -> &Runtime {
    &self.main_runtime
  }

  pub fn block_on<F: Future>(&self, future: F) -> F::Output {
    self.main_runtime.block_on(future)
  }
}

impl MultiRuntime {
  /// Each worker ends once its current poll does.
  fn tell_workers(&mut self) {
    for tx in self.shutdown_txs.drain(..) {
      let _ = tx.send(());
    }
  }

  /// As dropping it, but waits for the workers' current polls only as long as `limit`. The hooks for
  /// the end of a thread may run later.
  pub fn shutdown_timeout(mut self, limit: Duration) {
    self.tell_workers();
    // They go on alone if they are late.
    self.workers.clear();
    let _ = self.workers_gone.recv_timeout(limit);
  }
}

impl Drop for MultiRuntime {
  fn drop(&mut self) {
    self.tell_workers();
    for worker in self.workers.drain(..) {
      let _ = worker.join();
    }
  }
}
