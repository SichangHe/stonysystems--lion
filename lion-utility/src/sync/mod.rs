//! Tasks that wait for each other. A verified kernel decides each step of a channel, `Notify`
//! or `Semaphore`, and `queue` keeps the wakers for them.

pub mod broadcast;
pub mod broadcast_kernel;
pub mod channel_kernel;
mod guarded;
pub mod mpsc;
pub mod mutex;
pub mod notify;
pub mod oneshot;
pub mod oneshot_kernel;
mod owner;
pub mod permit_kernel;
mod queue;
pub mod semaphore;
pub mod waiter;
pub mod watch;
pub mod watch_kernel;

pub use mutex::{MappedMutexGuard, Mutex, MutexGuard, OwnedMappedMutexGuard, OwnedMutexGuard, TryLockError};
pub use notify::Notify;
pub use semaphore::{AcquireError, OwnedSemaphorePermit, Semaphore, SemaphorePermit, TryAcquireError};

pub mod futures {
  pub use super::notify::{Notified, OwnedNotified};
}

/// For the `blocking_*` functions: waits on this thread, which must not be polling a task.
#[cfg_attr(verus_keep_ghost, verus::trusted)]
fn block_on<F: std::future::Future>(future: F) -> F::Output {
  struct Thread(std::thread::Thread);

  impl std::task::Wake for Thread {
    fn wake(self: std::sync::Arc<Self>) {
      self.0.unpark();
    }
  }

  assert!(
    !lion_executor::tls::is_in_task(),
    "Cannot block the current thread from within a runtime: it must drive the other tasks"
  );
  let waker = std::sync::Arc::new(Thread(std::thread::current())).into();
  let mut cx = std::task::Context::from_waker(&waker);
  let mut future = std::pin::pin!(future);
  loop {
    if let std::task::Poll::Ready(output) = future.as_mut().poll(&mut cx) {
      return output;
    }
    std::thread::park();
  }
}
