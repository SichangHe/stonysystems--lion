use std::future::Future;
use std::sync::Arc;
use crate::types::join_handle::{Joined, Shared};
use crate::types::{waker_of, JoinHandle, LiveTask, NewTask, WakeCtx};
use vstd::prelude::*;

verus! {

/// Puts a new task at the back of the queue. If the executor is gone, gives it back: dropping its future
/// can run any code.
fn spawn(ctx: &WakeCtx, new: NewTask) -> (refused: Option<LiveTask>)
  requires
    new.ctx_ids() == ctx.ids(),
{
  match ctx.queue().push_new(new) {
    Ok(joined) => {
      ctx.tell(joined);
      None
    },
    Err(task) => Some(task),
  }
}

}

#[derive(Clone)]
pub(crate) struct InnerHandle {
  pub(crate) ctx: Arc<WakeCtx>,
}

impl InnerHandle {
  pub(crate) fn new(ctx: Arc<WakeCtx>) -> Self {
    Self { ctx }
  }

  /// Drop the second result when nothing is borrowed.
  pub fn spawn<T: Send + 'static>(&self, future: impl Future<Output = T> + Send + 'static)
    -> (JoinHandle<T>, Option<LiveTask>)
  {
    let shared = Shared::new();
    let task = NewTask::new(Joined::new(future, shared.clone()), self.ctx.clone());
    let waker = waker_of(task.task());
    shared.name_after(&waker);
    let refused = spawn(&self.ctx, task);
    (shared.handle(Some(waker)), refused)
  }
}

#[cfg(test)]
mod test {
  use super::{spawn, NewTask};
  use crate::Runtime;
  use std::future::{poll_fn, Future};
  use std::pin::Pin;
  use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};
  use std::sync::{mpsc, Arc, Mutex};
  use std::task::{Context, Poll, Waker};
  use std::time::Duration;

  type Slot = Arc<Mutex<Option<Waker>>>;

  /// Finishes at once, but first puts its waker into `own`. Its destructor wakes the task in `other`.
  struct WakesInDrop {
    own: Slot,
    other: Slot,
  }

  impl Future for WakesInDrop {
    type Output = ();

    fn poll(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<()> {
      *self.own.lock().unwrap() = Some(cx.waker().clone());
      Poll::Ready(())
    }
  }

  impl Drop for WakesInDrop {
    fn drop(&mut self) {
      let waker = self.other.lock().unwrap().take();
      waker.expect("the other task was polled before").wake();
    }
  }

  /// The executor drops a finished future at once, although a waker of its task is left, and without the lock of the
  /// queue: the wake takes it. `spawn` for users hides this, as its wrapper drops the user's future within the poll.
  #[test]
  fn a_finished_future_is_dropped_at_once_and_without_the_lock() {
    let (send, receive) = mpsc::channel();
    std::thread::spawn(move || {
      let runtime = Runtime::new().unwrap();
      let ctx = &runtime.handle.inner.ctx;
      let (own, other, n_polls) = (Slot::default(), Slot::default(), Arc::new(AtomicUsize::new(0)));
      let (other2, n_polls2) = (other.clone(), n_polls.clone());
      let waits = poll_fn(move |cx| {
        *other2.lock().unwrap() = Some(cx.waker().clone());
        if n_polls2.fetch_add(1, SeqCst) == 0 { Poll::Pending } else { Poll::Ready(()) }
      });
      assert!(spawn(ctx, NewTask::new(waits, ctx.clone())).is_none());
      assert!(spawn(ctx, NewTask::new(WakesInDrop { own: own.clone(), other }, ctx.clone())).is_none());
      runtime.block_on(poll_fn(|cx| {
        if n_polls.load(SeqCst) == 2 {
          return Poll::Ready(());
        }
        cx.waker().wake_by_ref();
        Poll::Pending
      }));
      assert!(own.lock().unwrap().is_some());
      send.send(()).unwrap();
    });
    receive.recv_timeout(Duration::from_secs(if cfg!(miri) { 60 } else { 10 })).expect("the executor hangs");
  }
}
