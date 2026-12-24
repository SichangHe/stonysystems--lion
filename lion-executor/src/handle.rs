use std::future::Future;
use std::sync::Arc;
use crate::types::join_handle::{Joined, Shared};
use crate::types::{waker_of, JoinHandle, NewTask, WakeCtx};

/// Puts a new task at the back of the queue. If the executor is gone, gives it back: dropping its future
/// can run any code.
fn spawn(ctx: &WakeCtx, new: NewTask) -> Option<NewTask> {
  match ctx.queue().push_new(new) {
    Ok(()) => {
      ctx.tell();
      None
    }
    Err(new) => Some(new),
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
    -> (JoinHandle<T>, Option<NewTask>)
  {
    let shared = Shared::new();
    let task = NewTask::new(Joined::new(future, shared.clone()), self.ctx.clone());
    let waker = waker_of(task.task());
    shared.name_after(&waker);
    let refused = spawn(&self.ctx, task);
    (shared.handle(Some(waker)), refused)
  }
}
