use std::future::Future;
use std::sync::Arc;
use crate::types::{JoinHandle, NewTask, WakeCtx};
use vstd::prelude::*;

verus! {

/// Puts a new task at the back of the queue. If the executor is gone, gives it back: dropping its future
/// can run any code.
fn spawn(ctx: &WakeCtx, new: NewTask) -> (refused: Option<NewTask>)
  requires
    new.ctx_ids() == ctx.ids(),
{
  match ctx.queue().push_new(new) {
    Ok(joined) => {
      ctx.tell(joined);
      None
    },
    Err(new) => Some(new),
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
    -> (JoinHandle<T>, Option<NewTask>)
  {
    let (handle, sender) = JoinHandle::new();
    let future = async move { sender.complete(future.await) };
    let refused = spawn(&self.ctx, NewTask::new(future, self.ctx.clone()));
    (handle, refused)
  }
}
