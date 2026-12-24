use std::future::Future;
use std::sync::Arc;
use crate::types::{JoinHandle, NewTask, WakeCtx};
use vstd::prelude::*;

verus! {

/// Puts a new task at the back of the queue. If the executor is gone, drops it, after the lock is
/// free.
fn spawn(ctx: &WakeCtx, new: NewTask)
  requires
    new.ctx_ids() == ctx.ids(),
{
  if let Ok(joined) = ctx.queue().push_new(new) {
    ctx.tell(joined);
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

  pub fn spawn<T: Send + 'static>(&self, future: impl Future<Output = T> + Send + 'static) -> JoinHandle<T> {
    let (handle, sender) = JoinHandle::new();
    let future = async move { sender.complete(future.await) };
    spawn(&self.ctx, NewTask::new(future, self.ctx.clone()));
    handle
  }
}
