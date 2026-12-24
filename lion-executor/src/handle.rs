use std::future::Future;
use std::sync::Arc;
use crate::types::join_handle::{Joined, Shared};
use crate::types::{waker_of, JoinHandle, NewTask, QueueSm, WakeCtx};
use vstd::prelude::*;

verus! {

/// Puts a new task at the back of the queue. Gives it back only if the executor is gone, and shows that it is.
/// Dropping its future can run any code.
fn spawn(ctx: &WakeCtx, new: NewTask) -> (refused: Option<(NewTask, Tracked<QueueSm::closed>)>)
  requires
    new.ctx_ids() == ctx.ids(),
  ensures
    refused matches Some((back, gone)) ==> back == new && gone@.instance_id() == ctx.ids().queue.sm,
{
  match ctx.queue().push_new(new) {
    Ok(joined) => {
      ctx.tell(joined);
      None
    },
    Err(refused) => Some(refused),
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
    let shared = Shared::new();
    let task = NewTask::new(Joined::new(future, shared.clone()), self.ctx.clone());
    let waker = waker_of(task.task());
    shared.name_after(&waker);
    let refused = spawn(&self.ctx, task).map(|(task, _gone)| task);
    (shared.handle(Some(waker)), refused)
  }
}
