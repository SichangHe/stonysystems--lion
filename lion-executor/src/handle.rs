use std::future::Future;
use std::sync::Arc;
use std::task::Waker;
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

/// Of one executor.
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
    let mut own = None;
    let refused = self.spawn_joined(Joined::new(future, shared.clone()), |waker| {
      shared.name_after(&waker);
      own = Some(waker);
    });
    (shared.handle(own), refused)
  }

  /// `note` gets the task's waker before the task can run. Drop the result when nothing is borrowed.
  pub(crate) fn spawn_joined<T: Send + 'static>(
    &self,
    joined: Joined<impl Future<Output = T> + Send + 'static>,
    note: impl FnOnce(Waker),
  ) -> Option<LiveTask> {
    let task = NewTask::new(joined, self.ctx.clone());
    note(waker_of(task.task()));
    spawn(&self.ctx, task)
  }
}
