use std::future::Future;
use std::sync::Arc;
use crate::types::{Arrival, JoinHandle, NewTask, WakeCtx};
use vstd::prelude::*;

verus! {

/// On the executor's thread a new task goes to the back of the local queue, and otherwise into
/// the global queue. So it does if the executor is gone, which drops it.
fn spawn(ctx: &WakeCtx, new: NewTask)
  requires
    new.ctx_ids() == ctx.ids(),
{
  let (is_here, Tracked(here)) = ctx.is_here();
  let mut new = new;
  if is_here {
    match ctx.local().push_new(new, Tracked(&here)) {
      Some(back) => new = back,
      None => return,
    }
  }
  ctx.send(Arrival::New(new), Tracked(None));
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
