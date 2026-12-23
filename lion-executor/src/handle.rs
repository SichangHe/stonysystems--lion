use std::future::Future;
use std::sync::Arc;
use crate::collections::MpscSender;
use crate::types::join_handle::{Joined, Shared};
use crate::types::{waker_of, JoinHandle, NewTask, WakeCtx};

#[derive(Clone)]
pub(crate) struct InnerHandle {
  injection_queue: MpscSender<NewTask>,
  pub(crate) ctx: Arc<WakeCtx>,
}

impl InnerHandle {
  pub(crate) fn new(injection_queue: MpscSender<NewTask>, ctx: Arc<WakeCtx>) -> Self {
    Self { injection_queue, ctx }
  }

  pub fn spawn<T: Send + 'static>(&self, future: impl Future<Output = T> + Send + 'static) -> JoinHandle<T> {
    let shared = Shared::new();
    let task = NewTask::new(Joined::new(future, shared.clone()), self.ctx.clone());
    let handle = shared.handle(Some(waker_of(task.task())));
    self.injection_queue.send(task);
    self.ctx.interrupt();
    handle
  }
}
