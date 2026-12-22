use std::future::Future;
use std::sync::Arc;
use crate::collections::MpscSender;
use crate::types::{JoinHandle, TaskRef, WakeCtx};

#[derive(Clone)]
pub(crate) struct InnerHandle {
  injection_queue: MpscSender<TaskRef>,
  pub(crate) ctx: Arc<WakeCtx>,
}

impl InnerHandle {
  pub(crate) fn new(injection_queue: MpscSender<TaskRef>, ctx: Arc<WakeCtx>) -> Self {
    Self { injection_queue, ctx }
  }

  pub fn spawn<T: Send + 'static>(&self, future: impl Future<Output = T> + Send + 'static) -> JoinHandle<T> {
    let (handle, sender) = JoinHandle::new();
    let future = async move { sender.complete(future.await) };
    self.injection_queue.send(TaskRef::new(future, self.ctx.clone()));
    self.ctx.interrupt.wake();
    handle
  }
}
