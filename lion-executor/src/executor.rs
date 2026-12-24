//! A trial, without proofs: see `types/task.rs`.

use std::sync::Arc;
use lion_reactor::{InterruptHandle, Reactor as LionReactor};
use crate::config::RuntimeConfig;
use crate::types::{Duration, LiveTasks, Reactor, WakeCtx};

pub struct Executor {
  live_tasks: LiveTasks,
  pub wake_ctx: Arc<WakeCtx>,
  pub reactor: Reactor,
  /// How many turns a tick has at most: see `RuntimeBuilder`.
  event_interval: usize,
}

impl Executor {
  pub fn new(reactor: LionReactor, interrupt: InterruptHandle, config: RuntimeConfig) -> Self {
    Executor {
      live_tasks: LiveTasks::new(),
      wake_ctx: WakeCtx::new(interrupt),
      reactor: Reactor::new(reactor),
      event_interval: config.event_interval,
    }
  }

  /// Polls until this tick had all its turns, or nothing is left to poll.
  fn poll_loop(&mut self, count: &mut usize) {
    while *count < self.event_interval {
      let Some(task) = self.live_tasks.next(&self.wake_ctx) else { return };
      if let Some(payload) = self.live_tasks.poll(task) {
        // Whoever catches it may use or drop the runtime, so the executor must be intact.
        self.live_tasks.settle(&self.wake_ctx);
        payload.resume();
      }
      *count += 1;
    }
  }

  /// Sleeps until something happens, unless there is work.
  fn park(&mut self) {
    // Before the look for work, not after it: dropping a timer drops its waker, which may be
    // the last thing that wakes a task. That comes from this thread, so it ends no sleep.
    self.reactor.flush_pending_deregister();
    // First say it, then look: whoever has work for this thread after the look ends the sleep.
    self.wake_ctx.interrupt.will_sleep();
    let has_task = self.live_tasks.settle(&self.wake_ctx);
    let block_on_woken = self.wake_ctx.take_block_on_woken();
    if !has_task && !block_on_woken {
      self.reactor.park(Some(Duration::from_millis(100)));
      self.wake_ctx.interrupt.awake();
    } else {
      self.wake_ctx.interrupt.awake();
      self.reactor.park(Some(Duration::zero()));
    }
    // The verified version takes the lock once more after each park, to see who came. Kept, so that only the
    // design of the flags differs.
    drop(self.wake_ctx.queue().lock());
  }

  pub fn tick(&mut self) {
    let mut count = 0;
    self.poll_loop(&mut count);
    self.park();
    self.poll_loop(&mut count);
    // The future of `block_on` is next, which may take long or be ready: a wake must not find the task running.
    if self.live_tasks.has_last() {
      self.live_tasks.settle(&self.wake_ctx);
    }
  }

  /// Before the executor goes away: drops the tasks, and empties the queue, which
  /// would otherwise keep them and `wake_ctx` alive. Nothing can fill it again.
  pub fn shut_down(&mut self) {
    // Dropped last: destructors of futures run user code, which may panic.
    let _tasks = self.live_tasks.shut_down(&self.wake_ctx);
  }
}
