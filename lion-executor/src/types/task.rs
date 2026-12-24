//! A trial, without proofs: a task's flags are plain, and the lock of its owner's queue guards them.
//!
//! One system allocation per task: a header, then the future. `TaskRef` is a thin counted pointer to
//! it. The header's `word` says who owns the task. Only who holds the lock of that worker's queue,
//! and has read there that the worker is still the owner, may touch `flags` and `live_idx`.
//!
//! The worker notes how a poll went (`LastPoll`) and ends the poll in its next hold of the lock,
//! which is mostly the one that takes out the next task.

use std::future::Future;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};
use super::queues::Waiting;
use super::task_raw::*;
use super::WakeCtx;
use crate::tls;

/// One counted reference.
pub struct TaskRef {
  ptr: *mut TaskHeader,
}

/// Who owns a task, in the low half of its word. The high half counts its steals: none yet.
fn owner(word: u64) -> u32 {
  word as u32
}

/// Instead of an owner: the task has finished.
const DONE: u32 = u32::MAX;
/// Instead of an owner: this stands in for the future of `block_on`.
const BLOCK_ON: u32 = u32::MAX - 1;
/// There is one worker.
const WORKER: u32 = 0;

impl TaskRef {
  #[inline(always)]
  pub(super) fn from_raw(ptr: *mut TaskHeader) -> Self {
    TaskRef { ptr }
  }

  #[inline(always)]
  pub(super) fn raw(&self) -> *mut TaskHeader {
    self.ptr
  }

  #[inline(always)]
  pub(super) fn into_raw(self) -> *mut TaskHeader {
    std::mem::ManuallyDrop::new(self).ptr
  }

  #[inline(always)]
  fn header(&self) -> &TaskHeader {
    // SAFETY: this has a reference.
    unsafe { &*self.ptr }
  }

  pub fn wake(self) {
    self.wake_by_ref()
  }

  /// Who finds `woken` set leaves without the lock: whoever set it brings about a poll, and that poll swaps
  /// it before it starts, so it sees what this thread wrote. A look is enough on the worker's own thread.
  pub fn wake_by_ref(&self) {
    let header = self.header();
    let mut word = header.word.load(Ordering::Acquire);
    let mut has_swapped = false;
    loop {
      match owner(word) {
        DONE => return,
        // Before the look at the task being polled, which can be this one too.
        BLOCK_ON => return header.ctx.wake_block_on(),
        _ => { }
      }
      if tls::wake_own_task(self.ptr as *const ()) {
        return;
      }
      if !has_swapped {
        has_swapped = true;
        if header.ctx.is_here() && header.woken.load(Ordering::Relaxed) || header.woken.swap(true, Ordering::AcqRel) {
          return;
        }
      }
      let mut waiting = header.ctx.queue_of(owner(word)).lock();
      let now = header.word.load(Ordering::Relaxed);
      if now != word {
        drop(waiting);
        word = now;
        continue;
      }
      if waiting.closed {
        return;
      }
      // SAFETY: under the owner's lock.
      let flags = unsafe { &mut *header.flags.get() };
      match *flags {
        IDLE => *flags = QUEUED,
        RUNNING => {
          *flags = RUNNING_WOKEN;
          return;
        }
        _ => return,
      }
      waiting.tasks.push_back(self.clone().into_raw());
      drop(waiting);
      return header.ctx.tell();
    }
  }
}

impl Clone for TaskRef {
  #[inline(always)]
  fn clone(&self) -> Self {
    count_new_ref(&self.header().n_refs);
    TaskRef { ptr: self.ptr }
  }
}

impl Drop for TaskRef {
  /// The last one frees the task.
  #[inline(always)]
  fn drop(&mut self) {
    // As strong as before, so that only the design differs.
    if self.header().n_refs.fetch_sub(1, Ordering::SeqCst) == 1 {
      // SAFETY: nobody else can reach it.
      unsafe { deallocate(self.ptr) }
    }
  }
}

/// The live task list's reference to a task that leaves it: drops the future at once, even if other
/// references remain, as a future that stores its own waker would otherwise keep itself alive.
pub struct LiveTask(TaskRef);

impl Drop for LiveTask {
  fn drop(&mut self) {
    // SAFETY: the list alone reaches the future, and this left it.
    if let Some(payload) = unsafe { drop_future(self.0.ptr) } {
      payload.resume();
    }
  }
}

/// A new task. It has two references: for the queue, and for the live task list later.
pub struct NewTask {
  task: TaskRef,
  live: LiveTask,
}

impl NewTask {
  pub fn new<F: Future<Output = ()> + Send + 'static>(future: F, ctx: Arc<WakeCtx>) -> Self {
    let ptr = allocate(future, ctx, AtomicU64::new(WORKER as u64), 2);
    NewTask { task: TaskRef { ptr }, live: LiveTask(TaskRef { ptr }) }
  }

  pub fn task(&self) -> &TaskRef {
    &self.task
  }

  /// For the queue: stands for both references.
  pub(super) fn into_raw(self) -> *mut TaskHeader {
    std::mem::forget(self.live);
    self.task.into_raw()
  }

  /// Turns the task into a stand-in for `block_on`'s future: it can be woken and can yield,
  /// but never polled or queued.
  pub fn into_block_on(self) -> TaskRef {
    self.task.header().word.store(BLOCK_ON as u64, Ordering::Release);
    self.task
  }
}

/// How the last poll went that is not ended yet.
pub enum LastPoll {
  Pending { task: TaskRef, woke_itself: bool },
  /// Its future is dropped already.
  Finished(TaskRef),
}

/// The accepted, unfinished tasks of one worker, and its last poll. `shut_down` must take them out:
/// dropping this would leak them. Changes only while the worker holds the lock of its queue.
pub struct LiveTasks {
  /// The task at index `i` has `live_idx == i`. Each stands for one reference and the future.
  tasks: Vec<*mut TaskHeader>,
  last: Option<LastPoll>,
}

/// To be dropped once the lock is released.
type Rest = Option<(TaskRef, Option<TaskRef>)>;

impl LiveTasks {
  pub fn new() -> Self {
    LiveTasks { tasks: Vec::new(), last: None }
  }

  /// Ends the last poll, under the lock.
  #[inline(always)]
  fn end_poll(&mut self, waiting: &mut Waiting) -> Rest {
    match self.last.take()? {
      LastPoll::Pending { task, woke_itself } => {
        // SAFETY: under the owner's lock.
        let flags = unsafe { &mut *task.header().flags.get() };
        if woke_itself || *flags == RUNNING_WOKEN {
          *flags = QUEUED;
          waiting.tasks.push_back(task.into_raw());
          None
        } else {
          *flags = IDLE;
          Some((task, None))
        }
      }
      LastPoll::Finished(task) => {
        task.header().word.store(DONE as u64, Ordering::Release);
        let live = self.remove(&task);
        Some((task, Some(live)))
      }
    }
  }

  fn remove(&mut self, task: &TaskRef) -> TaskRef {
    // SAFETY: under the owner's lock, and all tasks in the list live.
    unsafe {
      let idx = *task.header().live_idx.get();
      let ptr = self.tasks.swap_remove(idx);
      if let Some(moved) = self.tasks.get(idx) {
        *(**moved).live_idx.get() = idx;
      }
      TaskRef { ptr }
    }
  }

  /// Ends the last poll and takes out the next task, in one hold.
  #[inline(always)]
  pub fn next(&mut self, ctx: &WakeCtx) -> Option<TaskRef> {
    let mut waiting = ctx.queue().lock();
    let rest = self.end_poll(&mut waiting);
    let next = waiting.tasks.pop_front();
    if let Some(ptr) = next {
      // SAFETY: under the owner's lock, and the queue has a reference.
      unsafe {
        let header = &*ptr;
        let flags = &mut *header.flags.get();
        if *flags == NEW {
          *header.live_idx.get() = self.tasks.len();
          self.tasks.push(ptr);
        }
        *flags = RUNNING;
      }
    }
    drop(waiting);
    drop(rest);
    next.map(TaskRef::from_raw)
  }

  /// Ends the last poll. Whether a task waits.
  pub fn settle(&mut self, ctx: &WakeCtx) -> bool {
    let mut waiting = ctx.queue().lock();
    let rest = self.end_poll(&mut waiting);
    let has_task = !waiting.tasks.is_empty();
    drop(waiting);
    drop(rest);
    has_task
  }

  pub fn has_last(&self) -> bool {
    self.last.is_some()
  }

  /// Polls the task that `next` gave. If it panicked, the caller must `settle` and then continue the panic.
  #[inline(always)]
  pub fn poll(&mut self, task: TaskRef) -> Option<PanicPayload> {
    // A swap, not a store: the poll must see what those wrote before who woke the task.
    task.header().woken.swap(false, Ordering::AcqRel);
    // SAFETY: only the worker polls, and only a task that `next` took out.
    let (is_finished, woke_itself, panic) = unsafe { poll_future(&task) };
    if !is_finished {
      self.last = Some(LastPoll::Pending { task, woke_itself });
      return None;
    }
    // SAFETY: as above.
    let drop_panic = unsafe { drop_future(task.ptr) };
    self.last = Some(LastPoll::Finished(task));
    PanicPayload::first(panic, drop_panic)
  }

  /// For an executor that goes away: takes out all tasks, in order, and empties the
  /// queue. Nothing can queue a task from now on.
  pub fn shut_down(&mut self, ctx: &WakeCtx) -> Vec<LiveTask> {
    let mut waiting = ctx.queue().lock();
    let rest = self.end_poll(&mut waiting);
    waiting.closed = true;
    let mut queue = std::mem::replace(&mut waiting.tasks, std::collections::VecDeque::new());
    drop(waiting);
    drop(rest);
    // Nobody else touches the flags from here on: a wake finds the queue closed.
    let mut all: Vec<_> = std::mem::take(&mut self.tasks).into_iter().map(|ptr| LiveTask(TaskRef { ptr })).collect();
    while let Some(ptr) = queue.pop_front() {
      let task = TaskRef { ptr };
      // SAFETY: see above.
      if unsafe { *task.header().flags.get() } == NEW {
        all.push(LiveTask(TaskRef { ptr }));
      }
    }
    for task in &all {
      task.0.header().word.store(DONE as u64, Ordering::Release);
    }
    all
  }
}
