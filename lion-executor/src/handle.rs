use std::future::Future;
use std::task::Waker;
use crate::types::join_handle::{Joined, Shared};
use crate::types::{waker_of, JoinHandle, LiveTask, NewTask, WorkerRef};
use vstd::prelude::*;

verus! {

/// Puts a new task at the back of the queue. If the executor is gone, gives it back: dropping its future
/// can run any code.
fn spawn(worker: &WorkerRef, new: NewTask) -> (refused: Option<LiveTask>)
  requires
    new.ctx_ids() == worker.table_ids() && new.owner() == worker.number(),
{
  let ctx = worker.ctx();
  match ctx.queue().push_new(new) {
    Ok((joined, n_waiting)) => {
      ctx.tell(joined, n_waiting);
      None
    },
    Err(task) => Some(task),
  }
}

}

/// Of one executor.
#[derive(Clone)]
pub(crate) struct InnerHandle {
  pub(crate) worker: WorkerRef,
}

impl InnerHandle {
  pub(crate) fn new(worker: WorkerRef) -> Self {
    Self { worker }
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
    let task = self.worker.new_task(joined);
    note(waker_of(task.task()));
    spawn(&self.worker, task)
  }
}

#[cfg(test)]
mod test {
  use super::spawn;
  use crate::Runtime;
  use std::future::{poll_fn, Future};
  use std::panic::{catch_unwind, AssertUnwindSafe};
  use std::pin::Pin;
  use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};
  use std::sync::{mpsc, Arc, Mutex};
  use std::task::{Context, Poll, Waker};
  use std::time::Duration;

  type Slot = Arc<Mutex<Option<Waker>>>;

  /// Finishes at once, but first puts its waker into `own`. Its destructor wakes the task in `other`.
  struct WakesInDrop {
    own: Slot,
    other: Slot,
  }

  impl Future for WakesInDrop {
    type Output = ();

    fn poll(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<()> {
      *self.own.lock().unwrap() = Some(cx.waker().clone());
      Poll::Ready(())
    }
  }

  impl Drop for WakesInDrop {
    fn drop(&mut self) {
      let waker = self.other.lock().unwrap().take();
      waker.expect("the other task was polled before").wake();
    }
  }

  /// The executor drops a finished future at once, although a waker of its task is left, and without the lock of the
  /// queue: the wake takes it. `spawn` for users hides this, as its wrapper drops the user's future within the poll.
  #[test]
  fn a_finished_future_is_dropped_at_once_and_without_the_lock() {
    let (send, receive) = mpsc::channel();
    std::thread::spawn(move || {
      let runtime = Runtime::new().unwrap();
      let worker = &runtime.built.entry().here.worker;
      let (own, other, n_polls) = (Slot::default(), Slot::default(), Arc::new(AtomicUsize::new(0)));
      let (other2, n_polls2) = (other.clone(), n_polls.clone());
      let waits = poll_fn(move |cx| {
        *other2.lock().unwrap() = Some(cx.waker().clone());
        if n_polls2.fetch_add(1, SeqCst) == 0 { Poll::Pending } else { Poll::Ready(()) }
      });
      assert!(spawn(worker, worker.new_task(waits)).is_none());
      assert!(spawn(worker, worker.new_task(WakesInDrop { own: own.clone(), other })).is_none());
      runtime.block_on(poll_fn(|cx| {
        if n_polls.load(SeqCst) == 2 {
          return Poll::Ready(());
        }
        cx.waker().wake_by_ref();
        Poll::Pending
      }));
      assert!(own.lock().unwrap().is_some());
      send.send(()).unwrap();
    });
    receive.recv_timeout(Duration::from_secs(if cfg!(miri) { 60 } else { 10 })).expect("the executor hangs");
  }

  /// Panics in its poll if it is told to, and else in its destructor.
  struct Panics {
    in_poll: bool,
  }

  impl Future for Panics {
    type Output = ();

    fn poll(self: Pin<&mut Self>, _: &mut Context<'_>) -> Poll<()> {
      if self.in_poll {
        panic!("poll");
      }
      Poll::Ready(())
    }
  }

  impl Drop for Panics {
    fn drop(&mut self) {
      panic!("destructor");
    }
  }

  /// The panic of a bare task comes out of `block_on`, also that of a destructor, and at any place in a tick of 128 turns.
  /// If poll and destructor panic, it is the poll's. All other tasks run at the next `block_on`.
  #[test]
  fn a_panic_of_a_bare_task_comes_out_and_no_other_task_is_lost() {
    for (in_poll, n_before) in [(false, 0), (true, 0), (false, 126), (false, 127), (true, 127), (true, 128)] {
      let runtime = Runtime::new().unwrap();
      let worker = &runtime.built.entry().here.worker;
      let n_run = Arc::new(AtomicUsize::new(0));
      let spawn_counting = |n| for _ in 0..n {
        let n_run = n_run.clone();
        let counts = async move { n_run.fetch_add(1, SeqCst); };
        assert!(spawn(worker, worker.new_task(counts)).is_none());
      };
      spawn_counting(n_before);
      assert!(spawn(worker, worker.new_task(Panics { in_poll })).is_none());
      spawn_counting(200);
      // Enough ticks for all tasks.
      let run = || {
        let mut n_left = 20;
        runtime.block_on(poll_fn(move |cx| {
          if n_left == 0 {
            return Poll::Ready(());
          }
          n_left -= 1;
          cx.waker().wake_by_ref();
          Poll::Pending
        }))
      };
      let payload = catch_unwind(AssertUnwindSafe(run)).unwrap_err();
      assert_eq!(*payload.downcast_ref::<&str>().unwrap(), if in_poll { "poll" } else { "destructor" });
      run();
      assert_eq!(n_run.load(SeqCst), n_before + 200);
    }
  }
}
