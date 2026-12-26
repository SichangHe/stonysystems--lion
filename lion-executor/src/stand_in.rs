//! `Handle::block_on`, also inside `block_in_place`. The worker that waits there runs nothing meanwhile, and all workers may wait so at
//! once. So what the inner `block_on` spawns, and its sockets, go to a stand-in: a further worker with a thread of its own, which
//! waits for none of them. So does what the closure itself spawns. The stand-in is in no table of the runtime's workers.

use crate::types::join_handle::{JoinHandle, Joined, Shared};
use crate::workers::ExecutorHandle;
use crate::{block_on_beside, is_inside_block_on};
use lion_reactor::StandStill;
use std::future::Future;
use std::mem::take;
use std::sync::{Mutex, MutexGuard, OnceLock};

/// A runtime with one worker, which ends when this is dropped.
pub trait StandIn: Send {
  fn handle(&self) -> &ExecutorHandle;
}

type Start = fn() -> std::io::Result<Box<dyn StandIn>>;

/// Those of one runtime. There are at most as many as there were calls of `block_on` at the same time, one more for `spawn`, and one for each
/// that waits for a call itself.
#[derive(Default)]
pub struct StandIns {
  start: OnceLock<Start>,
  state: Mutex<State>,
}

#[derive(Default)]
struct State {
  /// No call uses them. They may still have tasks of earlier calls.
  free: Vec<Box<dyn StandIn>>,
  has_ended: bool,
}

impl StandIns {
  pub fn start_with(&self, start: Start) {
    let _ = self.start.set(start);
  }

  /// The runtime ends, and with it their tasks. A stand-in in use ends after its call.
  pub fn end(&self) {
    let mut state = self.lock();
    state.has_ended = true;
    let _free = take(&mut state.free);
    drop(state);
  }

  fn take(&self) -> Taken<'_> {
    // A task of an earlier call may stand still there until this thread is done.
    let may = |stand_in: &Box<dyn StandIn>| stand_in.handle().stand_ins().is_none();
    let mut state = self.lock();
    let free = state.free.iter().rposition(may).map(|i| state.free.remove(i));
    drop(state);
    Taken(self, Some(free.unwrap_or_else(|| self.start())))
  }

  fn start(&self) -> Box<dyn StandIn> {
    self.start.get().expect("set as the runtime starts")().expect("no thread or reactor for a stand-in")
  }

  /// To a free one. If the runtime has ended, the task is cancelled.
  pub(crate) fn spawn<F: Future<Output: Send + 'static> + Send + 'static>(&self, future: F) -> JoinHandle<F::Output> {
    let mut state = self.lock();
    if state.has_ended {
      drop(state);
      let shared = Shared::new();
      drop(Joined::new(future, shared.clone()));
      return shared.handle(None);
    }
    // All under the lock, so that `end` misses none. Dropping a new one here instead could panic, inside `block_on`.
    if state.free.is_empty() {
      state.free.push(self.start());
    }
    state.free[0].handle().spawn(future)
  }

  fn lock(&self) -> MutexGuard<'_, State> {
    self.state.lock().unwrap_or_else(|e| e.into_inner())
  }
}

struct Taken<'a>(&'a StandIns, Option<Box<dyn StandIn>>);

impl Taken<'_> {
  fn handle(&self) -> &ExecutorHandle {
    self.1.as_ref().expect("there until the drop").handle()
  }

  /// Tells the thread of the stand-in who waits for its tasks, so that these do not wait for a socket there. As its queue is in order,
  /// all tasks that it gets later find this. Nobody steals there, as a stand-in has one worker.
  fn note(&self, waits: StandStill) {
    drop(self.handle().spawn(async { waits.note() }));
  }
}

impl Drop for Taken<'_> {
  fn drop(&mut self) {
    self.note(StandStill::none());
    let mut state = self.0.lock();
    if !state.has_ended {
      state.free.extend(self.1.take());
    }
    drop(state);
    // If it is still here, it ends now, without the lock.
  }
}

impl ExecutorHandle {
  /// Runs `future` on this thread. What it spawns runs in the handle's runtime, also after this returns.
  ///
  /// Inside `block_in_place` on a worker of that runtime, it runs on a further thread that the runtime keeps for this, so
  /// `future` may wait for it even if all workers wait. `current` names that thread there. A task there that would wait for a socket of a worker
  /// that waits for this call gets an error of the kind `Unsupported`, also if nobody waits for that task.
  /// But a task that `spawn` of a handle from outside starts can wait forever there. So use `lion::spawn` in `future` for tasks that use such a socket.
  ///
  /// The timers of `future` always work. If the runtime has one thread, tasks run only while somebody is in its own `block_on`, and a
  /// socket made in `future` gets events only while this thread is in `block_on`.
  ///
  /// # Panics
  ///
  /// Inside another `block_on`, also in a task. `block_in_place` and `spawn_blocking` make it possible.
  #[track_caller]
  pub fn block_on<F: Future>(&self, future: F) -> F::Output {
    match self.stand_ins().filter(|_| !is_inside_block_on()) {
      Some(stand_ins) => {
        let stand_in = stand_ins.take();
        stand_in.note(StandStill::new());
        block_on_beside(stand_in.handle(), future)
      }
      None => block_on_beside(self, future),
    }
  }
}
