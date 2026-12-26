//! Which executor gets a new task, or a socket.

use crate::config::{default_wake_limit, RuntimeConfig};
use crate::crew::{Crew, Member};
use crate::current::with_current;
use crate::handle::InnerHandle;
use crate::stand_in::StandIns;
use crate::types::{JoinHandle, Seat};
use lion_reactor::{InterruptHandle, ReactorId, ResourceId, Timer};
use std::future::Future;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, OnceLock};

#[derive(Clone)]
pub struct ExecutorHandle(To);

#[derive(Clone)]
enum To {
  One(InnerHandle),
  InTurn(Arc<Workers>),
}

/// All workers of a runtime of several threads.
#[derive(Default)]
pub struct Workers {
  /// Set once all have started, before any gets a task.
  all: OnceLock<Box<[Worker]>>,
  /// Who is next, modulo their number.
  next: AtomicUsize,
  pub stand_ins: StandIns,
}

/// Of a worker that has not started yet. See `RuntimeBuilder::start_worker`.
pub struct Newcomer {
  pub(crate) interrupt: InterruptHandle,
  pub(crate) reactor: ReactorId,
  /// The same for all of them.
  pub(crate) config: RuntimeConfig,
}

pub struct Worker {
  pub(crate) executor: InnerHandle,
  pub(crate) reactor: ReactorId,
}

impl Workers {
  /// To be called once. Gives each worker its seat, in the same order.
  pub fn start(&self, all: Vec<Newcomer>) -> Vec<Seat> {
    let steal = all.len() > 1 && all.iter().all(|new| new.config.steal_limit > 0);
    let limit = all.first().and_then(|new| new.config.wake_limit);
    let room = all.first().map_or(0, |new| new.config.room_for_loot(all.len()));
    let (interrupts, reactors): (Vec<_>, Vec<_>) = all.into_iter().map(|new| (new.interrupt, new.reactor)).unzip();
    let crew = steal.then(|| Crew::new(interrupts.clone(), limit.unwrap_or_else(default_wake_limit)));
    let seats = Seat::for_all(interrupts, room).expect("too many workers");
    if let Some(crew) = crew {
      for seat in &seats { seat.me().ctx().join_crew(Member::new(crew.clone(), seat.me().worker())); }
    }
    let worker = |(seat, reactor): (&Seat, ReactorId)| Worker { executor: InnerHandle::new(seat.me().clone()), reactor };
    let all: Box<[Worker]> = seats.iter().zip(reactors).map(worker).collect();
    assert!(!all.is_empty() && self.all.set(all).is_ok(), "started twice, or without a worker");
    seats
  }

  fn all(&self) -> &[Worker] {
    self.all.get().expect("not all workers have started")
  }

  fn in_turn(&self) -> &Worker {
    &self.all()[self.next.fetch_add(1, Ordering::Relaxed) % self.all().len()]
  }

  /// One in turn, but none that waits in `block_in_place` until this thread is done.
  fn pick(&self) -> Option<&Worker> {
    let may = |worker: &&Worker| !worker.reactor.stands_still();
    // Others may take turns meanwhile, so that this misses one.
    self.all().iter().map(|_| self.in_turn()).find(may).or_else(|| self.all().iter().find(may))
  }
}

impl ExecutorHandle {
  pub(crate) fn one(executor: InnerHandle) -> Self {
    ExecutorHandle(To::One(executor))
  }

  /// Gives tasks to these in turn.
  pub fn in_turn(workers: Arc<Workers>) -> Self {
    ExecutorHandle(To::InTurn(workers))
  }

  /// Who gets the next task. If all workers wait until this thread is done, one of them.
  pub(crate) fn next(&self) -> &InnerHandle {
    match &self.0 {
      To::One(executor) => executor,
      To::InTurn(workers) => &workers.pick().unwrap_or_else(|| workers.in_turn()).executor,
    }
  }

  /// If a worker waits in `block_in_place` until this thread is done.
  pub(crate) fn stand_ins(&self) -> Option<&StandIns> {
    let To::InTurn(workers) = &self.0 else { return None };
    workers.all().iter().any(|worker| worker.reactor.stands_still()).then_some(&workers.stand_ins)
  }

  /// Inside `block_in_place` on a worker of that runtime, the task runs on a further thread, as for `block_on`, so the closure may wait for it.
  pub fn spawn<T: Send + 'static>(&self, future: impl Future<Output = T> + Send + 'static) -> JoinHandle<T> {
    match self.stand_ins() {
      Some(stand_ins) => stand_ins.spawn(future),
      None => self.next().spawn(future).0,
    }
  }
}

/// The workers of the runtime in which something was made. One of them is to get it later.
pub struct Home(Arc<Workers>);

impl Home {
  /// `None` if the current runtime has one thread, or there is none.
  pub fn here() -> Option<Self> {
    with_current(|current| {
      let current = current?;
      let workers = match (&current.worker_of, &current.handle.0) {
        (Some(workers), _) | (None, To::InTurn(workers)) => workers,
        (None, To::One(_)) => return None,
      };
      Some(Home(workers.clone()))
    })
  }

  /// Whether this thread is one of them, and runs its tasks now.
  pub fn is_here(&self) -> bool {
    with_current(|current| current.and_then(|current| current.worker_of.as_ref()).is_some_and(|of| Arc::ptr_eq(of, &self.0)))
  }

  /// See `Workers::pick`.
  pub fn pick(&self) -> Option<&Worker> {
    self.0.pick()
  }
}

/// For what `ReactorHandle::deregister_timer` gave back: if a worker of the current runtime has the timer, that one takes it out
/// before its next sleep. Else it stays until its time.
#[cold]
pub fn give_back_timer(id: ResourceId, timer: Arc<Timer>) {
  let Some(Home(workers)) = Home::here() else { return };
  if let Some(worker) = workers.all().iter().find(|worker| worker.reactor.has_made(&timer)) {
    worker.reactor.give_back(id, timer);
  }
}

impl Worker {
  pub fn reactor(&self) -> &ReactorId {
    &self.reactor
  }

  /// If the worker has ended, drops `future`.
  pub fn spawn(&self, future: impl Future<Output = ()> + Send + 'static) {
    drop(self.executor.spawn(future));
  }
}
