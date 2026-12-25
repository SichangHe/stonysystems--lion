//! All workers of a runtime, by number. Every task has a reference to this, so that a wake finds the queue of whoever owns the
//! task. A runtime of one thread has a table of one worker. Nothing here is trusted: that number i gives worker i is proven, but not that the worker
//! has the right interrupt: see `Seat::for_all`.

use lion_reactor::InterruptHandle;
use std::future::Future;
use std::sync::Arc;
use vstd::prelude::*;
use vstd::tokens::InstanceId;
use super::ids::{IdSource, RuntimeName};
use super::queues::ExecutorTokens;
use super::task::{NewTask, TaskRef};
use super::waker::{CtxIds, WakeCtx};
use super::WorkerId;

verus! {

/// What the proofs know about a `Table`.
pub ghost struct RuntimeIds {
  /// The `IdSm` that names the tasks of all workers.
  pub tasks: InstanceId,
  pub workers: Seq<CtxIds>,
}

impl RuntimeIds {
  /// What belongs to worker w.
  pub open spec fn of(self, w: WorkerId) -> Option<CtxIds> {
    if 0 <= w < self.workers.len() && self.workers[w].worker == w && self.workers[w].tasks == self.tasks {
      Some(self.workers[w])
    } else {
      None
    }
  }
}

pub(crate) struct Table {
  workers: Vec<Arc<WakeCtx>>,
  name: Tracked<RuntimeName>,
}

impl Table {
  #[verifier::type_invariant]
  spec fn wf(self) -> bool {
    &&& forall |i: int| 0 <= i < self.workers@.len() ==>
          (#[trigger] self.workers@[i]).ids().worker == i && self.workers@[i].ids().tasks == self.name@.id()
    &&& self.name@@ == self.ids()
  }

  pub closed spec fn ids(&self) -> RuntimeIds {
    RuntimeIds { tasks: self.name@.id(), workers: Seq::new(self.workers@.len(), |i: int| self.workers@[i].ids()) }
  }

  #[inline(always)]
  pub fn worker(&self, w: u16) -> (r: &Arc<WakeCtx>)
    requires self.ids().of(w as WorkerId) is Some,
    ensures self.ids().of(w as WorkerId) == Some(r.ids()),
  {
    &self.workers[w as usize]
  }

  fn n_workers(&self) -> (r: usize)
    ensures forall |w: WorkerId| 0 <= w < r ==> #[trigger] self.ids().of(w) is Some,
  {
    proof { use_type_invariant(self); }
    self.workers.len()
  }

  /// Whether a task waits at any worker now. Takes one lock after the other.
  pub fn has_waiting(&self) -> bool {
    for w in 0..self.workers.len() {
      let locked = self.workers[w].queue().lock();
      let has_task = locked.n_stealable() > 0;
      locked.unlock();
      if has_task { return true; }
    }
    false
  }

  pub fn name(&self) -> (r: Tracked<&RuntimeName>)
    ensures r@@ == self.ids() && r@.id() == self.ids().tasks,
  {
    proof { use_type_invariant(self); }
    Tracked(self.name.borrow())
  }

  /// Nothing at run time.
  #[inline(always)]
  pub fn is_same(&self, other: &Table)
    requires self.ids().tasks == other.ids().tasks,
    ensures self.ids() == other.ids(),
  {
    proof {
      use_type_invariant(self);
      use_type_invariant(other);
      self.name.borrow().same(other.name.borrow());
    }
  }
}

/// One worker of a runtime.
pub(crate) struct WorkerRef {
  table: Arc<Table>,
  worker: u16,
}

impl WorkerRef {
  #[verifier::type_invariant]
  spec fn wf(self) -> bool {
    self.table.ids().of(self.worker as WorkerId) is Some
  }

  pub closed spec fn table_ids(self) -> RuntimeIds {
    self.table.ids()
  }

  pub closed spec fn number(self) -> WorkerId {
    self.worker as WorkerId
  }

  #[inline(always)]
  pub(super) fn table(&self) -> (r: &Table)
    ensures r.ids() == self.table_ids(),
  {
    &self.table
  }

  #[inline(always)]
  pub fn worker(&self) -> (r: u16)
    ensures r as WorkerId == self.number(),
  {
    self.worker
  }

  pub fn n_workers(&self) -> usize {
    self.table.n_workers()
  }

  /// Another worker of the same runtime, by its number.
  pub fn other(&self, w: u16) -> (r: Option<&Arc<WakeCtx>>)
    ensures r matches Some(ctx) ==> w != self.number() && self.table_ids().of(w as WorkerId) == Some(ctx.ids()),
  {
    if w == self.worker || w as usize >= self.table.n_workers() { None } else { Some(self.table.worker(w)) }
  }

  #[inline(always)]
  pub fn ctx(&self) -> (r: &Arc<WakeCtx>)
    ensures self.table_ids().of(self.number()) == Some(r.ids()),
  {
    proof { use_type_invariant(self); }
    self.table.worker(self.worker)
  }

  pub fn new_task<F: Future<Output = ()> + Send + 'static>(&self, future: F) -> (r: NewTask)
    ensures r.ctx_ids() == self.table_ids() && r.owner() == self.number(),
  {
    proof { use_type_invariant(self); }
    NewTask::new(future, self.table.clone(), self.worker)
  }

  /// A stand-in for the future of a `block_on` on this worker's thread. `future` is never polled.
  pub fn block_on_task<F: Future<Output = ()> + Send + 'static>(&self, future: F) -> (r: TaskRef)
    ensures r.accepted(),
  {
    proof { use_type_invariant(self); }
    self.new_task(future).into_block_on(self.worker)
  }
}

impl Clone for WorkerRef {
  fn clone(&self) -> (r: Self)
    ensures r.table_ids() == self.table_ids() && r.number() == self.number(),
  {
    proof { use_type_invariant(self); }
    WorkerRef { table: self.table.clone(), worker: self.worker }
  }
}

/// All that a worker needs to begin. Exists once per worker.
pub struct Seat {
  me: WorkerRef,
  ctx: Arc<WakeCtx>,
  tokens: Tracked<ExecutorTokens>,
}

impl Seat {
  #[verifier::type_invariant]
  spec fn wf(self) -> bool {
    self.tokens@.wf(self.ctx.ids()) && self.me.table_ids().of(self.me.number()) == Some(self.ctx.ids())
  }

  pub(crate) fn me(&self) -> &WorkerRef {
    &self.me
  }

  /// The number of its worker.
  pub closed spec fn number(self) -> WorkerId {
    self.me.number()
  }

  pub(crate) fn into_parts(self) -> (r: (WorkerRef, Arc<WakeCtx>, Tracked<ExecutorTokens>))
    ensures
      r.2@.wf(r.1.ids()),
      r.0.table_ids().of(r.0.number()) == Some(r.1.ids()),
  {
    proof { use_type_invariant(&self); }
    (self.me, self.ctx, self.tokens)
  }

  /// The seats of a new runtime, in order. `None` if a `u16` cannot number them. NOT PROVEN: that worker i gets `interrupts[i]`. With a wrong
  /// one, a wake may wait until the sleep of up to 100 ms ends by itself. `lion/tests/wakes_end_sleeps.rs` tests that. Each queue gets space for `room` tasks.
  pub fn for_all(interrupts: Vec<InterruptHandle>, room: usize) -> (r: Option<Vec<Seat>>)
    ensures
      r is Some <==> interrupts@.len() <= 0x1_0000,
      r matches Some(seats) ==> seats@.len() == interrupts@.len()
        && forall |i: int| 0 <= i < seats@.len() ==> (#[trigger] seats@[i]).number() == i,
  {
    let n = interrupts.len();
    if n > 0x1_0000 { return None; }
    let tracked (source, unnamed) = IdSource::new();
    let mut workers: Vec<Arc<WakeCtx>> = Vec::with_capacity(n);
    let mut tokens: Vec<Tracked<ExecutorTokens>> = Vec::with_capacity(n);
    for i in 0..n
      invariant
        n == interrupts@.len() && n <= 0x1_0000,
        workers@.len() == i && tokens@.len() == i,
        forall |j: int| 0 <= j < i ==> {
          let ids = (#[trigger] workers@[j]).ids();
          ids.worker == j && ids.tasks == source.id() && tokens@[j]@.wf(ids)
        },
    {
      let (ctx, own) = WakeCtx::new(interrupts[i].clone(), i as u16, room, Tracked(&source));
      workers.push(Arc::new(ctx));
      tokens.push(own);
    }
    let mut ctxs: Vec<Arc<WakeCtx>> = Vec::with_capacity(n);
    for i in 0..n
      invariant
        n == workers@.len(),
        ctxs@.len() == i,
        forall |j: int| 0 <= j < i ==> (#[trigger] ctxs@[j]).ids() == workers@[j].ids(),
    {
      ctxs.push(workers[i].clone());
    }
    let ghost ids = RuntimeIds { tasks: source.id(), workers: Seq::new(workers@.len(), |i: int| workers@[i].ids()) };
    let table = Arc::new(Table { workers, name: Tracked(source.name_runtime(unnamed, ids)) });
    let ghost all = table.ids();
    assert forall |j: int| 0 <= j < n implies #[trigger] all.of(j) == Some(ctxs@[j].ids()) by {
      assert(table.workers@[j].ids().worker == j);
    }
    // From the last to the first, as both are taken from the end.
    let mut seats: Vec<Seat> = Vec::with_capacity(n);
    let mut i = n;
    while i > 0
      invariant
        i <= n <= 0x1_0000,
        table.ids() == all,
        ctxs@.len() == i && tokens@.len() == i && seats@.len() == n - i,
        forall |j: int| 0 <= j < i ==> #[trigger] all.of(j) == Some(ctxs@[j].ids()),
        forall |j: int| 0 <= j < i ==> tokens@[j]@.wf((#[trigger] ctxs@[j]).ids()),
        forall |j: int| 0 <= j < n - i ==> (#[trigger] seats@[j]).number() == n - 1 - j,
      decreases i,
    {
      i = i - 1;
      assert(all.of(i as int) == Some(ctxs@[i as int].ids()));
      let ctx = ctxs.pop().unwrap();
      let tokens = tokens.pop().unwrap();
      let me = WorkerRef { table: table.clone(), worker: i as u16 };
      seats.push(Seat { me, ctx, tokens });
    }
    seats.reverse();
    Some(seats)
  }
}

}

impl WorkerRef {
  pub fn is_same(&self, other: &Self) -> bool {
    Arc::ptr_eq(&self.table, &other.table) && self.worker == other.worker
  }
}

impl WorkerRef {
  /// TRIAL. This thread runs the worker from now on.
  pub(crate) fn say_here(&self) {
    crate::tls::set_worker_here(Arc::as_ptr(&self.table), self.worker);
  }
}
