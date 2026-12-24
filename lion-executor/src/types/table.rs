//! All workers of a runtime, by number. Every task has a reference to this, so that a wake finds the queue of whoever owns the
//! task. A runtime of one thread has a table of one worker. Nothing here is trusted: that number i gives worker i is proven.

use lion_reactor::InterruptHandle;
use std::future::Future;
use std::sync::Arc;
use vstd::prelude::*;
use vstd::tokens::InstanceId;
use super::ids::IdSource;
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
  tasks: Ghost<InstanceId>,
}

impl Table {
  #[verifier::type_invariant]
  spec fn wf(self) -> bool {
    forall |i: int| 0 <= i < self.workers@.len() ==>
      (#[trigger] self.workers@[i]).ids().worker == i && self.workers@[i].ids().tasks == self.tasks@
  }

  pub closed spec fn ids(&self) -> RuntimeIds {
    RuntimeIds { tasks: self.tasks@, workers: Seq::new(self.workers@.len(), |i: int| self.workers@[i].ids()) }
  }

  #[inline(always)]
  pub fn worker(&self, w: u16) -> (r: &Arc<WakeCtx>)
    requires self.ids().of(w as WorkerId) is Some,
    ensures self.ids().of(w as WorkerId) == Some(r.ids()),
  {
    &self.workers[w as usize]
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

  pub(crate) fn into_parts(self) -> (r: (Arc<WakeCtx>, Tracked<ExecutorTokens>))
    ensures r.1@.wf(r.0.ids()),
  {
    proof { use_type_invariant(&self); }
    (self.ctx, self.tokens)
  }

  /// The seats of a new runtime, whose worker i has `interrupts[i]`. `None` if a `u16` cannot number them.
  pub fn for_all(interrupts: Vec<InterruptHandle>) -> (r: Option<Vec<Seat>>)
    ensures
      r is Some <==> interrupts@.len() <= 0x1_0000,
      r matches Some(seats) ==> seats@.len() == interrupts@.len(),
  {
    let n = interrupts.len();
    if n > 0x1_0000 { return None; }
    let tracked source = IdSource::new();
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
      let (ctx, own) = WakeCtx::new(interrupts[i].clone(), i as u16, Tracked(&source));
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
    let table = Arc::new(Table { workers, tasks: Ghost(source.id()) });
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
