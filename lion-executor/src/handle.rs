//! A handle to a runtime, and which runtime is the current one.

use lion_reactor::clock::{Clock, ClockGuard};
use lion_reactor::{Reactor, ReactorGuard};
use std::cell::{Cell, RefCell};
use std::fmt;
use std::future::Future;
use std::marker::PhantomData;
use std::pin::pin;
use std::mem::ManuallyDrop;
use std::ptr::null;
use std::rc::Rc;
use std::sync::{Arc, Mutex, PoisonError};
use std::task::{Poll, Waker};
use std::thread::ThreadId;
use crate::collections::MpscSender;
use crate::types::join_handle::{Joined, LateWaker, Named, OnOwnThread, Shared};
use crate::types::{self, waker_of, Duration, JoinHandle, NewTask, TaskContext, WakeCtx};
use crate::blocking::Pool;
use crate::{stealing, tls, Group, RuntimeBuilder};

thread_local! {
  /// Without a destructor, so that `spawn` works in those of other thread-locals. `EnterGuard` drops it.
  static CURRENT: RefCell<Option<ManuallyDrop<Current>>> = const { RefCell::new(None) };
}

struct Current {
  handle: ExecutorHandle,
  /// `None` if this thread has no reactor for timers and sockets.
  host: Option<Host>,
}

/// Whose reactor the timers and sockets of a thread use. Not always the current handle's: in
/// `block_on` of a runtime with several threads on a worker, it is the worker's.
#[derive(Clone)]
pub(crate) struct Host {
  /// Of the executor on this thread, or, where a `StealingRuntime` uses it, of its own.
  pub(crate) ctx: Arc<WakeCtx>,
  pub(crate) group: Option<Group>,
  pub(crate) reactor: Rc<RefCell<Reactor>>,
}

/// Whether a runtime runs its tasks on the thread that calls `block_on`, or on several.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum RuntimeFlavor {
  CurrentThread,
  MultiThread,
}

/// What the parts of a runtime have in common: the one of `block_on` and those of its workers.
#[derive(Debug)]
pub struct Whole {
  n_workers: usize,
  name: Option<String>,
  /// `Inner::alive` of each part.
  alive: Mutex<Vec<Arc<()>>>,
}

impl Whole {
  /// For the `RuntimeBuilder` of each part.
  pub fn new(n_workers: usize, name: Option<String>) -> Arc<Self> {
    Arc::new(Whole { n_workers, name, alive: Mutex::default() })
  }

  fn new_part(&self) -> Arc<()> {
    let alive = Arc::new(());
    self.alive.lock().unwrap_or_else(PoisonError::into_inner).push(alive.clone());
    alive
  }
}

/// Counts of a runtime, taken when asked for.
#[derive(Clone, Debug)]
pub struct RuntimeMetrics(Arc<Whole>);

impl RuntimeMetrics {
  /// The thread that calls `block_on` counts only if it is the only one.
  pub fn num_workers(&self) -> usize {
    self.0.n_workers
  }

  /// Tasks that have not finished.
  pub fn num_alive_tasks(&self) -> usize {
    let parts = self.0.alive.lock().unwrap_or_else(PoisonError::into_inner);
    // Besides the tasks, `Whole` and the part itself have one, or only `Whole` once the part is gone.
    parts.iter().map(|part| Arc::strong_count(part).saturating_sub(2)).sum()
  }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct RuntimeId(Group);

impl fmt::Display for RuntimeId {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    self.0.fmt(f)
  }
}

/// Refers to a runtime from any thread. Does not keep it running.
#[derive(Clone)]
pub struct ExecutorHandle {
  inner: Arc<Inner>,
  /// The runtime that `spawn` means, if another one. Only for calls on this handle itself: where it
  /// is entered, `spawn` means `inner`.
  spawns_on: Option<Arc<Inner>>,
}

struct Inner {
  tasks: Tasks,
  clock: Arc<Clock>,
  pool: Arc<Pool>,
  group: Option<Group>,
  id: RuntimeId,
  whole: Arc<Whole>,
  /// Each unfinished task has a clone.
  alive: Arc<()>,
}

/// Who runs the tasks.
enum Tasks {
  OneThread(OneThread),
  Stealing(Arc<stealing::Shared>),
}

struct OneThread {
  injection_queue: MpscSender<NewTask>,
  ctx: Arc<WakeCtx>,
  reactor: OwnReactor,
}

impl Inner {
  fn one_thread(&self) -> Option<&OneThread> {
    match &self.tasks {
      Tasks::OneThread(runtime) => Some(runtime),
      Tasks::Stealing(_) => None,
    }
  }
}

/// The runtime's reactor, for its own thread only.
struct OwnReactor {
  thread: ThreadId,
  /// Null once the runtime is gone. Until then, the runtime has an `Rc` with this address.
  ptr: Cell<*const RefCell<Reactor>>,
}

/// `ptr` is only used on `thread`.
unsafe impl Send for OwnReactor {}
unsafe impl Sync for OwnReactor {}

impl OwnReactor {
  fn get(&self) -> Option<Rc<RefCell<Reactor>>> {
    if tls::thread_id() != self.thread || self.ptr.get().is_null() {
      return None;
    }
    // SAFETY: from `Rc::as_ptr`, and the runtime still has its `Rc`.
    unsafe {
      Rc::increment_strong_count(self.ptr.get());
      Some(Rc::from_raw(self.ptr.get()))
    }
  }
}

impl ExecutorHandle {
  /// On the runtime's thread. `close` must be called before the runtime drops `reactor`.
  pub(crate) fn new(
    injection_queue: MpscSender<NewTask>,
    ctx: Arc<WakeCtx>,
    reactor: &Rc<RefCell<Reactor>>,
    clock: Arc<Clock>,
    pool: Arc<Pool>,
    group: Option<Group>,
    whole: Arc<Whole>,
  ) -> Self {
    let reactor = OwnReactor { thread: tls::thread_id(), ptr: Cell::new(Rc::as_ptr(reactor)) };
    Self::with_tasks(Tasks::OneThread(OneThread { injection_queue, ctx, reactor }), clock, pool, group, whole)
  }

  /// `clock` must not be one that can pause: nothing here sets it forward.
  pub(crate) fn stealing(shared: Arc<stealing::Shared>, clock: Arc<Clock>, pool: Arc<Pool>, group: Group, whole: Arc<Whole>) -> Self {
    Self::with_tasks(Tasks::Stealing(shared), clock, pool, Some(group), whole)
  }

  fn with_tasks(tasks: Tasks, clock: Arc<Clock>, pool: Arc<Pool>, group: Option<Group>, whole: Arc<Whole>) -> Self {
    let (id, alive) = (RuntimeId(group.unwrap_or_default()), whole.new_part());
    ExecutorHandle { inner: Arc::new(Inner { tasks, clock, pool, group, id, whole, alive }), spawns_on: None }
  }

  /// As this one, but tasks of its `spawn` go to `other`.
  pub fn spawning_on(&self, other: &Self) -> Self {
    ExecutorHandle { inner: self.inner.clone(), spawns_on: Some(other.inner.clone()) }
  }

  fn without_other(inner: &Arc<Inner>) -> Self {
    ExecutorHandle { inner: inner.clone(), spawns_on: None }
  }

  /// On the runtime's thread.
  pub(crate) fn close(&self) {
    if let Some(runtime) = self.inner.one_thread() {
      runtime.reactor.ptr.set(null());
    }
  }

  /// The same for all handles of a runtime, also with several threads. No later runtime has it.
  pub fn id(&self) -> RuntimeId {
    self.inner.id
  }

  /// As given to the builder.
  pub fn name(&self) -> Option<&str> {
    self.inner.whole.name.as_deref()
  }

  /// Of the whole runtime, also with several threads.
  pub fn metrics(&self) -> RuntimeMetrics {
    RuntimeMetrics(self.inner.whole.clone())
  }

  pub fn runtime_flavor(&self) -> RuntimeFlavor {
    if self.inner.group.is_some() { RuntimeFlavor::MultiThread } else { RuntimeFlavor::CurrentThread }
  }

  /// The runtime that runs the caller, or that the caller entered. Panics if there is none.
  #[track_caller]
  pub fn current() -> Self {
    match Self::try_current() {
      Ok(handle) => handle,
      Err(e) => panic!("{e}"),
    }
  }

  pub fn try_current() -> Result<Self, TryCurrentError> {
    CURRENT.with_borrow(|c| c.as_ref().map(|c| c.handle.clone())).ok_or(TryCurrentError(()))
  }

  /// While the guard lives, `spawn` means this runtime. So do timers and sockets on the
  /// runtime's own thread; on other threads they panic, unlike Tokio's. A `StealingRuntime` has no
  /// own thread.
  pub fn enter(&self) -> EnterGuard<'_> {
    self.enter_with(self.own_host())
  }

  /// On the runtime's thread.
  fn own_host(&self) -> Option<Host> {
    let runtime = self.inner.one_thread()?;
    let reactor = runtime.reactor.get()?;
    Some(Host { ctx: runtime.ctx.clone(), group: self.inner.group, reactor })
  }

  /// With the reactor of `runtime`, which is on this thread.
  pub(crate) fn enter_on(&self, runtime: &Self) -> EnterGuard<'_> {
    self.enter_with(runtime.own_host())
  }

  pub(crate) fn enter_with(&self, host: Option<Host>) -> EnterGuard<'_> {
    let reactor = host.as_ref().map(|host| host.reactor.clone());
    let previous = swap_current(Some(Current { handle: Self::without_other(&self.inner), host }));
    let _clock = ClockGuard::new(self.inner.clock.clone());
    EnterGuard { previous, _reactor: ReactorGuard::new(reactor), _clock, _handle: PhantomData }
  }

  pub fn spawn<T: Send + 'static>(&self, future: impl Future<Output = T> + Send + 'static) -> JoinHandle<T> {
    if let Some(other) = &self.spawns_on {
      return Self::without_other(other).spawn(future);
    }
    let shared = Shared::new();
    let task = self.start(self.count(Joined::new(future, shared.clone())), |task| shared.name_after(task));
    shared.handle(Some(task))
  }

  fn count<F: Future>(&self, mut task: Joined<F>) -> Joined<F> {
    task.alive = Some(self.inner.alive.clone());
    task
  }

  /// Returns the task's waker. `note` gets it before the task can run.
  fn start(&self, future: impl Future<Output = ()> + Send + 'static, note: impl FnOnce(&Waker)) -> Waker {
    let runtime = match &self.inner.tasks {
      Tasks::OneThread(runtime) => runtime,
      Tasks::Stealing(shared) => return shared.spawn(future, note),
    };
    let task = NewTask::new(future, runtime.ctx.clone());
    let waker = waker_of(task.task());
    note(&waker);
    runtime.injection_queue.send(task);
    runtime.ctx.interrupt();
    waker
  }

  /// For futures that are not `Send`. Panics if called on another thread than the runtime's.
  /// The idea is upstream's (c91784a, Shuai Mu).
  #[track_caller]
  pub fn spawn_local<F: Future<Output: 'static> + 'static>(&self, future: F) -> JoinHandle<F::Output> {
    let shared = Shared::new();
    let task = self.start_local(self.count(Joined::new(future, shared.clone())), |task| shared.name_after(task));
    shared.handle(Some(task))
  }

  #[track_caller]
  fn start_local(&self, future: impl Future<Output = ()> + 'static, note: impl FnOnce(&Waker)) -> Waker {
    assert!(self.is_here(), "`spawn_local` on another thread than the runtime's");
    self.start(OnOwnThread(future), note)
  }

  /// Whether this is the thread of the runtime. A `StealingRuntime` has none.
  pub fn is_here(&self) -> bool {
    self.inner.one_thread().is_some_and(|runtime| tls::thread_id() == runtime.reactor.thread)
  }

  /// As `spawn_local`, but the task starts when the closure is called.
  pub fn spawn_local_later<F: Future<Output: 'static> + 'static>(
    future: F,
  ) -> (JoinHandle<F::Output>, impl FnOnce(&Self) + 'static) {
    let (shared, waker) = (Shared::new(), Arc::new(LateWaker::default()));
    let id = shared.id();
    let joined = Joined::new(future, shared.clone());
    let handle = shared.handle(Some(waker.clone().into()));
    (handle, move |runtime: &Self| {
      runtime.start_local(Named { id, task: runtime.count(joined) }, |task| waker.set(task));
    })
  }

  pub fn spawn_blocking<F, R>(&self, f: F) -> JoinHandle<R>
  where
    F: FnOnce() -> R + Send + 'static,
    R: Send + 'static,
  {
    let handle = self.clone();
    let ctx = self.inner.one_thread().map(|runtime| runtime.ctx.clone());
    let busy = self.inner.clock.busy(move || if let Some(ctx) = &ctx { ctx.interrupt() });
    self.inner.pool.spawn(busy, move || {
      let _guard = handle.enter();
      f()
    })
  }

  /// Runs `future` on this thread, which it blocks. What it spawns goes to this runtime.
  ///
  /// On a thread of the runtime, also inside a task or another such call, its timers and sockets go to
  /// that thread's reactor, and work on after this call. The thread's tasks do not run meanwhile.
  /// But if their timers come first, a paused clock goes to those too, as in `Runtime::block_on`.
  ///
  /// Elsewhere, and in a waker that runs inside a park, they go to a new reactor that ends with this
  /// call; the runtime's workers can take the sockets over. So it is on a worker after `enter` on
  /// `Runtime::handle`: then sockets of the worker get no events during the call.
  ///
  /// Panics on a thread that polls something of a `StealingRuntime`, unless inside `block_in_place`.
  pub fn block_on<F: Future>(&self, future: F) -> F::Output {
    stealing::assert_may_block();
    if let Some(host) = self.host() {
      return self.block_on_inside(host, future);
    }
    let mut builder = RuntimeBuilder::new();
    if let Some(group) = self.inner.group {
      builder = builder.group(group, false);
    }
    builder.build().expect("failed to create a reactor").block_on_as(self, future)
  }
}

impl ExecutorHandle {
  /// A reactor on this thread that `block_on` can use: this runtime's own, or the one that timers and
  /// sockets use now, if it belongs to the same runtime. Not while a park borrows the reactor.
  ///
  /// Its timers have this runtime's clock, or the clocks cannot pause, so they agree.
  fn host(&self) -> Option<Host> {
    let host = self.own_host().or_else(|| {
      CURRENT.with_borrow(|current| {
        let Current { handle, host } = current.as_deref()?;
        let host = host.as_ref()?;
        // The second: in a `block_on` of this handle on a thread that is not the runtime's.
        let is_part = self.inner.group.is_some() && self.inner.group == host.group;
        (is_part || Arc::ptr_eq(&self.inner, &handle.inner)).then(|| host.clone())
      })
    })?;
    let is_free = host.reactor.try_borrow_mut().is_ok();
    is_free.then_some(host)
  }

  /// As `Runtime::block_on`, but parks the reactor of `host`, which is on this thread. The executor
  /// there may be polling the task that calls this, so its tasks have to wait.
  ///
  /// The order is `Executor::park`'s: reset the interrupt, look for wakes, park. A wake from another
  /// thread interrupts `host`, so it comes before the reset, and the park does not sleep, or it
  /// ends the park. A wake or yield on this thread sets the flag of `tls`. Wakes of the tasks of `host` stay
  /// in its queues.
  fn block_on_inside<F: Future>(&self, host: Host, future: F) -> F::Output {
    let ctx = host.ctx.clone();
    // Dropped last: the future's destructor may wake too.
    let _flags = SetFlagsAgain(&ctx);
    let mut reactor = types::Reactor::from_shared(host.reactor.clone());
    let _guard = self.enter_with(Some(host));
    let mut future = pin!(future);
    let task = NewTask::new(std::future::ready(()), ctx.clone()).into_block_on();
    loop {
      tls::set_block_on_woken(false);
      if let Poll::Ready(result) = future.as_mut().poll(&mut TaskContext::enter(&task).context()) {
        return result;
      }
      let was_interrupted = ctx.interrupt.reset();
      let may_sleep = !was_interrupted && !tls::take_block_on_woken();
      reactor.flush_pending_deregister();
      reactor.park(Some(Duration::from_millis(if may_sleep { 100 } else { 0 })));
    }
  }
}

/// `block_on_inside` takes two flags that may have been for whoever polls the task around it.
/// When it ends, also by a panic, this sets both again, so that nobody sleeps on a lost one:
/// - the interrupt: another thread woke a task of the runtime. While other tasks are ready, the
///   executor looks at what other threads woke only after an interrupt;
/// - `tls`'s: the future of an outer `block_on` was woken, which is in no queue.
///
/// One that was not set costs its owner one more turn, but no system call.
struct SetFlagsAgain<'a>(&'a WakeCtx);

impl Drop for SetFlagsAgain<'_> {
  fn drop(&mut self) {
    self.0.interrupt();
    tls::set_block_on_woken(true);
  }
}

impl std::panic::UnwindSafe for ExecutorHandle {}
impl std::panic::RefUnwindSafe for ExecutorHandle {}

impl fmt::Debug for ExecutorHandle {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    f.debug_struct("Handle").finish_non_exhaustive()
  }
}

fn swap_current(current: Option<Current>) -> Option<Current> {
  CURRENT.replace(current.map(ManuallyDrop::new)).map(ManuallyDrop::into_inner)
}

/// Guards must be dropped in the reverse order in which they were made.
#[must_use]
pub struct EnterGuard<'a> {
  previous: Option<Current>,
  _reactor: ReactorGuard,
  _clock: ClockGuard,
  _handle: PhantomData<&'a ExecutorHandle>,
}

impl Drop for EnterGuard<'_> {
  fn drop(&mut self) {
    drop(swap_current(self.previous.take()));
  }
}

/// There is no current runtime.
#[derive(Debug)]
pub struct TryCurrentError(());

impl TryCurrentError {
  pub fn is_missing_context(&self) -> bool {
    true
  }
}

impl fmt::Display for TryCurrentError {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    f.write_str("there is no Lion runtime here: call this inside `block_on`, a task, or after `enter`")
  }
}

impl std::error::Error for TryCurrentError {}

#[cfg(test)]
mod tests {
  use super::*;
  use crate::Runtime;

  fn runtime(group: Option<Group>) -> Runtime {
    let builder = RuntimeBuilder::new().can_pause(false);
    group.map_or(RuntimeBuilder::new(), |group| builder.group(group, false)).build().unwrap()
  }

  fn hosts(handle: &ExecutorHandle, host: &Runtime) -> bool {
    handle.host().is_some_and(|found| Rc::ptr_eq(&found.reactor, &host.reactor))
  }

  fn on_another_thread<T: Send>(f: impl FnOnce() -> T + Send) -> T {
    std::thread::scope(|scope| scope.spawn(f).join().unwrap())
  }

  #[test]
  fn on_its_own_thread_a_handle_uses_its_reactor() {
    let (runtime, other) = (runtime(None), runtime(None));
    assert!(hosts(runtime.handle(), &runtime));
    runtime.block_on(async { assert!(hosts(runtime.handle(), &runtime)) });
    other.block_on(async { assert!(hosts(runtime.handle(), &runtime)) });
  }

  #[test]
  fn on_a_thread_of_its_group_a_handle_uses_the_current_reactor() {
    let group = Some(Group::new());
    let main = runtime(group);
    let handle = main.handle().clone();
    on_another_thread(|| {
      let worker = runtime(group);
      assert!(handle.host().is_none(), "not entered");
      worker.block_on(async {
        assert!(hosts(&handle, &worker));
        handle.block_on(async { assert!(hosts(&handle, &worker), "one level down") });
        let _guard = handle.enter();
        assert!(handle.host().is_none(), "entered: there is no current reactor");
      });
    });
  }

  #[test]
  fn on_a_plain_thread_a_second_level_uses_the_reactor_of_the_first() {
    for group in [None, Some(Group::new())] {
      let runtime = runtime(group);
      let handle = runtime.handle().clone();
      on_another_thread(|| {
        let reactor = || handle.host().map(|host| Rc::as_ptr(&host.reactor));
        handle.block_on(async {
          let first = reactor();
          assert!(first.is_some());
          handle.block_on(async { assert_eq!(reactor(), first) });
        });
        assert_eq!(reactor(), None);
      });
    }
  }

  #[test]
  fn elsewhere_a_handle_needs_a_new_reactor() {
    let handles = [None, Some(Group::new())].map(|group| {
      let runtime = runtime(group);
      let handle = runtime.handle().clone();
      (runtime, handle)
    });
    for (_, handle) in &handles {
      on_another_thread(|| {
        assert!(handle.host().is_none(), "a plain thread");
        let _guard = handle.enter();
        assert!(handle.host().is_none(), "as on a thread for blocking closures");
        for group in [None, Some(Group::new())] {
          runtime(group).block_on(async { assert!(handle.host().is_none(), "inside another runtime") });
        }
      });
    }
  }

  #[test]
  fn a_borrowed_reactor_or_one_that_is_gone_is_not_used() {
    let runtime = runtime(None);
    let handle = runtime.handle().clone();
    let borrow = runtime.reactor.borrow_mut();
    assert!(handle.host().is_none());
    drop(borrow);
    assert!(handle.host().is_some());
    drop(runtime);
    assert!(handle.host().is_none());
  }
}
