#![cfg_attr(verus_keep_ghost, verus::trusted)]
//! How a task ends, as whoever waits for it sees it. The executor only polls a `Joined`, whose
//! poll never panics and is `Ready` also for a task that panicked or was aborted: so to the
//! proofs, such a task has finished. The idea is upstream's (a2c8fc8, Shuai Mu).

use std::any::Any;
use std::fmt;
use std::future::Future;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::pin::Pin;
use std::sync::atomic::{fence, AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, MutexGuard, OnceLock};
use std::task::{Context, Poll, Wake, Waker};
use crate::tls;

/// Names a task as long as it runs or a handle to it exists. Later tasks may have the same one.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Id(pub(crate) usize);

impl fmt::Display for Id {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    self.0.fmt(f)
  }
}

type PanicPayload = Box<dyn Any + Send + 'static>;

/// Why a task has no output.
pub struct JoinError {
  id: Id,
  /// The panic, or `None` if the task was aborted or its runtime went away. The mutex makes
  /// this `Sync`, which `std::io::Error::other` needs.
  panic: Option<Mutex<PanicPayload>>,
}

impl JoinError {
  pub fn is_cancelled(&self) -> bool {
    self.panic.is_none()
  }

  pub fn is_panic(&self) -> bool {
    self.panic.is_some()
  }

  /// What the task panicked with. Panics if it did not.
  #[track_caller]
  pub fn into_panic(self) -> PanicPayload {
    self.try_into_panic().expect("`JoinError` reason is not a panic.")
  }

  pub fn try_into_panic(self) -> Result<PanicPayload, JoinError> {
    match self.panic {
      Some(payload) => Ok(payload.into_inner().unwrap_or_else(|e| e.into_inner())),
      None => Err(self),
    }
  }

  pub fn id(&self) -> Id {
    self.id
  }

  fn message(&self) -> Option<String> {
    let payload = lock(self.panic.as_ref()?);
    payload.downcast_ref::<String>().cloned()
      .or_else(|| payload.downcast_ref::<&'static str>().map(|s| s.to_string()))
  }
}

impl fmt::Display for JoinError {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    match (self.is_panic(), self.message()) {
      (false, _) => write!(f, "task {} was cancelled", self.id),
      (true, Some(message)) => write!(f, "task {} panicked with message {message:?}", self.id),
      (true, None) => write!(f, "task {} panicked", self.id),
    }
  }
}

impl fmt::Debug for JoinError {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    match (self.is_panic(), self.message()) {
      (false, _) => write!(f, "JoinError::Cancelled({:?})", self.id),
      (true, Some(message)) => write!(f, "JoinError::Panic({:?}, {message:?}, ...)", self.id),
      (true, None) => write!(f, "JoinError::Panic({:?}, ...)", self.id),
    }
  }
}

impl std::error::Error for JoinError {}

impl From<JoinError> for std::io::Error {
  fn from(e: JoinError) -> Self {
    std::io::Error::other(e)
  }
}

enum Stage<T> {
  /// With the waker of whoever waits for the task.
  Running(Option<Waker>),
  Done(Result<T, JoinError>),
  /// The `JoinHandle` was dropped, or gave the result out.
  Detached,
}

/// What a task and its handles share. An output is here only while the `JoinHandle` exists, so
/// the output never goes to a thread that the `JoinHandle` could not go to.
pub(crate) struct Shared<T> {
  id: AtomicUsize,
  aborted: AtomicBool,
  finished: AtomicBool,
  stage: Mutex<Stage<T>>,
}

/// No code of the task, and no wake, runs under a lock of this file.
fn lock<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
  mutex.lock().unwrap_or_else(|e| e.into_inner())
}

/// Runs what may panic but has nobody to tell. Leaks the panic: dropping it could panic too.
pub fn contain(f: impl FnOnce()) {
  if let Err(payload) = catch_unwind(AssertUnwindSafe(f)) {
    std::mem::forget(payload);
  }
}

impl<T> Shared<T> {
  pub(crate) fn new() -> Arc<Self> {
    let shared = Arc::new(Shared {
      id: AtomicUsize::new(0),
      aborted: AtomicBool::new(false),
      finished: AtomicBool::new(false),
      stage: Mutex::new(Stage::Running(None)),
    });
    shared.id.store(Arc::as_ptr(&shared) as usize, Ordering::Relaxed);
    shared
  }

  /// Names the task by the address that its waker has, by which it knows itself when it runs. To
  /// be called before the task can run. Else its ID is the address of this, see `Named`.
  pub(crate) fn name_after(&self, task: &Waker) {
    self.id.store(task.data() as usize, Ordering::Relaxed);
  }

  pub(crate) fn id(&self) -> usize {
    self.id.load(Ordering::Relaxed)
  }

  pub(crate) fn handle(self: Arc<Self>, task: Option<Waker>) -> JoinHandle<T> {
    JoinHandle { shared: self, task }
  }

  fn cancelled(&self) -> JoinError {
    JoinError { id: Id(self.id()), panic: None }
  }

  fn panicked(&self, payload: PanicPayload) -> JoinError {
    JoinError { panic: Some(Mutex::new(payload)), ..self.cancelled() }
  }

  fn finish(&self, result: Result<T, JoinError>) {
    let mut stage = lock(&self.stage);
    self.finished.store(true, Ordering::Release);
    if let Stage::Running(waker) = &mut *stage {
      let waker = waker.take();
      *stage = Stage::Done(result);
      drop(stage);
      contain(|| if let Some(waker) = waker { waker.wake() });
    } else {
      drop(stage);
      contain(|| drop(result));
    }
  }

  /// Runs a blocking closure, unless it was aborted before.
  pub(crate) fn run(&self, f: impl FnOnce() -> T) {
    let result = if self.aborted.load(Ordering::Acquire) {
      contain(|| drop(f));
      Err(self.cancelled())
    } else {
      catch_unwind(AssertUnwindSafe(f)).map_err(|payload| self.panicked(payload))
    };
    self.finish(result);
  }
}

/// A task's future with where its output goes. Like the future, it is never moved once polled.
pub(crate) struct Joined<F: Future> {
  /// `None` once finished.
  future: Option<F>,
  shared: Arc<Shared<F::Output>>,
  /// A clone of the runtime's, which counts the tasks that have not finished.
  pub(crate) alive: Option<Arc<()>>,
}

impl<F: Future> Joined<F> {
  pub(crate) fn new(future: F, shared: Arc<Shared<F::Output>>) -> Self {
    Joined { future: Some(future), shared, alive: None }
  }

  /// Drops the future where it is, then tells the handle.
  fn end(&mut self, result: Result<F::Output, JoinError>) {
    let result = match catch_unwind(AssertUnwindSafe(|| self.future = None)) {
      Ok(()) => result,
      Err(payload) => {
        contain(|| drop(result));
        Err(self.shared.panicked(payload))
      }
    };
    self.alive = None;
    self.shared.finish(result);
  }
}

impl<F: Future> Future for Joined<F> {
  type Output = ();

  fn poll(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<()> {
    // SAFETY: `future` is only polled where it is, and dropped there by `end`.
    let this = unsafe { self.get_unchecked_mut() };
    let result = if this.shared.aborted.load(Ordering::Acquire) {
      Err(this.shared.cancelled())
    } else {
      let future = this.future.as_mut().expect("polled a finished task");
      let future = unsafe { Pin::new_unchecked(future) };
      match catch_unwind(AssertUnwindSafe(|| future.poll(cx))) {
        Ok(Poll::Pending) => return Poll::Pending,
        Ok(Poll::Ready(output)) => Ok(output),
        Err(payload) => Err(this.shared.panicked(payload)),
      }
    };
    this.end(result);
    Poll::Ready(())
  }
}

impl<F: Future> Drop for Joined<F> {
  /// The runtime went away before the task finished.
  fn drop(&mut self) {
    if self.future.is_some() {
      self.end(Err(self.shared.cancelled()));
    }
  }
}

/// The future of a task that stays on its runtime's thread.
pub(crate) struct OnOwnThread<F>(pub(crate) F);

/// SAFETY: `ExecutorHandle::start_local` makes a task of it on the runtime's thread. That thread
/// alone polls and drops the futures of the runtime's tasks, also of those that never started:
/// a `Runtime` is not `Send`, and it has the only receiver of new tasks.
unsafe impl<F> Send for OnOwnThread<F> {}

impl<F: Future> Future for OnOwnThread<F> {
  type Output = F::Output;

  fn poll(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<F::Output> {
    // SAFETY: the field is never moved.
    unsafe { self.map_unchecked_mut(|s| &mut s.0) }.poll(cx)
  }
}

/// A task whose handle was there before its memory, so that the ID is not the task's address.
pub(crate) struct Named<F> {
  pub(crate) id: usize,
  pub(crate) task: F,
}

impl<F: Future> Future for Named<F> {
  type Output = F::Output;

  fn poll(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<F::Output> {
    // SAFETY: `task` is never moved. `self.id` would borrow all of `self`, also what `task` has
    // borrowed of itself.
    let this = unsafe { self.get_unchecked_mut() };
    let _name = tls::name_current_task(this.id);
    unsafe { Pin::new_unchecked(&mut this.task) }.poll(cx)
  }
}

/// Wakes a task that may not have started yet. If it has not, its first poll comes anyway.
///
/// `abort` notes that the task is to end, then looks for the task; the start sets the task, whose
/// first poll then looks at that note. The fences order these: at least one of both sees the other.
#[derive(Default)]
pub(crate) struct LateWaker(OnceLock<Waker>);

impl LateWaker {
  /// Before the task can run.
  pub(crate) fn set(&self, task: &Waker) {
    let _ = self.0.set(task.clone());
    fence(Ordering::SeqCst);
  }
}

impl Wake for LateWaker {
  fn wake(self: Arc<Self>) {
    fence(Ordering::SeqCst);
    if let Some(task) = self.0.get() {
      task.wake_by_ref();
    }
  }
}

/// Waits for a task. Dropping it lets the task run on.
pub struct JoinHandle<T> {
  shared: Arc<Shared<T>>,
  /// `None` for a blocking closure.
  task: Option<Waker>,
}

impl<T> JoinHandle<T> {
  /// Asks for the task's future to be dropped, on its own thread, when its turn comes. The
  /// handle then gives a cancelled `JoinError`. Does nothing to a finished task, or to a
  /// blocking closure that has started.
  pub fn abort(&self) {
    abort(&self.shared.aborted, &self.task);
  }

  pub fn is_finished(&self) -> bool {
    self.shared.finished.load(Ordering::Acquire)
  }

  /// Wakes `waker` when the task has finished, at once if it has already.
  pub fn wake_when_finished(&mut self, waker: Waker) {
    let mut stage = lock(&self.shared.stage);
    if let Stage::Running(old) = &mut *stage {
      let old = old.replace(waker);
      drop(stage);
      drop(old);
    } else {
      drop(stage);
      waker.wake();
    }
  }

  pub fn id(&self) -> Id {
    Id(self.shared.id())
  }
}

impl<T: 'static> JoinHandle<T> {
  pub fn abort_handle(&self) -> AbortHandle {
    AbortHandle { shared: self.shared.clone(), task: self.task.clone() }
  }
}

fn abort(aborted: &AtomicBool, task: &Option<Waker>) {
  // Before the wake: the poll that follows it must see this.
  aborted.store(true, Ordering::Release);
  if let Some(task) = task {
    task.wake_by_ref();
  }
}

impl<T> Future for JoinHandle<T> {
  type Output = Result<T, JoinError>;

  #[track_caller]
  fn poll(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Self::Output> {
    // Declared before the lock is taken, so dropped after it is released.
    let mut own = None;
    let mut stage = lock(&self.shared.stage);
    if matches!(&*stage, Stage::Running(waker) if !waker.as_ref().is_some_and(|w| w.will_wake(cx.waker()))) {
      // Not under the lock: this can run any code.
      drop(stage);
      own = Some(cx.waker().clone());
      stage = lock(&self.shared.stage);
      if let Stage::Running(waker) = &mut *stage {
        std::mem::swap(waker, &mut own);
      }
    }
    match &mut *stage {
      Stage::Running(_) => Poll::Pending,
      Stage::Done(_) => match std::mem::replace(&mut *stage, Stage::Detached) {
        Stage::Done(result) => Poll::Ready(result),
        _ => unreachable!(),
      },
      Stage::Detached => {
        drop(stage);
        panic!("JoinHandle polled after completion")
      }
    }
  }
}

impl<T> Drop for JoinHandle<T> {
  fn drop(&mut self) {
    // Dropped after the lock: it may be the task's output.
    let _old = std::mem::replace(&mut *lock(&self.shared.stage), Stage::Detached);
  }
}

impl<T> fmt::Debug for JoinHandle<T> {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    f.debug_struct("JoinHandle").field("id", &self.id()).finish()
  }
}

trait AnyShared {
  fn flags(&self) -> (&AtomicUsize, &AtomicBool, &AtomicBool);
}

impl<T> AnyShared for Shared<T> {
  fn flags(&self) -> (&AtomicUsize, &AtomicBool, &AtomicBool) {
    (&self.id, &self.aborted, &self.finished)
  }
}

/// Can abort a task but not wait for it.
#[derive(Clone)]
pub struct AbortHandle {
  shared: Arc<dyn AnyShared>,
  task: Option<Waker>,
}

/// It reaches only the flags. If it is the last to go, the `JoinHandle` is gone, and so there is
/// no output in `shared` whose type may have to stay on one thread.
unsafe impl Send for AbortHandle {}
unsafe impl Sync for AbortHandle {}

impl AbortHandle {
  pub fn abort(&self) {
    abort(self.shared.flags().1, &self.task);
  }

  pub fn is_finished(&self) -> bool {
    self.shared.flags().2.load(Ordering::Acquire)
  }

  pub fn id(&self) -> Id {
    Id(self.shared.flags().0.load(Ordering::Relaxed))
  }
}

impl fmt::Debug for AbortHandle {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    f.debug_struct("AbortHandle").field("id", &self.id()).finish()
  }
}

#[cfg(test)]
mod tests {
  use super::*;

  /// Polls the handle in its `wake`, as an executor may that runs what is woken at once.
  #[derive(Default)]
  struct PollsNow {
    handle: Mutex<Option<JoinHandle<i32>>>,
    result: Mutex<Option<Result<i32, JoinError>>>,
  }

  impl Wake for PollsNow {
    fn wake(self: Arc<Self>) {
      let mut handle = lock(&self.handle).take().unwrap();
      let Poll::Ready(result) = Pin::new(&mut handle).poll(&mut Context::from_waker(Waker::noop()))
      else { panic!("woken too early") };
      *lock(&self.result) = Some(result);
    }
  }

  #[test]
  fn a_waker_may_poll_the_handle_at_once() {
    for completes in [true, false] {
      let (ended, end) = std::sync::mpsc::channel();
      std::thread::spawn(move || {
        let shared = Shared::new();
        let mut task = Box::pin(Joined::new(std::future::ready(7), shared.clone()));
        let mut handle = shared.handle(None);
        let polls = Arc::new(PollsNow::default());
        let waker = polls.clone().into();
        assert!(Pin::new(&mut handle).poll(&mut Context::from_waker(&waker)).is_pending());
        *lock(&polls.handle) = Some(handle);
        if completes {
          assert!(task.as_mut().poll(&mut Context::from_waker(Waker::noop())).is_ready());
        }
        drop(task);
        let result = lock(&polls.result).take().unwrap();
        ended.send(result.ok()).unwrap();
      });
      let result = end.recv_timeout(std::time::Duration::from_secs(10)).expect("deadlock or panic");
      assert_eq!(result, completes.then_some(7));
    }
  }

  /// The order alone, without a runtime, for Miri with many seeds.
  #[test]
  fn an_abort_during_the_start_is_not_lost() {
    struct Note(AtomicBool);
    impl Wake for Note {
      fn wake(self: Arc<Self>) {
        self.0.store(true, Ordering::Relaxed);
      }
    }
    for _ in 0..20 {
      let (late, note) = (Arc::new(LateWaker::default()), Arc::new(Note(AtomicBool::new(false))));
      let aborted = Arc::new(AtomicBool::new(false));
      let aborting = std::thread::spawn({
        let (late, aborted) = (late.clone(), aborted.clone());
        move || abort(&aborted, &Some(late.into()))
      });
      late.set(&note.clone().into());
      let first_poll_sees_it = aborted.load(Ordering::Acquire);
      aborting.join().unwrap();
      assert!(first_poll_sees_it || note.0.load(Ordering::Relaxed));
    }
  }
}
