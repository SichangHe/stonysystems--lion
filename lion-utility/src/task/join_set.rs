#![cfg_attr(verus_keep_ghost, verus::trusted)]
//! Many tasks to wait for, in the order in which they end. Behaves as Tokio's `JoinSet`.

use lion_executor::{AbortHandle, ExecutorHandle, Id, JoinError, JoinHandle};
use super::LocalSet;
use std::collections::{HashMap, VecDeque};
use std::fmt;
use std::future::{poll_fn, Future};
use std::pin::Pin;
use std::sync::{Arc, Mutex, MutexGuard};
use std::task::{Context, Poll, Wake, Waker};

/// Who ended and has not been reported yet.
#[derive(Default)]
struct Ended {
  keys: VecDeque<u64>,
  waker: Option<Waker>,
}

/// What the handle of the task at `key` wakes.
struct Entry {
  key: u64,
  ended: Arc<Mutex<Ended>>,
}

fn lock(ended: &Mutex<Ended>) -> MutexGuard<'_, Ended> {
  ended.lock().unwrap_or_else(|e| e.into_inner())
}

impl Wake for Entry {
  fn wake(self: Arc<Self>) {
    let mut ended = lock(&self.ended);
    ended.keys.push_back(self.key);
    let waker = ended.waker.take();
    drop(ended);
    if let Some(waker) = waker {
      waker.wake();
    }
  }
}

/// Dropping it aborts its tasks.
pub struct JoinSet<T> {
  tasks: HashMap<u64, JoinHandle<T>>,
  next_key: u64,
  ended: Arc<Mutex<Ended>>,
}

impl<T> JoinSet<T> {
  pub fn new() -> Self {
    JoinSet { tasks: HashMap::new(), next_key: 0, ended: Arc::default() }
  }

  /// How many tasks were not reported yet, ended or not.
  pub fn len(&self) -> usize {
    self.tasks.len()
  }

  pub fn is_empty(&self) -> bool {
    self.tasks.is_empty()
  }

  pub fn abort_all(&mut self) {
    self.tasks.values().for_each(JoinHandle::abort);
  }

  /// Forgets the tasks, which run on.
  pub fn detach_all(&mut self) {
    self.tasks.clear();
    lock(&self.ended).keys.clear();
  }
}

impl<T: 'static> JoinSet<T> {
  pub fn spawn(&mut self, future: impl Future<Output = T> + Send + 'static) -> AbortHandle
  where
    T: Send,
  {
    self.insert(lion_executor::spawn(future))
  }

  pub fn spawn_on(
    &mut self,
    future: impl Future<Output = T> + Send + 'static,
    handle: &ExecutorHandle,
  ) -> AbortHandle
  where
    T: Send,
  {
    self.insert(handle.spawn(future))
  }

  pub fn spawn_blocking(&mut self, f: impl FnOnce() -> T + Send + 'static) -> AbortHandle
  where
    T: Send,
  {
    self.insert(lion_executor::spawn_blocking(f))
  }

  /// See `spawn_local` of this module.
  #[track_caller]
  pub fn spawn_local(&mut self, future: impl Future<Output = T> + 'static) -> AbortHandle {
    self.insert(super::spawn_local(future))
  }

  pub fn spawn_local_on(&mut self, future: impl Future<Output = T> + 'static, set: &LocalSet) -> AbortHandle {
    self.insert(set.spawn_local(future))
  }

  fn insert(&mut self, mut task: JoinHandle<T>) -> AbortHandle {
    let abort = task.abort_handle();
    let key = self.next_key;
    self.next_key += 1;
    task.wake_when_finished(Arc::new(Entry { key, ended: self.ended.clone() }).into());
    self.tasks.insert(key, task);
    abort
  }

  /// The next task that ended, or `None` if there are no tasks. Cancel safe.
  pub async fn join_next(&mut self) -> Option<Result<T, JoinError>> {
    poll_fn(|cx| self.poll_join_next(cx)).await
  }

  pub async fn join_next_with_id(&mut self) -> Option<Result<(Id, T), JoinError>> {
    poll_fn(|cx| self.poll_join_next_with_id(cx)).await
  }

  /// `None` also if no task has ended.
  pub fn try_join_next(&mut self) -> Option<Result<T, JoinError>> {
    without_id(self.try_join_next_with_id())
  }

  pub fn try_join_next_with_id(&mut self) -> Option<Result<(Id, T), JoinError>> {
    loop {
      // A task that ended while `detach_all` ran may have left its key.
      let key = lock(&self.ended).keys.pop_front()?;
      let Some(mut task) = self.tasks.remove(&key) else { continue };
      let id = task.id();
      match Pin::new(&mut task).poll(&mut Context::from_waker(Waker::noop())) {
        Poll::Ready(result) => return Some(result.map(|output| (id, output))),
        Poll::Pending => unreachable!("a task woke its handle before it ended"),
      }
    }
  }

  pub fn poll_join_next(&mut self, cx: &mut Context<'_>) -> Poll<Option<Result<T, JoinError>>> {
    self.poll_join_next_with_id(cx).map(without_id)
  }

  pub fn poll_join_next_with_id(
    &mut self,
    cx: &mut Context<'_>,
  ) -> Poll<Option<Result<(Id, T), JoinError>>> {
    if self.tasks.is_empty() {
      return Poll::Ready(None);
    }
    // Before the look: a task that ends after it wakes this.
    // Cloned and dropped without the lock: both can run any code.
    let new = cx.waker().clone();
    let old = lock(&self.ended).waker.replace(new);
    drop(old);
    match self.try_join_next_with_id() {
      Some(result) => Poll::Ready(Some(result)),
      None => Poll::Pending,
    }
  }

  /// Aborts all tasks and waits until they ended.
  pub async fn shutdown(&mut self) {
    self.abort_all();
    while self.join_next().await.is_some() {}
  }

  /// The outputs of all tasks. If one panicked, this does too.
  pub async fn join_all(mut self) -> Vec<T> {
    let mut outputs = Vec::with_capacity(self.len());
    while let Some(result) = self.join_next().await {
      match result {
        Ok(output) => outputs.push(output),
        Err(e) if e.is_panic() => std::panic::resume_unwind(e.into_panic()),
        Err(e) => panic!("{e}"),
      }
    }
    outputs
  }
}

fn without_id<T>(result: Option<Result<(Id, T), JoinError>>) -> Option<Result<T, JoinError>> {
  result.map(|r| r.map(|(_, output)| output))
}

impl<T> Drop for JoinSet<T> {
  fn drop(&mut self) {
    self.abort_all();
  }
}

impl<T> Default for JoinSet<T> {
  fn default() -> Self {
    Self::new()
  }
}

impl<T> fmt::Debug for JoinSet<T> {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    f.debug_struct("JoinSet").field("len", &self.len()).finish()
  }
}

/// On the current runtime.
impl<T: Send + 'static, F: Future<Output = T> + Send + 'static> FromIterator<F> for JoinSet<T> {
  fn from_iter<I: IntoIterator<Item = F>>(futures: I) -> Self {
    let mut set = Self::new();
    futures.into_iter().for_each(|future| { set.spawn(future); });
    set
  }
}
