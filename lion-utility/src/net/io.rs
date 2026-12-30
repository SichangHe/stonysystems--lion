//! What all sockets share: a registered source, and one way to wait for it.
#![cfg_attr(verus_keep_ghost, verus::trusted)]

use crate::net::tcp::kernel::{IoAction, IoKernel};
use crate::net::tcp::method::IoMethod;
pub(crate) use crate::net::waiters::POLLER;
use crate::net::waiters::{Waiter, Waiters};
use bytes::BufMut;
use crate::net::hand_over::{register, Asked};
use lion_executor::{coop, tls::is_own_waker, Home};
use lion_reactor::{IoResult, OsSource, ReactorHandle, Seen, SocketRecord, SocketRecordRef};
use std::future::poll_fn;
use std::io::{ErrorKind, Result};
use std::mem::MaybeUninit;
use std::sync::{Arc, Mutex, MutexGuard, OnceLock, PoisonError};
use std::task::{ready, Context, Poll, Waker};
use tokio::io::{Interest, Ready};

/// On a thread that is not the runtime's, `Handle::block_on` makes sockets that work alone only until it returns.
pub(crate) const ENDED: &str = "the runtime of this socket has ended, or the `Handle::block_on` that made it";

/// TODO: it could wait if the inner `block_on` drove the reactor of the outer one.
const STANDS_STILL: &str = "the thread that gets this socket's events waits in `block_in_place` for this one";

pub(crate) struct Io<S: OsSource> {
  /// `None` only once `into_source` took it.
  source: Option<S>,
  /// Missing until somebody has to wait, if `home` is there.
  record: OnceLock<Arc<SocketRecord>>,
  interest: lion_reactor::Interest,
  /// `None` in a runtime of one thread: there it is registered when it is made.
  home: Option<Home>,
  /// Locked so that tasks on different threads may share the socket.
  state: Mutex<State>,
  readers: Arc<Waiters>,
  writers: Arc<Waiters>,
}

struct State {
  /// Records each poll.
  kernel: IoKernel,
  /// To `record`. `None` before the source is registered, and once it is deregistered.
  record_ref: Option<SocketRecordRef>,
  /// A worker that is to register the source, and did not yet, or nobody looked since.
  asked: Option<Arc<Asked>>,
}

/// The reactor waits only for these two. Without this, others would wait for ever.
fn check(interest: Interest) -> Result<()> {
  let known = [Interest::READABLE, Interest::WRITABLE, Interest::READABLE | Interest::WRITABLE];
  if known.contains(&interest) {
    return Ok(());
  }
  Err(std::io::Error::new(ErrorKind::Unsupported, format!("Lion cannot wait for {interest:?}")))
}

fn would_block<T>(result: &Result<T>) -> bool {
  matches!(result, Err(e) if e.kind() == ErrorKind::WouldBlock)
}

/// To be called only after the OS said that there is no more: only then it sends an event. `seen` must
/// be from before the OS was asked: an event may have come since.
pub(crate) fn clear(method: IoMethod, seen: Seen<'_>) {
  match method {
    IoMethod::Read | IoMethod::Accept => seen.clear_readable(),
    IoMethod::Write => seen.clear_writable(),
  }
}

/// Has `read` fill the first free part of `buf`. `read` must be a read of the OS: the memory may not be
/// initialized, and as many bytes as it returns count as filled.
pub(crate) fn read_into<B: BufMut + ?Sized>(buf: &mut B, read: impl FnOnce(&mut [u8]) -> Result<usize>) -> Result<usize> {
  // SAFETY: the OS only writes there.
  let free = unsafe { &mut *(buf.chunk_mut().as_uninit_slice_mut() as *mut [MaybeUninit<u8>] as *mut [u8]) };
  let n = read(free)?;
  // SAFETY: the OS filled so many bytes.
  unsafe { buf.advance_mut(n) };
  Ok(n)
}

impl<S: OsSource> Io<S> {
  /// Also gives back a source that the reactor did not take.
  ///
  /// # Panics
  ///
  /// Without a runtime.
  pub(crate) fn try_new(source: S, interest: Interest) -> std::result::Result<Self, (S, std::io::Error)> {
    if let Err(e) = check(interest) {
      return Err((source, e));
    }
    let interest = lion_reactor::Interest { readable: interest.is_readable(), writable: interest.is_writable() };
    let io = Io {
      source: Some(source),
      record: OnceLock::new(),
      interest,
      home: Home::here(),
      state: Mutex::new(State { kernel: IoKernel::new(), record_ref: None, asked: None }),
      readers: Arc::default(),
      writers: Arc::default(),
    };
    if io.home.is_none() {
      if let Err(e) = register(io.source(), interest).map(|record_ref| io.registered(&mut io.state(), record_ref)) {
        return Err((io.into_source().0, e));
      }
    }
    Ok(io)
  }

  fn state(&self) -> MutexGuard<'_, State> {
    self.state.lock().unwrap_or_else(PoisonError::into_inner)
  }

  fn registered(&self, state: &mut State, record_ref: SocketRecordRef) {
    state.kernel.register_step(record_ref.id().0);
    // Nobody else sets it: that needs `state`.
    let _ = self.record.set(record_ref.clone());
    state.record_ref = Some(record_ref);
  }

  /// Until the source is registered. On a worker of `home` that is at once, with its reactor. Elsewhere a worker in turn is
  /// asked, which wakes `key` when it is done, or if its runtime ends before. The source stays where it is registered.
  ///
  /// Data or a close from before is not lost: when a source is registered, the OS reports whatever it is ready for then.
  fn poll_registered(&self, cx: &mut Context<'_>, key: usize, method: IoMethod) -> Poll<Result<()>> {
    if self.record.get().is_some() {
      return Poll::Ready(Ok(()));
    }
    let home = self.home.as_ref().expect("without one it is registered when it is made");
    let is_here = home.is_here() && ReactorHandle::new().is_at_hand();
    if !is_here {
      // Before the look at what the worker did, so that this look or the wake finds it. Not in the log: no reactor has this waker.
      self.waiters(method).join(key, cx.waker().clone());
    }
    loop {
      let mut state = self.state();
      if self.record.get().is_some() {
        return Poll::Ready(Ok(()));
      }
      // It must not wait for a worker that waits for it.
      let withdraw = is_here || state.asked.as_ref().is_some_and(|asked| asked.worker.stands_still());
      let result = match &state.asked {
        Some(asked) => match asked.result(withdraw) {
          None if !withdraw => return Poll::Pending,
          result => result,
        },
        None => None,
      };
      let was_asked = state.asked.take().is_some();
      if let Some(result) = result.or_else(|| is_here.then(|| register(self.source(), self.interest))) {
        let result = result.map(|record_ref| self.registered(&mut state, record_ref));
        drop(state);
        self.look_again(was_asked);
        return Poll::Ready(result);
      }
      let Some(worker) = home.pick() else {
        drop(state);
        self.look_again(was_asked);
        return Poll::Ready(Err(std::io::Error::new(ErrorKind::Unsupported, STANDS_STILL)));
      };
      let asked = Asked::new(self.source(), self.interest, worker.reactor().clone(), [&self.readers, &self.writers]);
      state.asked = Some(asked.clone());
      drop(state);
      // If the worker has ended, that is an answer, which the next round finds.
      worker.spawn(asked.answer());
    }
  }

  /// For those who wait for the answer of a worker that `was_asked`, when somebody else took it or withdrew the request.
  fn look_again(&self, was_asked: bool) {
    if was_asked {
      self.readers.wake_all();
      self.writers.wake_all();
    }
  }

  pub(crate) fn new(source: S, interest: Interest) -> Result<Self> {
    Self::try_new(source, interest).map_err(|(_, e)| e)
  }

  pub(crate) fn source(&self) -> &S {
    self.source.as_ref().expect("the source is there until `into_source`")
  }

  /// Also gives the error if the OS refused to forget the source: then it may still send events for it,
  /// which reach nobody else.
  pub(crate) fn into_source(mut self) -> (S, Result<()>) {
    let source = self.source.take().expect("the source is there until `into_source`");
    let result = self.deregister(&source);
    (source, result)
  }

  /// `source` is what was in `self.source`.
  fn deregister(&mut self, source: &S) -> Result<()> {
    let state = self.state.get_mut().unwrap_or_else(PoisonError::into_inner);
    // From here on, a worker that was asked leaves the source alone: another one may get its number soon.
    let unseen = state.asked.take().and_then(|asked| asked.result(true)).and_then(Result::ok);
    let Some(record_ref) = state.record_ref.take().or(unseen) else { return Ok(()) };
    state.kernel.drop_step();
    match record_ref.deregister(source) {
      IoResult::Ok(()) => Ok(()),
      IoResult::Err(e) => Err(e.into()),
    }
  }

  fn waiters(&self, method: IoMethod) -> &Arc<Waiters> {
    match method {
      IoMethod::Read | IoMethod::Accept => &self.readers,
      IoMethod::Write => &self.writers,
    }
  }

  /// The one place where a socket waits. `operation` runs only if the source is ready; if it
  /// would block, or the source is not ready, the waiter `key` is woken at the next event. It gets
  /// the look from before it ran, to clear. A source that is not registered counts as ready, and there is no
  /// look; if the operation would block, it runs again once the source is registered.
  ///
  /// Where it would wait for a socket whose runtime has ended, or whose thread waits for this one, it gives an
  /// error: nothing would wake it.
  /// Tokio's gives one also if the source is ready.
  pub(crate) fn poll<'a, T>(
    &'a self,
    cx: &mut Context<'_>,
    key: usize,
    method: IoMethod,
    mut operation: impl FnMut(&S, Option<Seen<'a>>) -> Result<T>,
  ) -> Poll<Result<T>> {
    let cost = match method {
      // So that a burst of connections is not split over turns.
      IoMethod::Accept => coop::CHEAP,
      IoMethod::Read | IoMethod::Write => coop::SYSTEM_CALL,
    };
    coop::limited(cx, cost, |cx| {
      let record = match self.record.get() {
        Some(record) => record,
        None => {
          let result = operation(self.source(), None);
          if !would_block(&result) {
            self.state().kernel.poll_step(method, true, false);
            return Poll::Ready(result);
          }
          ready!(self.poll_registered(cx, key, method))?;
          self.record.get().expect("just registered")
        }
      };
      let seen = record.look();
      let was_ready = match method {
        IoMethod::Read | IoMethod::Accept => seen.is_readable(),
        IoMethod::Write => seen.is_writable(),
      };
      let result = was_ready.then(|| operation(self.source(), Some(seen)));
      let would_block = result.as_ref().is_some_and(would_block);
      if would_block {
        clear(method, seen);
      }
      let action = self.state().kernel.poll_step(method, was_ready, would_block);
      match (action, result) {
        (IoAction::Complete, Some(result)) => {
          self.waiters(method).done(key, cx.waker());
          Poll::Ready(result)
        }
        _ => {
          let interest = match method {
            IoMethod::Read | IoMethod::Accept => lion_reactor::Interest::READABLE,
            IoMethod::Write => lion_reactor::Interest::WRITABLE,
          };
          self.wait(key, method, interest, seen, cx.waker().clone());
          if seen.record().is_abandoned() {
            return Poll::Ready(Err(std::io::Error::other(ENDED)));
          }
          if ReactorHandle::new().stands_still(seen.record()) {
            return Poll::Ready(Err(std::io::Error::new(ErrorKind::Unsupported, STANDS_STILL)));
          }
          Poll::Pending
        }
      }
    })
  }

  /// Has `waker` called at the next event. Calls it at once if an event came since `seen`: another thread can have
  /// noted one, or a park of this reactor in the code of a waker, such as the clone of `waker` or the destructor
  /// of an earlier one. See `waiters.rs` for why no wake is lost.
  fn wait(&self, key: usize, method: IoMethod, interest: lion_reactor::Interest, seen: Seen<'_>, waker: Waker) {
    let (reactor, waiters) = (ReactorHandle::new(), self.waiters(method));
    let mut waker = Some(waker);
    let mut _older = None;
    // Asked first, so that a task from elsewhere never keeps the place from one that could use it.
    if let Some(own) = waker.take_if(|waker| is_own_waker(waker) && reactor.is_here(seen.record())) {
      match waiters.hold(key, &own) {
        Ok(older) => {
          waker = reactor.set_waker(seen, interest, lion_reactor::Waker::from_std(own)).err().map(|waker| waker.inner);
          _older = older;
        }
        Err(()) => waker = Some(own),
      }
    }
    if let Some(waker) = waker {
      reactor.set_waker_elsewhere(seen, interest, waiters.join(key, waker));
    }
  }

  pub(crate) fn poll_ready(&self, cx: &mut Context<'_>, key: usize, method: IoMethod) -> Poll<Result<()>> {
    ready!(self.poll_registered(cx, key, method))?;
    self.poll(cx, key, method, |_, _| Ok(()))
  }

  /// Any number of tasks may wait with this. Cancel safe.
  pub(crate) async fn run<T>(&self, method: IoMethod, mut operation: impl FnMut(&S) -> Result<T>) -> Result<T> {
    let waiter = Waiter(self.waiters(method));
    poll_fn(|cx| self.poll(cx, waiter.key(), method, |source, _| operation(source))).await
  }

  /// Waits until one direction of `interest` is ready. Also returns the look that found it.
  pub(crate) async fn ready(&self, interest: Interest) -> Result<(Ready, Seen<'_>)> {
    check(interest)?;
    let (reader, writer) = (Waiter(&self.readers), Waiter(&self.writers));
    let seen = poll_fn(|cx| self.poll_one(cx, interest, [reader.key(), writer.key()])).await?;
    Ok((Self::ready_in(seen, interest), seen))
  }

  /// Until one direction of `interest` is ready. The keys are for reading and writing.
  fn poll_one(&self, cx: &mut Context<'_>, interest: Interest, [reader, writer]: [usize; 2]) -> Poll<Result<Seen<'_>>> {
    let (key, method) = if interest.is_readable() { (reader, IoMethod::Read) } else { (writer, IoMethod::Write) };
    ready!(self.poll_registered(cx, key, method))?;
    let look = |_: &S, seen: Option<_>| Ok(seen.expect("it is registered"));
    let mut result = Poll::Pending;
    if interest.is_readable() {
      result = self.poll(cx, reader, IoMethod::Read, look);
    }
    if interest.is_writable() && result.is_pending() {
      result = self.poll(cx, writer, IoMethod::Write, look);
    }
    result
  }

  pub(crate) fn ready_in(seen: Seen<'_>, interest: Interest) -> Ready {
    let states = [
      (interest.is_readable() && seen.is_readable(), Ready::READABLE),
      (interest.is_readable() && seen.is_read_closed(), Ready::READ_CLOSED),
      (interest.is_writable() && seen.is_writable(), Ready::WRITABLE),
      (interest.is_writable() && seen.is_write_closed(), Ready::WRITE_CLOSED),
    ];
    states.into_iter().filter(|(is, _)| *is).fold(Ready::EMPTY, |all, (_, ready)| all | ready)
  }

  /// `WouldBlock` without running `operation` if no direction of `interest` is ready. That is known once the source
  /// is registered.
  pub(crate) fn try_io<T>(&self, interest: Interest, operation: impl FnOnce(&S) -> Result<T>) -> Result<T> {
    check(interest)?;
    match self.record.get() {
      Some(record) => Self::attempt(record.look(), interest, || operation(self.source())),
      None => operation(self.source()),
    }
  }

  fn attempt<T>(seen: Seen<'_>, interest: Interest, operation: impl FnOnce() -> Result<T>) -> Result<T> {
    if Self::ready_in(seen, interest).is_empty() {
      return Err(ErrorKind::WouldBlock.into());
    }
    let result = operation();
    if would_block(&result) {
      if interest.is_readable() {
        clear(IoMethod::Read, seen);
      }
      if interest.is_writable() {
        clear(IoMethod::Write, seen);
      }
    }
    result
  }

  /// Waits for `interest` and runs `operation` until it does not say `WouldBlock`.
  pub(crate) async fn async_io<T>(
    &self,
    interest: Interest,
    mut operation: impl FnMut(&S) -> Result<T>,
  ) -> Result<T> {
    loop {
      self.ready(interest).await?;
      match self.try_io(interest, &mut operation) {
        Err(e) if e.kind() == ErrorKind::WouldBlock => {}
        result => return result,
      }
    }
  }
}

impl<S: OsSource> Drop for Io<S> {
  fn drop(&mut self) {
    if let Some(source) = self.source.take() {
      // A destructor has nobody to give an error to. It means that somebody else closed the descriptor.
      let _ = self.deregister(&source);
    }
  }
}

/// What Tokio's sockets have in common. `$Socket` has a field `io`.
macro_rules! socket_methods {
  ($Socket:ident, $System:ty, $Std:ty, $Addr:ty) => {
    impl $Socket {
      pub(crate) fn from_system(socket: $System) -> std::io::Result<Self> {
        let interest = tokio::io::Interest::READABLE | tokio::io::Interest::WRITABLE;
        Ok($Socket { io: crate::net::io::Io::new(socket, interest)? })
      }

      /// Makes it non-blocking.
      pub fn from_std(socket: $Std) -> std::io::Result<Self> {
        socket.set_nonblocking(true)?;
        Self::from_system(<$System>::from_std(socket))
      }

      /// The socket stays non-blocking.
      pub fn into_std(self) -> std::io::Result<$Std> {
        let (socket, result) = self.io.into_source();
        result?;
        Ok(std::os::fd::OwnedFd::from(socket).into())
      }

      pub fn local_addr(&self) -> std::io::Result<$Addr> {
        self.io.source().local_addr()
      }

      pub fn take_error(&self) -> std::io::Result<Option<std::io::Error>> {
        self.io.source().take_error()
      }
    }

    impl std::os::fd::AsRawFd for $Socket {
      fn as_raw_fd(&self) -> std::os::fd::RawFd {
        self.io.source().as_raw_fd()
      }
    }

    impl std::os::fd::AsFd for $Socket {
      fn as_fd(&self) -> std::os::fd::BorrowedFd<'_> {
        self.io.source().as_fd()
      }
    }

    impl std::fmt::Debug for $Socket {
      fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct(stringify!($Socket)).field("fd", &std::os::fd::AsRawFd::as_raw_fd(self)).finish()
      }
    }
  };
}
pub(crate) use socket_methods;

/// What Tokio's streams and datagram sockets have in common.
macro_rules! readiness_methods {
  ($Socket:ident) => {
    impl $Socket {
      /// Waits for one direction of `interest`. It may be wrong: then the operation says
      /// `WouldBlock`, and this waits again.
      pub async fn ready(&self, interest: tokio::io::Interest) -> std::io::Result<tokio::io::Ready> {
        Ok(self.io.ready(interest).await?.0)
      }

      pub async fn readable(&self) -> std::io::Result<()> {
        self.ready(tokio::io::Interest::READABLE).await.map(|_| ())
      }

      pub async fn writable(&self) -> std::io::Result<()> {
        self.ready(tokio::io::Interest::WRITABLE).await.map(|_| ())
      }

      /// `f` must do I/O on this socket, and say `WouldBlock` only if the OS did.
      pub fn try_io<R>(
        &self,
        interest: tokio::io::Interest,
        f: impl FnOnce() -> std::io::Result<R>,
      ) -> std::io::Result<R> {
        self.io.try_io(interest, |_| f())
      }

      /// Runs `f` when the socket is ready, until it does not say `WouldBlock`.
      pub async fn async_io<R>(
        &self,
        interest: tokio::io::Interest,
        mut f: impl FnMut() -> std::io::Result<R>,
      ) -> std::io::Result<R> {
        self.io.async_io(interest, |_| f()).await
      }
    }
  };
}
pub(crate) use readiness_methods;

impl<S: OsSource + std::fmt::Debug> std::fmt::Debug for Io<S> {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    self.source.fmt(f)
  }
}

#[cfg(test)]
mod tests {
  use super::*;
  use lion_executor::{spawn, JoinHandle, Runtime};
  use mio::net::UnixStream;
  use std::future::Future;
  use std::io::{Read, Write};
  use std::os::unix::net::UnixStream as Peer;
  use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::SeqCst};
  use std::sync::mpsc;
  use std::task::{RawWaker, RawWakerVTable, Wake};
  use std::thread;

  fn pair() -> (Io<UnixStream>, Peer) {
    let (socket, peer) = UnixStream::pair().unwrap();
    let peer = Peer::from(std::os::fd::OwnedFd::from(peer));
    (Io::new(socket, Interest::READABLE | Interest::WRITABLE).unwrap(), peer)
  }

  /// A waker that is not Lion's.
  struct Count(AtomicUsize);

  impl Wake for Count {
    fn wake(self: Arc<Self>) {
      self.0.fetch_add(1, SeqCst);
    }
  }

  impl Count {
    fn new() -> Arc<Self> {
      Arc::new(Count(Default::default()))
    }

    fn get(&self) -> usize {
      self.0.load(SeqCst)
    }
  }

  /// Waits until an event, whatever there is to read.
  fn wait(io: &Io<UnixStream>, key: usize, method: IoMethod, cx: &mut Context<'_>) {
    assert!(io.poll(cx, key, method, |_, _| -> Result<()> { Err(ErrorKind::WouldBlock.into()) }).is_pending());
  }

  fn wait_count(io: &Io<UnixStream>, key: usize) -> Arc<Count> {
    let count = Count::new();
    wait(io, key, IoMethod::Read, &mut Context::from_waker(&count.clone().into()));
    count
  }

  /// A task that waits again and again.
  struct Task {
    n_polls: Arc<AtomicUsize>,
    key: usize,
    handle: JoinHandle<()>,
  }

  impl Task {
    fn n_polls(&self) -> usize {
      self.n_polls.load(SeqCst)
    }

    /// Without a key, it waits with a `Waiter`. Returns once it waits.
    async fn start(io: &Arc<Io<UnixStream>>, key: Option<usize>, methods: &'static [IoMethod]) -> Task {
      let (io, n_polls, (tx, rx)) = (io.clone(), Arc::new(AtomicUsize::new(0)), mpsc::channel());
      let n = n_polls.clone();
      let handle = spawn(async move {
        let waiter = Waiter(io.waiters(methods[0]));
        let key = key.unwrap_or_else(|| waiter.key());
        poll_fn(|cx| {
          n.fetch_add(1, SeqCst);
          methods.iter().for_each(|method| wait(&io, key, *method, cx));
          let _ = tx.send(key);
          Poll::<()>::Pending
        }).await
      });
      parks().await;
      Task { n_polls, key: rx.try_recv().unwrap(), handle }
    }

    async fn reader(io: &Arc<Io<UnixStream>>) -> Task {
      Self::start(io, None, &[IoMethod::Read]).await
    }

    async fn poller(io: &Arc<Io<UnixStream>>) -> Task {
      Self::start(io, Some(POLLER), &[IoMethod::Read]).await
    }
  }

  async fn parks() {
    for _ in 0..3 {
      lion_executor::spawn_blocking(|| thread::sleep(std::time::Duration::from_millis(1))).await.unwrap();
    }
  }

  /// Runs `f` in a runtime with a socket, on which each call of the second argument is an event for readers only.
  fn with_socket(f: impl AsyncFnOnce(&Arc<Io<UnixStream>>, &mut dyn FnMut())) {
    Runtime::new().unwrap().block_on(async {
      let (io, mut peer) = pair();
      // So that the event that the socket is writable, from its registration, is past.
      parks().await;
      f(&Arc::new(io), &mut || peer.write_all(b"x").unwrap()).await;
    });
  }

  const A: usize = 16;
  const B: usize = 32;

  #[test]
  fn a_second_task_joins() {
    with_socket(async |io, event| {
      let (first, second) = (Task::reader(io).await, Task::reader(io).await);
      assert!(io.readers.is_holder(first.key));
      event();
      parks().await;
      assert_eq!((first.n_polls(), second.n_polls()), (2, 2));
      assert!(io.readers.is_holder(first.key));
    });
  }

  /// The second then gets the place, and leaves the list.
  #[test]
  fn the_first_is_cancelled_while_a_second_waits() {
    with_socket(async |io, event| {
      let (first, second) = (Task::reader(io).await, Task::reader(io).await);
      assert!(io.readers.is_holder(first.key));
      first.handle.abort();
      assert!(first.handle.await.is_err());
      assert!(!io.readers.is_holder(second.key));
      for n_polls in [2, 3] {
        event();
        parks().await;
        assert_eq!(second.n_polls(), n_polls);
        assert!(io.readers.is_holder(second.key));
        assert_eq!(io.readers.n_listed(), 0);
      }
    });
  }

  #[test]
  fn who_gets_the_place_leaves_the_list() {
    with_socket(async |io, _| {
      let first = Task::reader(io).await;
      for (n_listed, is_holder) in [(1, false), (0, true)] {
        poll_fn(|cx| Poll::Ready(wait(io, B, IoMethod::Read, cx))).await;
        assert_eq!((io.readers.n_listed(), io.readers.is_holder(B)), (n_listed, is_holder));
        first.handle.abort();
        parks().await;
      }
    });
  }

  #[test]
  fn a_cancelled_task_leaves_the_list() {
    with_socket(async |io, _| {
      let (first, second) = (Task::reader(io).await, Task::reader(io).await);
      assert_eq!(io.readers.n_listed(), 1);
      second.handle.abort();
      assert!(second.handle.await.is_err());
      assert_eq!(io.readers.n_listed(), 0);
      assert!(io.readers.is_holder(first.key));
    });
  }

  /// All `poll_*` methods share a key. Only the last task is woken.
  #[test]
  fn the_same_key_waits_with_another_waker() {
    with_socket(async |io, event| {
      let (first, second) = (Task::poller(io).await, Task::poller(io).await);
      event();
      parks().await;
      assert_eq!((first.n_polls(), second.n_polls()), (1, 2));
    });
  }

  #[test]
  fn one_task_waits_for_both_directions() {
    with_socket(async |io, event| {
      let task = Task::start(io, None, &[IoMethod::Read, IoMethod::Write]).await;
      assert!(io.readers.is_holder(task.key) && io.writers.is_holder(task.key));
      event();
      parks().await;
      assert!(task.n_polls() >= 2);
      assert!(io.readers.is_holder(task.key) && io.writers.is_holder(task.key));
    });
  }

  #[test]
  fn a_read_that_is_done_gives_the_place_back() {
    with_socket(async |io, event| {
      poll_fn(|cx| Poll::Ready(wait(io, POLLER, IoMethod::Read, cx))).await;
      assert!(io.readers.is_holder(POLLER));
      event();
      parks().await;
      assert!(poll_fn(|cx| Poll::Ready(io.poll_ready(cx, POLLER, IoMethod::Read))).await.is_ready());
      assert!(!io.readers.is_holder(POLLER));
    });
  }

  /// It looked before the holder waited, and says that it is done after that.
  #[test]
  fn a_read_that_is_done_does_not_end_the_wait_of_another_task() {
    with_socket(async |io, event| {
      let ((looked, has_looked), (go_on, may_go_on)) = (mpsc::channel(), mpsc::channel());
      let io2 = io.clone();
      let other = thread::spawn(move || {
        let read = |_: &_, _: Option<Seen<'_>>| {
          looked.send(()).unwrap();
          may_go_on.recv().unwrap();
          Ok(())
        };
        assert!(io2.poll(&mut Context::from_waker(Waker::noop()), POLLER, IoMethod::Read, read).is_ready());
      });
      has_looked.recv().unwrap();
      let holder = Task::poller(io).await;
      go_on.send(()).unwrap();
      other.join().unwrap();
      assert!(io.readers.is_holder(POLLER));
      let second = Task::reader(io).await;
      event();
      parks().await;
      assert_eq!((holder.n_polls(), second.n_polls()), (2, 2));
    });
  }

  /// As above, but the other thread has a clone of the holder's waker.
  #[test]
  fn a_read_with_a_clone_of_the_holders_waker_does_not_end_its_wait() {
    with_socket(async |io, event| {
      let ((looked, has_looked), (go_on, may_go_on)) = (mpsc::channel(), mpsc::channel());
      let (io1, io2) = (io.clone(), io.clone());
      let n = Arc::new(AtomicUsize::new(0));
      let n1 = n.clone();
      let mut other = Some(move |waker: Waker| thread::spawn(move || {
        let read = |_: &_, _: Option<Seen<'_>>| {
          looked.send(()).unwrap();
          may_go_on.recv().unwrap();
          Ok(())
        };
        assert!(io2.poll(&mut Context::from_waker(&waker), POLLER, IoMethod::Read, read).is_ready());
      }));
      let mut rest = Some((has_looked, go_on));
      let _holder = spawn(async move {
        poll_fn(|cx| {
          n1.fetch_add(1, SeqCst);
          if let (Some(other), Some((has_looked, go_on))) = (other.take(), rest.take()) {
            let thread = other(cx.waker().clone());
            has_looked.recv().unwrap();
            wait(&io1, POLLER, IoMethod::Read, cx);
            go_on.send(()).unwrap();
            thread.join().unwrap();
          }
          Poll::<()>::Pending
        }).await
      });
      parks().await;
      let before = n.load(SeqCst);
      let second = Task::reader(io).await;
      event();
      parks().await;
      assert_eq!((n.load(SeqCst) - before, second.n_polls()), (1, 2));
    });
  }

  /// The other task runs on this thread, but in another runtime, so its waker goes into the list.
  #[test]
  fn a_poll_of_another_task_elsewhere_does_not_end_the_hold() {
    with_socket(async |io, event| {
      let holder = Task::poller(io).await;
      Runtime::new().unwrap().block_on(poll_fn(|cx| {
        wait(io, POLLER, IoMethod::Read, cx);
        Poll::Ready(())
      }));
      assert!(io.readers.is_holder(POLLER));
      let second = Task::reader(io).await;
      event();
      parks().await;
      assert_eq!((holder.n_polls(), second.n_polls()), (2, 2));
    });
  }

  /// Its waker must not go to the reactor of the runtime that runs: that one does not know the socket.
  #[test]
  fn a_task_of_another_runtime_goes_into_the_list() {
    with_socket(async |io, event| {
      let first = Task::reader(io).await;
      let there = Runtime::new().unwrap();
      let wait_there = |key| there.block_on(poll_fn(|cx| {
        assert!(is_own_waker(cx.waker()));
        wait(io, key, IoMethod::Read, cx);
        Poll::Ready(())
      }));
      wait_there(B);
      assert!(io.readers.is_holder(first.key));
      assert_eq!(io.readers.n_listed(), 1);
      // The holder itself: then nobody is. Its first waker stays in the place until another holder comes.
      wait_there(first.key);
      assert!(!io.readers.is_holder(first.key) && !io.readers.is_holder(B));
      assert_eq!(io.readers.n_listed(), 2);
      event();
      parks().await;
      assert_eq!(first.n_polls(), 2);
      assert_eq!(io.readers.n_listed(), 0);
    });
  }

  #[test]
  fn a_task_on_another_thread_goes_into_the_list() {
    with_socket(async |io, event| {
      let there = thread::scope(|s| s.spawn(|| wait_count(io, B)).join().unwrap());
      assert!(!io.readers.is_holder(B));
      let here = Task::reader(io).await;
      assert!(io.readers.is_holder(here.key));
      event();
      parks().await;
      assert_eq!((here.n_polls(), there.get()), (2, 1));
    });
  }

  #[test]
  fn a_task_waits_twice_for_one_direction() {
    let runtime = Runtime::new().unwrap();
    let n = runtime.block_on(async {
      let (io, mut peer) = pair();
      let read = || io.run(IoMethod::Read, |mut socket| socket.read(&mut [0]));
      let mut reads = std::pin::pin!(async { tokio::join!(read(), read()) });
      poll_fn(|cx| {
        assert!(reads.as_mut().poll(cx).is_pending());
        Poll::Ready(())
      }).await;
      peer.write_all(b"xy").unwrap();
      let (one, two) = reads.await;
      one.unwrap() + two.unwrap()
    });
    assert_eq!(n, 2);
  }

  /// Unlike `FuturesUnordered`, these pass on the task's own waker, so the reactor's log shows the wait.
  #[test]
  fn waits_in_join_select_and_timeout_get_the_place() {
    with_socket(async |io, _| {
      let read = || io.run(IoMethod::Read, |_| -> Result<()> { Err(ErrorKind::WouldBlock.into()) });
      let holds = || assert!(!io.readers.is_free() && io.readers.n_listed() == 0);
      tokio::select! {
        biased;
        _ = read() => unreachable!(),
        _ = async { holds() } => {}
      }
      assert!(io.readers.is_free());
      let limit = crate::time::Duration::from_millis(1);
      let (timed_out, ()) = tokio::join!(crate::time::timeout(limit, read()), async { holds() });
      assert!(timed_out.is_err() && io.readers.is_free());
    });
  }

  /// The reactor clones and wakes what is in its place where foreign code must not run.
  #[test]
  fn a_waker_that_is_not_lions_goes_into_the_list() {
    with_socket(async |io, event| {
      let count = wait_count(io, A);
      assert!(!io.readers.is_holder(A));
      event();
      parks().await;
      assert_eq!(count.get(), 1);
    });
  }

  /// A runtime that ends wakes all, also after one panics.
  #[test]
  fn a_panic_at_the_end_of_the_runtime_keeps_no_other_from_its_wake() {
    struct Panics;
    impl Wake for Panics {
      fn wake(self: Arc<Self>) {
        panic!("on purpose")
      }
    }
    let runtime = Runtime::new().unwrap();
    let (io, _peer) = runtime.block_on(async { pair() });
    let second = runtime.block_on(async {
      wait(&io, A, IoMethod::Read, &mut Context::from_waker(&Arc::new(Panics).into()));
      wait_count(&io, B)
    });
    drop(runtime);
    assert_eq!(second.get(), 1);
  }

  /// The readiness from the event must stay, or the wait must hear of it.
  #[test]
  fn an_event_during_a_read_that_would_block_is_not_lost() {
    let home = Runtime::new().unwrap();
    let (io, mut peer) = home.block_on(async {
      let (io, mut peer) = pair();
      peer.write_all(b"x").unwrap();
      parks().await;
      (io, peer)
    });
    let count = Count::new();
    let read = |_: &_, _: Option<Seen<'_>>| -> Result<()> {
      // As if the OS had been asked before the write, and after the one above was read.
      peer.write_all(b"x").unwrap();
      home.block_on(parks());
      Err(ErrorKind::WouldBlock.into())
    };
    assert!(io.poll(&mut Context::from_waker(&count.clone().into()), B, IoMethod::Read, read).is_pending());
    assert_eq!(count.get(), 1);
  }

  /// A waker that polls the same socket for another task when it is cloned or dropped. In a park, that would wait for
  /// itself if it were in the reactor's place.
  struct Polls {
    io: *const Io<UnixStream>,
    inner: Arc<Count>,
    on_clone: Arc<AtomicBool>,
    own: Arc<Count>,
  }

  impl Polls {
    fn waker(self) -> Waker {
      let data = Box::into_raw(Box::new(self)).cast_const().cast();
      // SAFETY: `TABLE` treats `data` as the box that it is. Used on this thread only.
      unsafe { Waker::from_raw(RawWaker::new(data, &TABLE)) }
    }

    fn poll(&self) {
      // SAFETY: the tests keep the socket longer.
      wait(unsafe { &*self.io }, B, IoMethod::Read, &mut Context::from_waker(&self.inner.clone().into()));
    }
  }

  static TABLE: RawWakerVTable = RawWakerVTable::new(
    |data| {
      // SAFETY: see `Polls::waker`.
      let this = unsafe { &*data.cast::<Polls>() };
      if this.on_clone.load(SeqCst) {
        this.poll();
      }
      let clone = Polls { io: this.io, inner: this.inner.clone(), on_clone: this.on_clone.clone(), own: this.own.clone() };
      let waker = std::mem::ManuallyDrop::new(clone.waker());
      RawWaker::new(waker.data(), waker.vtable())
    },
    // SAFETY: see `Polls::waker`.
    |data| unsafe { Box::from_raw(data.cast_mut().cast::<Polls>()).own.clone().wake() },
    // SAFETY: see `Polls::waker`.
    |data| unsafe { (*data.cast::<Polls>()).own.clone().wake() },
    // SAFETY: see `Polls::waker`.
    |data| {
      let this = unsafe { Box::from_raw(data.cast_mut().cast::<Polls>()) };
      if !this.on_clone.load(SeqCst) {
        this.poll();
      }
    },
  );

  /// Waits with such a waker. Returns the counts for its own wakes and for those of the other task.
  fn wait_polls(io: &Arc<Io<UnixStream>>, on_clone: &Arc<AtomicBool>) -> [Arc<Count>; 2] {
    let (own, inner) = (Count::new(), Count::new());
    let waker = Polls { io: Arc::as_ptr(io), inner: inner.clone(), on_clone: on_clone.clone(), own: own.clone() }.waker();
    wait(io, A, IoMethod::Read, &mut Context::from_waker(&waker));
    std::mem::forget(waker);
    [own, inner]
  }

  #[test]
  fn a_waker_polls_the_socket_when_it_is_cloned() {
    with_socket(async |io, event| {
      let both = wait_polls(io, &Arc::new(AtomicBool::new(true)));
      event();
      parks().await;
      assert_eq!(both.map(|count| count.get()), [1, 1]);
    });
  }

  /// If the reactor cloned it under the socket's lock, the poll would wait for that lock for ever.
  #[test]
  fn a_waker_would_poll_the_socket_if_a_park_cloned_it() {
    with_socket(async |io, event| {
      let polls_on_clone = Arc::new(AtomicBool::new(false));
      let [own, _] = wait_polls(io, &polls_on_clone);
      polls_on_clone.store(true, SeqCst);
      event();
      parks().await;
      assert_eq!(own.get(), 1);
    });
  }

  #[test]
  fn a_waker_polls_the_socket_when_it_is_dropped() {
    with_socket(async |io, event| {
      let [own, inner] = wait_polls(io, &Arc::new(AtomicBool::new(false)));
      // Drops the older waker.
      wait(io, A, IoMethod::Read, &mut Context::from_waker(&own.clone().into()));
      event();
      parks().await;
      assert_eq!((own.get(), inner.get()), (1, 1));
    });
  }

  /// Closed for good, so always ready, but nothing comes: as a FIFO whose first writer is gone.
  #[test]
  fn a_closed_side_without_news_wakes_nobody() {
    let (home, other) = (Runtime::new().unwrap(), Runtime::new().unwrap());
    let (io, peer) = home.block_on(async { pair() });
    drop(peer);
    home.block_on(io.poll_until_closed());
    for runtime in [&home, &other] {
      let count = Count::new();
      let waker = count.clone().into();
      runtime.block_on(async {
        let mut cx = Context::from_waker(&waker);
        let nothing = |_: &_, _: Option<Seen<'_>>| -> Result<()> { Err(ErrorKind::WouldBlock.into()) };
        assert!(io.poll(&mut cx, POLLER, IoMethod::Read, nothing).is_pending());
      });
      assert_eq!(count.get(), 0);
    }
  }

  impl Io<UnixStream> {
    async fn poll_until_closed(&self) {
      while !self.record.get().unwrap().look().is_read_closed() {
        lion_executor::spawn_blocking(|| ()).await.unwrap();
      }
    }
  }
}
