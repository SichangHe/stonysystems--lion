//! What all sockets share: a registered source, and one way to wait for it.
#![cfg_attr(verus_keep_ghost, verus::trusted)]

use crate::net::tcp::kernel::{IoAction, IoKernel};
use crate::net::tcp::method::IoMethod;
pub(crate) use crate::net::waiters::POLLER;
use crate::net::waiters::{Waiter, Waiters};
use bytes::BufMut;
use lion_executor::coop;
use lion_reactor::{IoResource, IoResult, OsSource, ReactorHandle, Registration, Seen};
use std::future::poll_fn;
use std::io::{ErrorKind, Result};
use std::mem::MaybeUninit;
use std::sync::{Arc, Mutex, PoisonError};
use std::task::{ready, Context, Poll, Waker};
use tokio::io::{Interest, Ready};

/// On a thread that is not the runtime's, `Handle::block_on` makes sockets that work alone only until it returns.
const ENDED: &str = "the runtime of this socket has ended, or the `Handle::block_on` that made it";

/// TODO: `everything` can wait there, as its inner `block_on` uses the reactor of the outer one.
const STANDS_STILL: &str = "the thread that gets this socket's events waits in `block_in_place` for this one";

pub(crate) struct Io<S: OsSource> {
  /// `None` only once `into_source` took it.
  source: Option<S>,
  resource: Arc<IoResource>,
  /// Locked so that tasks on different threads may share the socket.
  state: Mutex<State>,
  readers: Arc<Waiters>,
  writers: Arc<Waiters>,
}

struct State {
  /// Records each poll.
  kernel: IoKernel,
  /// Of `resource`. `None` only once the source is deregistered.
  registration: Option<Registration>,
}

/// The reactor waits only for these two. Without this, others would wait for ever.
fn check(interest: Interest) -> Result<()> {
  let known = [Interest::READABLE, Interest::WRITABLE, Interest::READABLE | Interest::WRITABLE];
  if known.contains(&interest) {
    return Ok(());
  }
  Err(std::io::Error::new(ErrorKind::Unsupported, format!("Lion cannot wait for {interest:?}")))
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

impl State {
  fn new(registration: Registration) -> Self {
    State { kernel: IoKernel::new(registration.id().0), registration: Some(registration) }
  }
}

impl<S: OsSource> Io<S> {
  /// Also gives back a source that the reactor did not take.
  pub(crate) fn try_new(source: S, interest: Interest) -> std::result::Result<Self, (S, std::io::Error)> {
    if let Err(e) = check(interest) {
      return Err((source, e));
    }
    let interest = lion_reactor::Interest { readable: interest.is_readable(), writable: interest.is_writable() };
    match ReactorHandle::new().register_io_resource(&source, interest) {
      IoResult::Ok(registration) => Ok(Io {
        source: Some(source),
        resource: registration.clone(),
        state: Mutex::new(State::new(registration)),
        readers: Arc::default(),
        writers: Arc::default(),
      }),
      IoResult::Err(e) => Err((source, e.into())),
    }
  }

  pub(crate) fn new(source: S, interest: Interest) -> Result<Self> {
    Self::try_new(source, interest).map_err(|(_, e)| e)
  }

  pub(crate) fn source(&self) -> &S {
    self.source.as_ref().expect("the source is there until `into_source`")
  }

  /// Also gives the error if the OS refused to forget the source: then it may still send events for it,
  /// which are ignored.
  pub(crate) fn into_source(mut self) -> (S, Result<()>) {
    let source = self.source.take().expect("the source is there until `into_source`");
    let result = self.deregister(&source);
    (source, result)
  }

  /// `source` is what was in `self.source`.
  fn deregister(&mut self, source: &S) -> Result<()> {
    let state = self.state.get_mut().unwrap_or_else(PoisonError::into_inner);
    let Some(registration) = state.registration.take() else { return Ok(()) };
    state.kernel.drop_step();
    match registration.deregister(source) {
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
  /// the look from before it ran, to clear.
  ///
  /// Where it would wait for a socket whose runtime has ended, or whose thread waits for this one, it gives an
  /// error: nothing would wake it.
  /// Tokio's gives one also if the source is ready.
  pub(crate) fn poll<'a, T>(
    &'a self,
    cx: &mut Context<'_>,
    key: usize,
    method: IoMethod,
    operation: impl FnOnce(&S, Seen<'a>) -> Result<T>,
  ) -> Poll<Result<T>> {
    let cost = match method {
      // So that a burst of connections is not split over turns.
      IoMethod::Accept => coop::CHEAP,
      IoMethod::Read | IoMethod::Write => coop::SYSTEM_CALL,
    };
    coop::limited(cx, cost, |cx| {
      let seen = self.resource.look();
      let was_ready = match method {
        IoMethod::Read | IoMethod::Accept => seen.is_readable(),
        IoMethod::Write => seen.is_writable(),
      };
      let result = was_ready.then(|| operation(self.source(), seen));
      let would_block = matches!(&result, Some(Err(e)) if e.kind() == ErrorKind::WouldBlock);
      if would_block {
        clear(method, seen);
      }
      let mut state = self.state.lock().unwrap_or_else(PoisonError::into_inner);
      let action = state.kernel.poll_step(method, was_ready, would_block);
      drop(state);
      match (action, result) {
        (IoAction::Complete, Some(result)) => {
          self.waiters(method).done(key);
          Poll::Ready(result)
        }
        _ => {
          let interest = match method {
            IoMethod::Read | IoMethod::Accept => lion_reactor::Interest::READABLE,
            IoMethod::Write => lion_reactor::Interest::WRITABLE,
          };
          self.wait(key, method, interest, seen, cx.waker().clone());
          if seen.resource().is_abandoned() {
            return Poll::Ready(Err(std::io::Error::other(ENDED)));
          }
          if ReactorHandle::new().stands_still(seen.resource()) {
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
    let mut waker = Some(lion_reactor::Waker::from_std(waker));
    let mut _older = None;
    // Asked first, so that a task from elsewhere never keeps the place from one that could use it.
    if reactor.is_here(seen.resource()) {
      if let Ok(older) = waiters.hold(key) {
        waker = reactor.set_waker(seen, interest, waker.take().unwrap()).err();
        _older = older;
      }
    }
    if let Some(waker) = waker {
      reactor.set_waker_elsewhere(seen, interest, waiters.join(key, waker.inner));
    }
  }

  pub(crate) fn poll_ready(&self, cx: &mut Context<'_>, key: usize, method: IoMethod) -> Poll<Result<()>> {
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
    let mut result = Poll::Pending;
    if interest.is_readable() {
      result = self.poll(cx, reader, IoMethod::Read, |_, seen| Ok(seen));
    }
    if interest.is_writable() && result.is_pending() {
      result = self.poll(cx, writer, IoMethod::Write, |_, seen| Ok(seen));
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

  /// `WouldBlock` without running `operation` if no direction of `interest` is ready.
  pub(crate) fn try_io<T>(&self, interest: Interest, operation: impl FnOnce(&S) -> Result<T>) -> Result<T> {
    Self::attempt(self.resource.look(), interest, || operation(self.source()))
  }

  fn attempt<T>(seen: Seen<'_>, interest: Interest, operation: impl FnOnce() -> Result<T>) -> Result<T> {
    check(interest)?;
    if Self::ready_in(seen, interest).is_empty() {
      return Err(ErrorKind::WouldBlock.into());
    }
    let result = operation();
    if matches!(&result, Err(e) if e.kind() == ErrorKind::WouldBlock) {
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
  use lion_executor::Runtime;
  use mio::net::UnixStream;
  use std::future::Future;
  use std::io::{Read, Write};
  use std::os::unix::net::UnixStream as Peer;
  use std::task::{RawWaker, RawWakerVTable, Wake};

  fn pair() -> (Io<UnixStream>, Peer) {
    let (socket, peer) = UnixStream::pair().unwrap();
    let peer = Peer::from(std::os::fd::OwnedFd::from(peer));
    (Io::new(socket, Interest::READABLE | Interest::WRITABLE).unwrap(), peer)
  }

  struct Count(std::sync::atomic::AtomicUsize);

  impl Wake for Count {
    fn wake(self: Arc<Self>) {
      self.0.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
    }
  }

  impl Count {
    fn new() -> Arc<Self> {
      Arc::new(Count(Default::default()))
    }

    fn get(&self) -> usize {
      self.0.load(std::sync::atomic::Ordering::SeqCst)
    }
  }

  const DIRECTIONS: [IoMethod; 2] = [IoMethod::Read, IoMethod::Write];

  /// Waits as a task with this key and waker would, until an event.
  fn wait(io: &Io<UnixStream>, key: usize, method: IoMethod, waker: &Waker) {
    let cx = &mut Context::from_waker(waker);
    assert!(io.poll(cx, key, method, |_, _| -> Result<()> { Err(ErrorKind::WouldBlock.into()) }).is_pending());
  }

  fn wait_count(io: &Io<UnixStream>, key: usize, method: IoMethod) -> Arc<Count> {
    let count = Count::new();
    wait(io, key, method, &count.clone().into());
    count
  }

  /// Runs `f` in a runtime with a socket that becomes readable only after it, then `check`. Before the runtime
  /// ends, as that wakes everybody.
  fn event_after<T>(f: impl FnOnce(&Io<UnixStream>) -> T, check: impl FnOnce(&Io<UnixStream>, T)) {
    Runtime::new().unwrap().block_on(async {
      let (io, mut peer) = pair();
      // So that the event that the socket is writable, from its registration, is past.
      parks().await;
      let result = f(&io);
      peer.write_all(b"x").unwrap();
      parks().await;
      check(&io, result);
    });
  }

  async fn parks() {
    for _ in 0..3 {
      lion_executor::spawn_blocking(|| std::thread::sleep(std::time::Duration::from_millis(1))).await.unwrap();
    }
  }

  const A: usize = 16;
  const B: usize = 32;

  #[test]
  fn a_second_task_joins() {
    event_after(
      |io| {
        let both = [A, B].map(|key| wait_count(io, key, IoMethod::Read));
        assert!(io.readers.is_holder(A));
        both
      },
      |io, both| {
        assert_eq!(both.map(|count| count.get()), [1, 1]);
        assert!(io.readers.is_holder(A));
      },
    );
  }

  /// A first task that waits and is cancelled, while the one that is returned waits too.
  fn first_cancelled(io: &Io<UnixStream>) -> Arc<Count> {
    let waiter = Waiter(&io.readers);
    wait_count(io, waiter.key(), IoMethod::Read);
    let second = wait_count(io, B, IoMethod::Read);
    assert!(io.readers.is_holder(waiter.key()));
    second
  }

  #[test]
  fn the_first_is_cancelled_while_a_second_waits() {
    event_after(first_cancelled, |io, second| {
      assert_eq!(second.get(), 1);
      assert!(!io.readers.is_holder(B));
    });
  }

  /// Who waits next gets the place, and leaves the list: so an event wakes it once.
  #[test]
  fn a_task_moves_from_the_list_to_the_place() {
    event_after(
      |io| {
        let second = first_cancelled(io);
        wait(io, B, IoMethod::Read, &second.clone().into());
        assert!(io.readers.is_holder(B));
        second
      },
      |_, second| assert_eq!(second.get(), 1),
    );
  }

  #[test]
  fn the_same_task_waits_with_another_waker() {
    event_after(
      |io| [(); 2].map(|_| wait_count(io, A, IoMethod::Read)),
      |_, old_and_new| assert_eq!(old_and_new.map(|count| count.get()), [0, 1]),
    );
  }

  #[test]
  fn one_task_waits_for_both_directions() {
    event_after(
      |io| [IoMethod::Read, IoMethod::Write].map(|method| wait_count(io, A, method)),
      |io, [read, write]| {
        assert!(io.readers.is_holder(A) && io.writers.is_holder(A));
        // The system reports that it is writable with each event.
        assert_eq!((read.get(), write.get()), (1, 1));
      },
    );
  }

  #[test]
  fn a_read_that_is_done_gives_the_place_back() {
    event_after(
      |io| wait_count(io, POLLER, IoMethod::Read),
      |io, count| {
        assert!(io.readers.is_holder(POLLER));
        let waker = count.into();
        assert!(io.poll(&mut Context::from_waker(&waker), POLLER, IoMethod::Read, |_, _| Ok(())).is_ready());
        assert!(!io.readers.is_holder(POLLER));
      },
    );
  }

  /// Its waker must not go to the reactor of the runtime that runs: that one does not know the socket.
  #[test]
  fn a_task_of_another_runtime_goes_into_the_list() {
    event_after(
      |io| {
        let first = wait_count(io, A, IoMethod::Read);
        let there = Runtime::new().unwrap();
        let other = there.block_on(async { wait_count(io, B, IoMethod::Read) });
        assert!(io.readers.is_holder(A));
        // The holder itself: then nobody is. Its first waker stays in the place until another holder comes.
        let moved = there.block_on(async { wait_count(io, A, IoMethod::Read) });
        assert!(!io.readers.is_holder(A) && !io.readers.is_holder(B));
        [first, moved, other]
      },
      |_, all| assert_eq!(all.map(|count| count.get()), [1, 1, 1]),
    );
  }

  #[test]
  fn a_task_on_another_thread_goes_into_the_list() {
    event_after(
      |io| {
        let there = std::thread::scope(|s| s.spawn(|| wait_count(io, B, IoMethod::Read)).join().unwrap());
        assert!(!io.readers.is_holder(B));
        let here = wait_count(io, A, IoMethod::Read);
        assert!(io.readers.is_holder(A));
        [here, there]
      },
      |_, both| assert_eq!(both.map(|count| count.get()), [1, 1]),
    );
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

  /// A waker that polls the same socket for another task when it is cloned or dropped.
  struct Polls {
    io: *const Io<UnixStream>,
    inner: Arc<Count>,
    on_clone: bool,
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
      wait(unsafe { &*self.io }, B, IoMethod::Read, &self.inner.clone().into());
    }
  }

  static TABLE: RawWakerVTable = RawWakerVTable::new(
    |data| {
      // SAFETY: see `Polls::waker`.
      let this = unsafe { &*data.cast::<Polls>() };
      if this.on_clone {
        this.poll();
      }
      let clone = Polls { io: this.io, inner: this.inner.clone(), on_clone: this.on_clone, own: this.own.clone() };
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
      if !this.on_clone {
        this.poll();
      }
    },
  );

  #[test]
  fn a_waker_polls_the_socket_when_it_is_cloned() {
    event_after(
      |io| {
        let (own, inner) = (Count::new(), Count::new());
        let waker = Polls { io, inner: inner.clone(), on_clone: true, own: own.clone() }.waker();
        wait(io, A, IoMethod::Read, &waker);
        assert!(io.readers.is_holder(B));
        [own, inner]
      },
      |_, both| assert_eq!(both.map(|count| count.get()), [1, 1]),
    );
  }

  /// The holder's older waker is dropped when a new one replaces it.
  #[test]
  fn a_waker_polls_the_socket_when_it_is_dropped() {
    event_after(
      |io| {
        let inner = Count::new();
        let waker = Polls { io, inner: inner.clone(), on_clone: false, own: Count::new() }.waker();
        wait(io, A, IoMethod::Read, &waker);
        std::mem::forget(waker);
        let new = wait_count(io, A, IoMethod::Read);
        assert!(io.readers.is_holder(A));
        [new, inner]
      },
      |_, both| assert_eq!(both.map(|count| count.get()), [1, 1]),
    );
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
        let nothing = |_: &_, _: Seen<'_>| -> Result<()> { Err(ErrorKind::WouldBlock.into()) };
        assert!(io.poll(&mut cx, POLLER, IoMethod::Read, nothing).is_pending());
      });
      assert_eq!(count.get(), 0);
    }
  }

  impl Io<UnixStream> {
    async fn poll_until_closed(&self) {
      while !self.resource.look().is_read_closed() {
        lion_executor::spawn_blocking(|| ()).await.unwrap();
      }
    }
  }
}
