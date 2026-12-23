//! What all sockets share: a registered source, and one way to wait for it.
#![cfg_attr(verus_keep_ghost, verus::trusted)]

use crate::net::tcp::kernel::{IoAction, IoKernel};
use crate::net::tcp::method::IoMethod;
use crate::net::waiters::{Waiter, Waiters};
use bytes::BufMut;
use lion_executor::{coop, reactor_waker};
use lion_reactor::{IoResource, IoResult, Kept, OsSource, ReactorHandle, Seen, Source};
use std::future::poll_fn;
use std::io::{ErrorKind, Result};
use std::mem::MaybeUninit;
use std::sync::{Arc, Mutex, OnceLock, PoisonError};
use std::task::{ready, Context, Poll};
use tokio::io::{Interest, Ready};

/// On a thread that is not the runtime's, `Handle::block_on` makes sockets that work alone only until it returns.
const ENDED: &str = "the runtime of this socket has ended, or the `Handle::block_on` that made it";

/// The key of whoever calls a `poll_*` method of a socket. Only the last one is woken.
pub(crate) const POLLER: usize = 0;

pub(crate) struct Io<S: OsSource> {
  /// `None` only once `into_source` took it.
  source: Option<S>,
  /// What `source` was registered with first.
  resource: Arc<IoResource>,
  /// What a worker of a runtime of several threads registered it with instead. The reactor of
  /// `resource` may be polled only during `block_on`, a worker's always is.
  moved: OnceLock<Arc<IoResource>>,
  interest: lion_reactor::Interest,
  /// Whether it may be used before the first event.
  starts_ready: bool,
  /// Records each poll. Locked so that tasks on different threads may share the socket.
  kernel: Mutex<IoKernel>,
  readers: Arc<Waiters>,
  writers: Arc<Waiters>,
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

impl<S: OsSource> Io<S> {
  /// Also gives back a source that the reactor did not take.
  pub(crate) fn try_new(source: S, interest: Interest) -> std::result::Result<Self, (S, std::io::Error)> {
    if let Err(e) = check(interest) {
      return Err((source, e));
    }
    let interest = lion_reactor::Interest { readable: interest.is_readable(), writable: interest.is_writable() };
    match ReactorHandle::new().register_io_resource(&mut Source::new(&source), interest) {
      IoResult::Ok(resource) => Ok(Io {
        source: Some(source),
        kernel: Mutex::new(IoKernel::new(resource.id().0)),
        resource,
        moved: OnceLock::new(),
        interest,
        starts_ready: true,
        readers: Arc::default(),
        writers: Arc::default(),
      }),
      IoResult::Err(e) => Err((source, e.into())),
    }
  }

  pub(crate) fn new(source: S, interest: Interest) -> Result<Self> {
    Self::try_new(source, interest).map_err(|(_, e)| e)
  }

  /// As `new`, but the first read waits for an event.
  pub(crate) fn new_unready(source: S, interest: Interest) -> Result<Self> {
    let mut io = Self::new(source, interest)?;
    io.starts_ready = false;
    clear(IoMethod::Read, io.resource.look());
    Ok(io)
  }

  pub(crate) fn source(&self) -> &S {
    self.source.as_ref().expect("the source is there until `into_source`")
  }

  pub(crate) fn source_mut(&mut self) -> &mut S {
    self.source.as_mut().expect("the source is there until `into_source`")
  }

  /// Also gives the error if the OS refused to forget the source: then it may still send events for it,
  /// which are ignored.
  pub(crate) fn into_source(mut self) -> (S, Result<()>) {
    let source = self.source.take().expect("the source is there until `into_source`");
    let result = self.deregister(&source);
    (source, result)
  }

  /// To be called once, with what was in `self.source`.
  fn deregister(&mut self, source: &S) -> Result<()> {
    // SAFETY: `source` is registered with the current resource. `&mut self`, and `self.source` is empty:
    // no poll and no move runs now or later, and nothing calls this again.
    let result = unsafe { ReactorHandle::new().deregister_io_resource(self.current(), &mut Source::new(source)) };
    self.kernel.get_mut().unwrap_or_else(PoisonError::into_inner).drop_step();
    match result {
      IoResult::Ok(()) => Ok(()),
      IoResult::Err(e) => Err(e.into()),
    }
  }

  fn current(&self) -> &Arc<IoResource> {
    self.moved.get().unwrap_or(&self.resource)
  }

  /// `seen` must be a look at this socket.
  pub(crate) fn keep(&self, seen: Seen<'_>) -> Kept {
    let is_first = std::ptr::eq(self.resource.as_ref(), seen.resource());
    Kept::new(if is_first { &self.resource } else { self.current() }.clone(), seen)
  }

  /// Registers the source with the current reactor instead of its first. If that fails, all stays as
  /// it is. The new resource starts as the first did, and the OS reports to the new reactor what is there
  /// already, so nothing from before or during the move is lost.
  ///
  /// The waiters are woken to look at the new resource. One that is just about to wait for the old one
  /// is either in the list already, or adds itself after the list was emptied. Then it sees `moved`,
  /// which was set before: see `poll`.
  fn move_here(&self) {
    let mut kernel = self.kernel.lock().unwrap_or_else(PoisonError::into_inner);
    if self.moved.get().is_some() {
      return;
    }
    let mut source = Source::new(self.source());
    let IoResult::Ok(resource) = ReactorHandle::new().register_io_resource(&mut source, self.interest) else {
      return;
    };
    if !self.starts_ready {
      clear(IoMethod::Read, resource.look());
    }
    kernel.drop_step();
    *kernel = IoKernel::new(resource.id().0);
    let _ = self.moved.set(resource);
    // SAFETY: `try_new` registered this source with `self.resource`. This runs at most once: `moved`
    // was empty and is set now, both under the lock. It is also the only call for this resource:
    // `deregister` takes `&mut self`, so it cannot run beside this, and later it finds `moved`. Polls
    // on other threads do not deregister, and `self` keeps the resource's memory for them.
    let _ = unsafe { ReactorHandle::new().deregister_io_resource(&self.resource, &mut source) };
    drop(kernel);
    self.readers.wake_all();
    self.writers.wake_all();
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
  /// Where it would wait for a socket whose runtime has ended, it gives an error: nothing would wake it.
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
      let seen = self.current().look();
      let was_ready = match method {
        IoMethod::Read | IoMethod::Accept => seen.is_readable(),
        IoMethod::Write => seen.is_writable(),
      };
      let result = was_ready.then(|| operation(self.source(), seen));
      let would_block = matches!(&result, Some(Err(e)) if e.kind() == ErrorKind::WouldBlock);
      if would_block {
        clear(method, seen);
      }
      let mut kernel = self.kernel.lock().unwrap_or_else(PoisonError::into_inner);
      let action = kernel.poll_step(method, was_ready, would_block);
      drop(kernel);
      match (action, result) {
        (IoAction::Complete, Some(result)) => Poll::Ready(result),
        _ => {
          let waker = self.waiters(method).wait(key, reactor_waker(cx));
          let interest = match method {
            IoMethod::Read | IoMethod::Accept => lion_reactor::Interest::READABLE,
            IoMethod::Write => lion_reactor::Interest::WRITABLE,
          };
          // Wakes at once if an event came since `seen`. Another thread can have noted one, or a park of
          // this reactor in the code of a waker: the clone of `cx`'s, or the destructor of an earlier one.
          if ReactorHandle::new().set_waker(seen, interest, waker) {
            self.move_here();
          }
          // After this added itself to the waiters: see `move_here`.
          if !std::ptr::eq(self.current().as_ref(), seen.resource()) {
            cx.waker().wake_by_ref();
          } else if seen.resource().is_abandoned() {
            return Poll::Ready(Err(std::io::Error::other(ENDED)));
          }
          Poll::Pending
        }
      }
    })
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

  /// As `ready`. The future has the source as `&mut`, so it is `Send` also if the source is not `Sync`.
  pub(crate) async fn ready_mut(&mut self, interest: Interest) -> Result<(Ready, Kept)> {
    check(interest)?;
    let (readers, writers) = (self.readers.clone(), self.writers.clone());
    let (reader, writer) = (Waiter(&readers), Waiter(&writers));
    let (keys, io) = ([reader.key(), writer.key()], self);
    let seen = poll_fn(move |cx| {
      let seen = ready!(io.poll_one(cx, interest, keys))?;
      Poll::Ready(Ok::<_, std::io::Error>(io.keep(seen)))
    })
    .await?;
    Ok((Self::ready_in(seen.seen(), interest), seen))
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
    Self::attempt(self.current().look(), interest, || operation(self.source()))
  }

  pub(crate) fn try_io_mut<T>(&mut self, interest: Interest, operation: impl FnOnce(&mut S) -> Result<T>) -> Result<T> {
    let resource = self.current().clone();
    Self::attempt(resource.look(), interest, || operation(self.source_mut()))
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

  /// As `async_io`.
  pub(crate) async fn async_io_mut<T>(
    &mut self,
    interest: Interest,
    mut operation: impl FnMut(&mut S) -> Result<T>,
  ) -> Result<T> {
    loop {
      self.ready_mut(interest).await?;
      match self.try_io_mut(interest, &mut operation) {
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
  use lion_executor::{spawn, Group, Runtime, RuntimeBuilder};
  use mio::net::UnixStream;
  use std::io::{Read, Write};
  use std::os::unix::net::UnixStream as Peer;

  fn pair() -> (Arc<Io<UnixStream>>, Peer) {
    let (socket, peer) = UnixStream::pair().unwrap();
    let peer = Peer::from(std::os::fd::OwnedFd::from(peer));
    (Arc::new(Io::new(socket, Interest::READABLE | Interest::WRITABLE).unwrap()), peer)
  }

  async fn read(io: &Io<UnixStream>) {
    io.run(IoMethod::Read, |mut socket| socket.read_exact(&mut [0])).await.unwrap();
  }

  /// Waits first, so that the socket moves if it may.
  async fn read_later(io: &Arc<Io<UnixStream>>, mut peer: Peer) {
    let reader = spawn({
      let io = io.clone();
      async move { read(&io).await }
    });
    lion_executor::spawn_blocking(move || {
      std::thread::sleep(std::time::Duration::from_millis(5));
      peer.write_all(b"x").unwrap();
    })
    .await
    .unwrap();
    reader.await.unwrap();
  }

  fn in_group(group: Group, is_worker: bool) -> Runtime {
    RuntimeBuilder::new().group(group, is_worker).build().unwrap()
  }

  #[test]
  fn a_socket_stays_on_its_own_reactor() {
    for runtime in [Runtime::new().unwrap(), in_group(Group::new(), false), in_group(Group::new(), true)] {
      runtime.block_on(async {
        let (io, peer) = pair();
        read_later(&io, peer).await;
        assert!(io.moved.get().is_none());
      });
    }
  }

  #[test]
  fn a_socket_moves_only_to_a_worker_and_only_from_a_reactor_of_its_group_that_is_none() {
    let (group, other) = (Group::new(), Group::new());
    for (from, to, moves) in [
      (in_group(group, false), in_group(group, true), true),
      (in_group(group, false), in_group(group, false), false),
      (in_group(group, true), in_group(group, true), false),
      (in_group(group, true), in_group(group, false), false),
      (in_group(other, false), in_group(group, true), false),
      (Runtime::new().unwrap(), in_group(group, true), false),
      (in_group(group, false), Runtime::new().unwrap(), false),
      (Runtime::new().unwrap(), Runtime::new().unwrap(), false),
    ] {
      let (io, _peer) = from.block_on(async { pair() });
      to.block_on(async {
        let mut cx = Context::from_waker(std::task::Waker::noop());
        let poll = |cx: &mut _| io.poll(cx, POLLER, IoMethod::Read, |mut socket, _| socket.read(&mut [0]));
        assert!(poll(&mut cx).is_pending());
        assert_eq!(io.moved.get().is_some(), moves);
      });
    }
  }

  struct Count(std::sync::atomic::AtomicUsize);

  impl std::task::Wake for Count {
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

  /// A worker's first look at an empty socket.
  fn move_to_a_worker(io: &Arc<Io<UnixStream>>, group: Group) {
    let moved = {
      let io = io.clone();
      std::thread::spawn(move || {
        in_group(group, true).block_on(async {
          let mut cx = Context::from_waker(std::task::Waker::noop());
          assert!(io.poll(&mut cx, 1, IoMethod::Read, |mut s, _| s.read(&mut [0])).is_pending());
          io.moved.get().is_some()
        })
      })
    };
    assert!(moved.join().unwrap());
  }

  /// The worker reads, and does nothing for the other direction but to wake it.
  #[test]
  fn a_move_wakes_who_waited_before() {
    let group = Group::new();
    let home = in_group(group, false);
    let (io, _peer) = home.block_on(async { pair() });
    let count = Count::new();
    let waker = count.clone().into();
    home.block_on(async {
      let mut fill = || io.poll(&mut Context::from_waker(&waker), POLLER, IoMethod::Write, |mut s, _| s.write(&[0; 9999]));
      while fill().is_ready() {}
    });
    let woken = count.get();
    move_to_a_worker(&io, group);
    assert_eq!(count.get(), woken + 1);
  }

  /// It looked at the first resource, and is not in the list yet when the mover wakes that.
  #[test]
  fn who_starts_to_wait_during_a_move_looks_again() {
    let group = Group::new();
    let home = in_group(group, false);
    let (io, _peer) = home.block_on(async { pair() });
    let count = Count::new();
    let waker = count.clone().into();
    home.block_on(async {
      let poll = io.poll(&mut Context::from_waker(&waker), POLLER, IoMethod::Read, |mut s, _| {
        let result = s.read(&mut [0]);
        move_to_a_worker(&io, group);
        result
      });
      assert!(poll.is_pending());
    });
    assert_eq!(count.get(), 1);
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
      while !self.current().look().is_read_closed() {
        lion_executor::spawn_blocking(|| ()).await.unwrap();
      }
    }
  }

  /// The worker's epoll refuses a plain file, whose number the source gives from the second time on.
  #[test]
  #[cfg_attr(miri, ignore = "Miri's epoll knows no plain files")]
  fn a_failed_move_leaves_the_socket_as_it_is() {
    struct Fickle(UnixStream, std::fs::File, std::cell::Cell<bool>);
    // SAFETY: for the test only. Nothing is registered under the second number, and the first is
    // given again before the end.
    unsafe impl OsSource for Fickle {
      fn fd(&self) -> std::os::fd::RawFd {
        use std::os::fd::AsRawFd;
        if self.2.get() { self.1.as_raw_fd() } else { self.0.as_raw_fd() }
      }
    }
    let group = Group::new();
    let home = in_group(group, false);
    let (socket, peer) = UnixStream::pair().unwrap();
    let mut peer = Peer::from(std::os::fd::OwnedFd::from(peer));
    let file = std::fs::File::open("Cargo.toml").unwrap();
    let io = home.block_on(async {
      Io::new(Fickle(socket, file, std::cell::Cell::new(false)), Interest::READABLE).unwrap_or_else(|_| panic!())
    });
    io.source().2.set(true);
    let mut cx = Context::from_waker(std::task::Waker::noop());
    let mut poll = || io.poll(&mut cx, POLLER, IoMethod::Read, |source, _| (&source.0).read(&mut [0]));
    in_group(group, true).block_on(async { assert!(poll().is_pending()) });
    assert!(io.moved.get().is_none());
    io.source().2.set(false);
    // It still gets its events from the first reactor.
    peer.write_all(b"x").unwrap();
    home.block_on(io.run(IoMethod::Read, |source| (&source.0).read(&mut [0]))).unwrap();
  }
}
