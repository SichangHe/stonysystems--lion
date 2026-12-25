//! What the OS knows of the sockets. It has a number for each `IoResource` and returns it with
//! each event. `GenerationalSlab` gives a number again only after 2^32 - 1 more uses of its slot, so
//! an event of a resource that is gone is ignored. If the OS still knew its socket after all these
//! uses, the event would go to another resource. If it says "closed", that one is ready for ever.
//!
//! TODO: each event counts a reference, and each registration locks.

#![cfg_attr(verus_keep_ghost, verus::trusted)]

use crate::io_resource::IoResource;
use crate::spec::types::SourceView;
use crate::types::{
  Duration, Interest, InterruptHandle, InterruptHandleInner, IoError, IoEvent, IoMode, IoResult,
  ResourceId, Source,
};
use generational_slab::GenerationalSlab;
use lion_timer_wheel::Timer;
use std::sync::atomic::Ordering;
use std::sync::{Arc, Mutex, MutexGuard};
use mio::unix::SourceFd;
use vstd::prelude::*;

verus! {

/// What a socket or timer needs of its reactor, also on another thread or after the reactor is gone.
#[verifier::external_body]
pub struct IoDriver {
  registry: mio::Registry,
  registered: Mutex<Registered>,
}

/// The resource that an event is for.
#[verifier::external_body]
pub struct IoResourcePtr(Arc<IoResource>);

impl IoResourcePtr {
  pub uninterp spec fn resource(&self) -> IoResource;
}

/// The reactor's side: its epoll instance and what is registered there. Only this can poll or
/// free, so no resource is freed while an event is looked at.
#[verifier::external_body]
pub struct Registrations {
  poll: mio::Poll,
  events: mio::Events,
  driver: Arc<IoDriver>,
}

impl Registrations {
  /// By ID, the resources that are not freed. Each registration keeps a reference.
  pub uninterp spec fn resources(&self) -> Map<nat, IoResource>;

  /// By ID, the sockets that this reactor registered and has not deregistered itself. One that
  /// was deregistered on another thread stays here.
  pub uninterp spec fn sources(&self) -> Map<nat, SourceView>;

  /// The events that the last poll returned. Only a poll changes it.
  pub uninterp spec fn polled(&self) -> Seq<IoEvent>;

  /// `free_released` ran since the last poll.
  pub uninterp spec fn has_freed(&self) -> bool;

  /// The resource of the event is not freed.
  pub open spec fn has(&self, ptr: IoResourcePtr) -> bool {
    let resource = ptr.resource();
    self.resources().contains_key(resource@) && self.resources()[resource@] == resource
  }

  #[verifier::external_body]
  #[inline(always)]
  pub(crate) fn get<'a>(&self, ptr: &'a IoResourcePtr) -> (r: &'a IoResource)
    requires self.has(*ptr),
    ensures *r == ptr.resource(),
  {
    &ptr.0
  }

  /// Frees what was deregistered before now, also on other threads: the proofs cannot know what
  /// that is. Call it when the events of the last poll are done with.
  #[verifier::external_body]
  pub(crate) fn free_released(&mut self)
    ensures
      final(self).resources() <= old(self).resources(),
      final(self).sources() == old(self).sources(),
      final(self).has_freed(),
  {
    let released = std::mem::take(&mut lock(&self.driver.registered).released);
    drop(released);
  }

  /// With the handle that interrupts its poll.
  #[verifier::external_body]
  pub(crate) fn new() -> (r: IoResult<(Self, InterruptHandle)>)
    ensures
      r matches IoResult::Ok((registrations, _)) ==> {
        &&& registrations.resources() == Map::<nat, IoResource>::empty()
        &&& registrations.sources() == Map::<nat, SourceView>::empty()
      },
  {
    match Self::setup() {
      Ok(r) => IoResult::Ok(r),
      Err(e) => IoResult::Err(IoError { inner: e }),
    }
  }

  #[verifier::external_body]
  pub(crate) fn driver(&self) -> &Arc<IoDriver> {
    &self.driver
  }
}

}

/// Not the key of any resource.
const INTERRUPT: mio::Token = mio::Token(0);

/// A `mio::Token` must hold a whole number of `GenerationalSlab`.
const _: () = assert!(usize::BITS >= u64::BITS);

impl Registrations {
  fn setup() -> std::io::Result<(Self, InterruptHandle)> {
    let poll = mio::Poll::new()?;
    let driver = Arc::new(IoDriver {
      registry: poll.registry().try_clone()?,
      registered: Mutex::default(),
    });
    let waker = mio::Waker::new(poll.registry(), INTERRUPT)?;
    let interrupt_handle = InterruptHandle { inner: InterruptHandleInner::new(waker) };
    Ok((Registrations { poll, events: mio::Events::with_capacity(1024), driver }, interrupt_handle))
  }

  pub(crate) fn poll(&mut self, timeout: Option<Duration>) -> IoResult<Vec<IoEvent>> {
    let timeout = timeout.map(|d| std::time::Duration::from_millis(d.as_millis()));
    match self.poll.poll(&mut self.events, timeout) {
      Ok(()) => IoResult::Ok(collect_io_events(&self.events, &lock(&self.driver.registered).resources)),
      Err(e) => IoResult::Err(IoError { inner: e }),
    }
  }
}

impl Drop for Registrations {
  fn drop(&mut self) {
    self.close();
  }
}

impl Registrations {
  /// There will be no more polls. Frees what was released, lets later deregistrations free at once, and
  /// wakes who waits for a socket: they find that it `is_abandoned`.
  pub(crate) fn close(&mut self) {
    let mut registered = lock(&self.driver.registered);
    registered.closed = true;
    let released = std::mem::take(&mut registered.released);
    // Not `take`: an empty slab would give the same numbers again, and a late `release` would then take out another resource.
    let abandoned = registered.resources.drain();
    registered.timers = Vec::new();
    drop(registered);
    drop(released);
    abandoned.iter().for_each(|resource| resource.abandon());
  }
}

fn interest_to_mio(interest: Interest) -> mio::Interest {
  let readable = mio::Interest::READABLE;
  #[cfg(all(any(target_os = "linux", target_os = "android"), not(miri)))]
  // To know of urgent data (`Seen::may_stop_early`). Miri does not know it, and would stop at the first socket.
  let readable = readable.add(mio::Interest::PRIORITY);
  match (interest.readable, interest.writable) {
    (true, true) => readable.add(mio::Interest::WRITABLE),
    (true, false) => readable,
    (false, true) => mio::Interest::WRITABLE,
    (false, false) => readable,
  }
}

/// Without those of resources that are deregistered.
fn collect_io_events(
  mio_events: &mio::event::Events,
  resources: &GenerationalSlab<Arc<IoResource>>,
) -> Vec<IoEvent> {
  let mut events = Vec::with_capacity(64);
  for e in mio_events.iter() {
    // None also for `INTERRUPT`.
    let Some(resource) = resources.get(e.token().0 as u64) else { continue };
    #[cfg(any(target_os = "linux", target_os = "android"))]
    // mio says that such an event is also readable, so urgent data alone wakes the reader in vain.
    if e.is_priority() {
      resource.has_urgent.store(true, Ordering::SeqCst);
    }
    let error = e.is_error();
    let read_closed = e.is_read_closed();
    let write_closed = e.is_write_closed();
    // The next read gives the error, e.g. that nobody listens where a datagram went.
    if e.is_readable() || read_closed || error {
      events.push(IoEvent {
        resource: IoResourcePtr(resource.clone()),
        mode: IoMode::Readable,
        error,
        read_closed,
        write_closed,
      });
    }
    if e.is_writable() || write_closed {
      events.push(IoEvent {
        resource: IoResourcePtr(resource.clone()),
        mode: IoMode::Writable,
        error,
        read_closed,
        write_closed,
      });
    }
  }
  events
}

#[derive(Default)]
struct Registered {
  /// What the OS knows, by `IoResource::key`.
  resources: GenerationalSlab<Arc<IoResource>>,
  /// Deregistered, but the events of the last poll may still name them.
  released: Vec<Arc<IoResource>>,
  /// Of this reactor, but dropped where it was not at hand. It has not deregistered them yet.
  timers: Vec<(ResourceId, Arc<Timer>)>,
  /// Nothing will poll again.
  closed: bool,
}

/// Nothing here runs foreign code under the lock.
fn lock<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
  mutex.lock().unwrap_or_else(|e| e.into_inner())
}

impl IoDriver {
  pub(crate) fn register(
    &self,
    resource: &Arc<IoResource>,
    source: &mut Source,
    interest: Interest,
  ) -> IoResult<()> {
    let mut registered = lock(&self.registered);
    // Never 0, which is `INTERRUPT`.
    let Ok(key) = registered.resources.insert(resource.clone()) else {
      return IoResult::Err(IoError { inner: std::io::Error::other("too many sockets are registered") });
    };
    resource.key.store(key as usize, Ordering::Relaxed);
    drop(registered);
    match self.registry.register(&mut SourceFd(&source.fd), mio::Token(key as usize), interest_to_mio(interest)) {
      Ok(()) => IoResult::Ok(()),
      Err(e) => {
        lock(&self.registered).resources.remove(key);
        IoResult::Err(IoError { inner: e })
      }
    }
  }

  /// `source` must be what `resource` was registered with, here: else another source gets no
  /// more events.
  pub(crate) fn deregister(
    &self,
    resource: &Arc<IoResource>,
    source: &mut Source,
  ) -> IoResult<()> {
    let result = self.registry.deregister(&mut SourceFd(&source.fd));
    self.release(resource);
    match result {
      Ok(()) => IoResult::Ok(()),
      Err(e) => IoResult::Err(IoError { inner: e }),
    }
  }

  /// Has `resource` freed before the next poll. The OS may still know it: its events are ignored then.
  pub(crate) fn release(&self, resource: &IoResource) {
    let mut registered = lock(&self.registered);
    let registration = registered.resources.remove(resource.key.load(Ordering::Relaxed) as u64);
    if !registered.closed {
      registered.released.extend(registration);
    }
  }

  /// `timer` must be of this reactor, and dropped by who waited for it.
  pub(crate) fn give_back(&self, id: ResourceId, timer: Arc<Timer>) {
    let mut registered = lock(&self.registered);
    if !registered.closed {
      registered.timers.push((id, timer));
    }
  }

  pub(crate) fn take_timers(&self) -> Vec<(ResourceId, Arc<Timer>)> {
    std::mem::take(&mut lock(&self.registered).timers)
  }
}

/// `collect_io_events` is trusted: no proof sees an event that it loses. So these compare what a poll gives with what the OS has to say.
#[cfg(test)]
mod tests {
  use super::*;
  use crate::types::{OsSource, ResourceId};
  use mio::net::{UdpSocket, UnixStream};
  use std::io::{Read, Write};
  use std::os::fd::{AsRawFd, RawFd};

  /// Resource, whether for the readable side, error, read closed, write closed.
  type Event = (u64, bool, bool, bool, bool);

  fn registrations() -> (Registrations, InterruptHandle) {
    match Registrations::new() {
      IoResult::Ok(r) => r,
      IoResult::Err(e) => panic!("{e:?}"),
    }
  }

  fn register(registrations: &Registrations, id: u64, source: &impl OsSource, interest: Interest) -> Arc<IoResource> {
    let (resource, _) = IoResource::new(ResourceId(id), registrations.driver.clone());
    let result = registrations.driver.register(&resource, &mut Source::new(source), interest);
    assert!(matches!(result, IoResult::Ok(())));
    resource
  }

  /// Of one poll, in order.
  fn poll(registrations: &mut Registrations) -> Vec<Event> {
    let IoResult::Ok(events) = registrations.poll(Some(Duration::from_millis(1000))) else { panic!("no poll") };
    let mut events: Vec<_> = events
      .iter()
      .map(|e| (e.resource.0.id().0, e.mode == IoMode::Readable, e.error, e.read_closed, e.write_closed))
      .collect();
    events.sort_unstable();
    events
  }

  /// A pipe's end, which must stay open as long as this.
  struct Fd<'a, T>(&'a T);

  impl<T: AsRawFd> OsSource for Fd<'_, T> {
    fn fd(&self) -> RawFd {
      self.0.as_raw_fd()
    }
  }

  const BOTH: Interest = Interest { readable: true, writable: true };

  #[test]
  #[cfg_attr(miri, ignore = "Miri cannot shut down a socket pair")]
  fn each_side_of_a_socket_is_reported() {
    let (mut registrations, _interrupt) = registrations();
    let pairs = [(); 4].map(|_| UnixStream::pair().unwrap());
    let [(quiet, _quiet), (gets, mut sends), (half, shuts), (closed, closes)] = pairs;
    sends.write_all(b"x").unwrap();
    shuts.shutdown(std::net::Shutdown::Write).unwrap();
    drop(closes);
    let sockets = [&quiet, &gets, &half, &closed];
    let _resources: Vec<_> = (1..).zip(sockets).map(|(id, s)| register(&registrations, id, s, BOTH)).collect();
    assert_eq!(poll(&mut registrations), [
      (1, false, false, false, false),
      (2, false, false, false, false),
      (2, true, false, false, false),
      (3, false, false, true, false),
      (3, true, false, true, false),
      (4, false, false, true, true),
      (4, true, false, true, true),
    ]);
  }

  /// Here the OS says nothing but that the other end is gone: neither readable nor writable.
  #[test]
  #[cfg(target_os = "linux")]
  #[cfg_attr(miri, ignore = "Miri's pipes report other events")]
  fn the_end_of_a_pipe_is_reported_by_itself() {
    let (mut registrations, _interrupt) = registrations();
    let (writer, reader) = mio::unix::pipe::new().unwrap();
    drop(writer);
    let _reader = register(&registrations, 1, &Fd(&reader), Interest::READABLE);
    let (mut writer, reader2) = mio::unix::pipe::new().unwrap();
    while writer.write(&[0; 4096]).is_ok() {}
    drop(reader2);
    let _writer = register(&registrations, 2, &Fd(&writer), Interest::WRITABLE);
    let events = poll(&mut registrations);
    assert!(events.iter().any(|&(id, reads, _, closed, _)| id == 1 && reads && closed), "{events:?}");
    assert!(events.iter().any(|&(id, reads, error, _, closed)| id == 2 && !reads && error && closed), "{events:?}");
  }

  /// A socket whose datagram the other end refused, and that end.
  fn refused(registrations: &Registrations, has_data: bool) -> (UdpSocket, std::net::UdpSocket) {
    let bind = || std::net::UdpSocket::bind("127.0.0.1:0").unwrap();
    let socket = bind();
    if has_data {
      bind().send_to(b"x", socket.local_addr().unwrap()).unwrap();
      // Waits until it is there: once connected, the socket would not take it.
      socket.peek_from(&mut [0]).unwrap();
    }
    // It takes datagrams only from where it is connected to. It stays open, so that nobody else gets its port.
    let deaf = bind();
    deaf.connect("127.0.0.1:9").unwrap();
    socket.connect(deaf.local_addr().unwrap()).unwrap();
    socket.set_nonblocking(true).unwrap();
    let socket = UdpSocket::from_std(socket);
    register(registrations, 1, &socket, Interest::READABLE);
    socket.send(b"x").unwrap();
    (socket, deaf)
  }

  /// Only the next read can give that error.
  #[test]
  #[cfg_attr(miri, ignore = "Miri has no UDP")]
  fn an_error_alone_is_reported_to_who_reads() {
    let (mut registrations, _interrupt) = registrations();
    let _sockets = refused(&registrations, false);
    let events = poll(&mut registrations);
    assert!(events.iter().any(|&(id, reads, error, ..)| id == 1 && reads && error), "{events:?}");
  }

  /// With a datagram there, too, Linux does not say that the write side is closed.
  #[test]
  #[cfg(target_os = "linux")]
  #[cfg_attr(miri, ignore = "Miri has no UDP")]
  fn an_error_is_not_reported_to_who_writes() {
    let (mut registrations, _interrupt) = registrations();
    let _sockets = refused(&registrations, true);
    let mut events = poll(&mut registrations);
    if events == [(1, true, false, false, false)] {
      // The error came later than the look.
      events = poll(&mut registrations);
    }
    assert_eq!(events, [(1, true, true, false, false)]);
  }

  /// The other end resets the connection, as it is closed with data that it has not read.
  #[test]
  #[cfg(target_os = "linux")]
  #[cfg_attr(miri, ignore = "Miri does not reset connections")]
  fn a_reset_is_reported_to_both_sides() {
    let (mut registrations, _interrupt) = registrations();
    let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let mut ours = std::net::TcpStream::connect(listener.local_addr().unwrap()).unwrap();
    let mut theirs = listener.accept().unwrap().0;
    ours.write_all(b"xy").unwrap();
    // Now the data is there.
    theirs.read_exact(&mut [0]).unwrap();
    ours.set_nonblocking(true).unwrap();
    let ours = mio::net::TcpStream::from_std(ours);
    let _resource = register(&registrations, 1, &ours, BOTH);
    assert_eq!(poll(&mut registrations), [(1, false, false, false, false)]);
    drop(theirs);
    assert_eq!(poll(&mut registrations), [(1, false, true, true, true), (1, true, true, true, true)]);
  }

  /// Whether normal data came, too, does not show, so a reader has to look.
  #[test]
  #[cfg(target_os = "linux")]
  #[cfg_attr(miri, ignore = "Miri has no urgent data")]
  fn urgent_data_is_noted_and_reported_to_who_reads() {
    extern "C" {
      fn send(socket: i32, data: *const u8, len: usize, flags: i32) -> isize;
    }
    const MSG_OOB: i32 = 1;
    let (mut registrations, _interrupt) = registrations();
    let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let ours = std::net::TcpStream::connect(listener.local_addr().unwrap()).unwrap();
    let mut theirs = listener.accept().unwrap().0;
    ours.set_nonblocking(true).unwrap();
    let ours = mio::net::TcpStream::from_std(ours);
    let resource = register(&registrations, 1, &ours, Interest::READABLE);
    theirs.write_all(b"x").unwrap();
    assert_eq!(poll(&mut registrations), [(1, true, false, false, false)]);
    assert!(!resource.has_urgent.load(Ordering::SeqCst));
    assert_eq!((&ours).read(&mut [0; 9]).unwrap(), 1);
    assert_eq!(unsafe { send(theirs.as_raw_fd(), b"!".as_ptr(), 1, MSG_OOB) }, 1);
    assert_eq!(poll(&mut registrations), [(1, true, false, false, false)]);
    assert!(resource.has_urgent.load(Ordering::SeqCst));
    assert_eq!((&ours).read(&mut [0; 9]).unwrap_err().kind(), std::io::ErrorKind::WouldBlock);
  }

  /// More than fit into the first allocation of the list, and into one look at the OS. That is made smaller here, as many systems let a
  /// process open only 1024 files.
  #[test]
  fn many_events_are_all_reported() {
    let n = 300;
    let (mut registrations, _interrupt) = registrations();
    registrations.events = mio::Events::with_capacity(100);
    let pairs: Vec<_> = (0..n / 2).map(|_| UnixStream::pair().unwrap()).collect();
    let sockets = pairs.iter().flat_map(|(a, b)| [a, b]);
    let _resources: Vec<_> = (1..).zip(sockets).map(|(id, s)| register(&registrations, id, s, BOTH)).collect();
    let mut events = Vec::new();
    while events.len() < n {
      let more = poll(&mut registrations);
      assert!((1..=100).contains(&more.len()), "{} of {n}", events.len());
      events.extend(more);
    }
    events.sort_unstable();
    assert_eq!(events, (1..=n as u64).map(|id| (id, false, false, false, false)).collect::<Vec<_>>());
  }

  /// Only these two are left out.
  #[test]
  fn an_interrupt_and_a_deregistered_socket_are_left_out() {
    let (mut registrations, interrupt) = registrations();
    let pairs = [(); 2].map(|_| UnixStream::pair().unwrap());
    let sockets = [&pairs[0].0, &pairs[1].0];
    let resources: Vec<_> = (1..).zip(sockets).map(|(id, s)| register(&registrations, id, s, BOTH)).collect();
    interrupt.will_sleep();
    interrupt.wake();
    // As if another thread deregistered it after the OS gave the event.
    lock(&registrations.driver.registered).resources.remove(resources[0].key.load(Ordering::Relaxed) as u64);
    assert_eq!(poll(&mut registrations), [(2, false, false, false, false)]);
  }

  /// The slot of a resource, in what the OS knows it by.
  fn slot(resource: &IoResource) -> usize {
    resource.key.load(Ordering::Relaxed) & 0xffff_ffff
  }

  #[test]
  fn an_event_of_a_released_socket_does_not_go_to_the_next_in_its_slot() {
    let (mut registrations, _interrupt) = registrations();
    let pairs = [(); 2].map(|_| UnixStream::pair().unwrap());
    let old = register(&registrations, 1, &pairs[0].0, BOTH);
    // The OS still knows the socket.
    registrations.driver.release(&old);
    let new = register(&registrations, 2, &pairs[1].0, Interest::READABLE);
    assert_eq!(slot(&old), slot(&new));
    let IoResult::Ok(events) = registrations.poll(Some(Duration::from_millis(100))) else { panic!("no poll") };
    assert!(events.is_empty() && !registrations.events.is_empty());
  }

  #[test]
  fn a_release_after_the_end_leaves_the_next_in_the_slot() {
    let (mut registrations, _interrupt) = registrations();
    let pairs = [(); 2].map(|_| UnixStream::pair().unwrap());
    let old = register(&registrations, 1, &pairs[0].0, BOTH);
    registrations.close();
    let new = register(&registrations, 2, &pairs[1].0, BOTH);
    assert_eq!(slot(&old), slot(&new));
    registrations.driver.release(&old);
    let held = lock(&registrations.driver.registered).resources.drain();
    assert!(held.len() == 1 && Arc::ptr_eq(&held[0], &new));
  }
}
