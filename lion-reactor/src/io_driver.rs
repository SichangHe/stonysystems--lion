//! What the OS knows of the sockets. It has the address of each `SocketRecord` and returns it with
//! each event. So a record is freed only after the OS forgot its socket, and the events of the last
//! poll are done with. If the OS refuses to forget it, the record stays until the reactor ends.

#![cfg_attr(verus_keep_ghost, verus::trusted)]

use crate::io_resource::SocketRecord;
use crate::spec::types::SourceView;
use crate::types::{
  Duration, Interest, InterruptHandle, InterruptHandleInner, IoError, IoEvent, IoMode, IoResult,
  ResourceId, Source,
};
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
  table: Mutex<SocketTable>,
}

/// The address of the record of the socket that an event is for. It counts no reference.
#[verifier::external_body]
pub struct EventSocketRecordRef(*const SocketRecord);

impl EventSocketRecordRef {
  pub uninterp spec fn record(&self) -> SocketRecord;
}

/// The reactor's side: its epoll instance and what is registered there. Only this can poll or
/// free, so no record is freed while an event is looked at.
#[verifier::external_body]
pub struct SocketPoller {
  poll: mio::Poll,
  events: mio::Events,
  driver: Arc<IoDriver>,
}

impl SocketPoller {
  /// By ID, the records that are not freed. The `SocketTable` keeps a reference to each.
  pub uninterp spec fn records(&self) -> Map<nat, SocketRecord>;

  /// By ID, the sockets that this reactor registered and has not deregistered itself. One that
  /// was deregistered on another thread stays here.
  pub uninterp spec fn sources(&self) -> Map<nat, SourceView>;

  /// The events that the last poll returned. Only a poll changes it.
  pub uninterp spec fn polled(&self) -> Seq<IoEvent>;

  /// `free_released` ran since the last poll.
  pub uninterp spec fn has_freed(&self) -> bool;

  /// The record of the event is not freed.
  pub open spec fn has(&self, ptr: EventSocketRecordRef) -> bool {
    let record = ptr.record();
    self.records().contains_key(record@) && self.records()[record@] == record
  }

  #[verifier::external_body]
  #[inline(always)]
  pub(crate) fn get(&self, ptr: &EventSocketRecordRef) -> (r: &SocketRecord)
    requires self.has(*ptr),
    ensures *r == ptr.record(),
  {
    // SAFETY: the table has a reference to it. That stays while `self` is borrowed: only `free_released` and
    // `close` drop one.
    unsafe { &*ptr.0 }
  }

  /// Frees what was deregistered before now, also on other threads: the proofs cannot know what
  /// that is. Call it when the events of the last poll are done with.
  #[verifier::external_body]
  pub(crate) fn free_released(&mut self)
    ensures
      final(self).records() <= old(self).records(),
      final(self).sources() == old(self).sources(),
      final(self).has_freed(),
  {
    let released = std::mem::take(&mut lock(&self.driver.table).released);
    drop(released);
  }

  /// With the handle that interrupts its poll.
  #[verifier::external_body]
  pub(crate) fn new() -> (r: IoResult<(Self, InterruptHandle)>)
    ensures
      r matches IoResult::Ok((socket_poller, _)) ==> {
        &&& socket_poller.records() == Map::<nat, SocketRecord>::empty()
        &&& socket_poller.sources() == Map::<nat, SourceView>::empty()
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

/// Not the address of any record.
const INTERRUPT: mio::Token = mio::Token(0);

impl SocketPoller {
  fn setup() -> std::io::Result<(Self, InterruptHandle)> {
    let poll = mio::Poll::new()?;
    let driver = Arc::new(IoDriver {
      registry: poll.registry().try_clone()?,
      table: Mutex::default(),
    });
    let waker = mio::Waker::new(poll.registry(), INTERRUPT)?;
    let interrupt_handle = InterruptHandle { inner: InterruptHandleInner::new(waker) };
    Ok((SocketPoller { poll, events: mio::Events::with_capacity(1024), driver }, interrupt_handle))
  }

  pub(crate) fn poll(&mut self, timeout: Option<Duration>) -> IoResult<Vec<IoEvent>> {
    let timeout = timeout.map(|d| std::time::Duration::from_millis(d.as_millis()));
    match self.poll.poll(&mut self.events, timeout) {
      Ok(()) => IoResult::Ok(collect_io_events(&self.events)),
      Err(e) => IoResult::Err(IoError { inner: e }),
    }
  }
}

impl Drop for SocketPoller {
  fn drop(&mut self) {
    self.close();
  }
}

impl SocketPoller {
  /// There will be no more polls. Frees what was released, lets later deregistrations free at once, and
  /// wakes who waits for a socket: they find that it `is_abandoned`.
  pub(crate) fn close(&mut self) {
    let mut table = lock(&self.driver.table);
    table.closed = true;
    let released = std::mem::take(&mut table.released);
    let abandoned = std::mem::take(&mut table.records);
    table.timers = Vec::new();
    drop(table);
    drop(released);
    abandoned.iter().for_each(|record| record.abandon());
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

/// Of the last poll. Nothing may have been freed since.
fn collect_io_events(mio_events: &mio::event::Events) -> Vec<IoEvent> {
  let mut events = Vec::with_capacity(64);
  for e in mio_events.iter() {
    if e.token() == INTERRUPT {
      continue;
    }
    let ptr: *const SocketRecord = std::ptr::with_exposed_provenance(e.token().0);
    #[cfg(any(target_os = "linux", target_os = "android"))]
    // mio says that such an event is also readable, so urgent data alone wakes the reader in vain.
    if e.is_priority() {
      // SAFETY: from `register`. The table still has its reference: the OS knew the socket at the poll, and nothing was freed since.
      unsafe { &*ptr }.has_urgent.store(true, Ordering::SeqCst);
    }
    let error = e.is_error();
    let read_closed = e.is_read_closed();
    let write_closed = e.is_write_closed();
    // The next read gives the error, e.g. that nobody listens where a datagram went.
    if e.is_readable() || read_closed || error {
      events.push(IoEvent {
        record_ref: EventSocketRecordRef(ptr),
        mode: IoMode::Readable,
        error,
        read_closed,
        write_closed,
      });
    }
    if e.is_writable() || write_closed {
      events.push(IoEvent {
        record_ref: EventSocketRecordRef(ptr),
        mode: IoMode::Writable,
        error,
        read_closed,
        write_closed,
      });
    }
  }
  events
}

/// The sockets that the OS knows, and what other threads leave here for the reactor.
#[derive(Default)]
struct SocketTable {
  /// Of the sockets that the OS may know, each at its `SocketRecord::place`.
  records: Vec<Arc<SocketRecord>>,
  /// Deregistered, but the events of the last poll may still name them.
  released: Vec<Arc<SocketRecord>>,
  /// Of this reactor, but dropped where it was not at hand. It has not deregistered them yet.
  timers: Vec<(ResourceId, Arc<Timer>)>,
  /// Nothing will poll again.
  closed: bool,
}

impl SocketTable {
  fn insert(&mut self, record: Arc<SocketRecord>) {
    record.place.store(self.records.len(), Ordering::Relaxed);
    self.records.push(record);
  }

  /// Has `record`, which must be in `records`, freed before the next poll.
  fn release(&mut self, record: &SocketRecord) {
    let place = record.place.load(Ordering::Relaxed);
    assert!(std::ptr::eq(&*self.records[place], record));
    self.released.push(self.records.swap_remove(place));
    if let Some(moved) = self.records.get(place) {
      moved.place.store(place, Ordering::Relaxed);
    }
  }
}

/// Nothing here runs foreign code under the lock.
fn lock<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
  mutex.lock().unwrap_or_else(|e| e.into_inner())
}

impl IoDriver {
  pub(crate) fn register(
    &self,
    record: &Arc<SocketRecord>,
    source: &mut Source,
    interest: Interest,
  ) -> IoResult<()> {
    let token = mio::Token(Arc::as_ptr(record).expose_provenance());
    match self.registry.register(&mut SourceFd(&source.fd), token, interest_to_mio(interest)) {
      // This is the thread that polls, so no event comes before the record is in the table.
      Ok(()) => {
        lock(&self.table).insert(record.clone());
        IoResult::Ok(())
      }
      Err(e) => IoResult::Err(IoError { inner: e }),
    }
  }

  /// To be called at most once. `source` must be what `record` was registered with, here: else another source
  /// gets no more events, and the OS may give the address of `record` after it is freed.
  pub(crate) fn deregister(
    &self,
    record: &Arc<SocketRecord>,
    source: &mut Source,
  ) -> IoResult<()> {
    if let Err(e) = self.registry.deregister(&mut SourceFd(&source.fd)) {
      // The OS may still know the address, as when the descriptor was closed too early but a copy is open. So the table keeps the record.
      return IoResult::Err(IoError { inner: e });
    }
    let mut table = lock(&self.table);
    if !table.closed {
      table.release(record);
    }
    IoResult::Ok(())
  }

  /// `timer` must be of this reactor, and dropped by who waited for it.
  pub(crate) fn give_back(&self, id: ResourceId, timer: Arc<Timer>) {
    let mut table = lock(&self.table);
    if !table.closed {
      table.timers.push((id, timer));
    }
  }

  pub(crate) fn take_timers(&self) -> Vec<(ResourceId, Arc<Timer>)> {
    std::mem::take(&mut lock(&self.table).timers)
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

  fn socket_poller() -> (SocketPoller, InterruptHandle) {
    match SocketPoller::new() {
      IoResult::Ok(r) => r,
      IoResult::Err(e) => panic!("{e:?}"),
    }
  }

  fn register(socket_poller: &SocketPoller, id: u64, source: &impl OsSource, interest: Interest) -> Arc<SocketRecord> {
    let (record, _) = SocketRecord::new(ResourceId(id), socket_poller.driver.clone());
    let result = socket_poller.driver.register(&record, &mut Source::new(source), interest);
    assert!(matches!(result, IoResult::Ok(())));
    record
  }

  /// Of one poll, in order.
  fn poll(socket_poller: &mut SocketPoller) -> Vec<Event> {
    let IoResult::Ok(events) = socket_poller.poll(Some(Duration::from_millis(1000))) else { panic!("no poll") };
    let mut events: Vec<_> = events
      .iter()
      .map(|e| (socket_poller.get(&e.record_ref).id().0, e.mode == IoMode::Readable, e.error, e.read_closed, e.write_closed))
      .collect();
    events.sort_unstable();
    events
  }

  /// A pipe's end, which must stay open as long as this.
  struct Fd<'a, T>(&'a T);

  // SAFETY: the test below keeps its pipes open until after the last poll, and registers nothing later.
  unsafe impl<T: AsRawFd> OsSource for Fd<'_, T> {
    fn fd(&self) -> RawFd {
      self.0.as_raw_fd()
    }
  }

  const BOTH: Interest = Interest { readable: true, writable: true };

  #[test]
  #[cfg_attr(miri, ignore = "Miri cannot shut down a socket pair")]
  fn each_side_of_a_socket_is_reported() {
    let (mut socket_poller, _interrupt) = socket_poller();
    let pairs = [(); 4].map(|_| UnixStream::pair().unwrap());
    let [(quiet, _quiet), (gets, mut sends), (half, shuts), (closed, closes)] = pairs;
    sends.write_all(b"x").unwrap();
    shuts.shutdown(std::net::Shutdown::Write).unwrap();
    drop(closes);
    let sockets = [&quiet, &gets, &half, &closed];
    let _records: Vec<_> = (1..).zip(sockets).map(|(id, s)| register(&socket_poller, id, s, BOTH)).collect();
    assert_eq!(poll(&mut socket_poller), [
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
    let (mut socket_poller, _interrupt) = socket_poller();
    let (writer, reader) = mio::unix::pipe::new().unwrap();
    drop(writer);
    let _reader = register(&socket_poller, 1, &Fd(&reader), Interest::READABLE);
    let (mut writer, reader2) = mio::unix::pipe::new().unwrap();
    while writer.write(&[0; 4096]).is_ok() {}
    drop(reader2);
    let _writer = register(&socket_poller, 2, &Fd(&writer), Interest::WRITABLE);
    let events = poll(&mut socket_poller);
    assert!(events.iter().any(|&(id, reads, _, closed, _)| id == 1 && reads && closed), "{events:?}");
    assert!(events.iter().any(|&(id, reads, error, _, closed)| id == 2 && !reads && error && closed), "{events:?}");
  }

  /// A socket whose datagram the other end refused, and that end.
  fn refused(socket_poller: &SocketPoller, has_data: bool) -> (UdpSocket, std::net::UdpSocket) {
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
    register(socket_poller, 1, &socket, Interest::READABLE);
    socket.send(b"x").unwrap();
    (socket, deaf)
  }

  /// Only the next read can give that error.
  #[test]
  #[cfg_attr(miri, ignore = "Miri has no UDP")]
  fn an_error_alone_is_reported_to_who_reads() {
    let (mut socket_poller, _interrupt) = socket_poller();
    let _sockets = refused(&socket_poller, false);
    let events = poll(&mut socket_poller);
    assert!(events.iter().any(|&(id, reads, error, ..)| id == 1 && reads && error), "{events:?}");
  }

  /// With a datagram there, too, Linux does not say that the write side is closed.
  #[test]
  #[cfg(target_os = "linux")]
  #[cfg_attr(miri, ignore = "Miri has no UDP")]
  fn an_error_is_not_reported_to_who_writes() {
    let (mut socket_poller, _interrupt) = socket_poller();
    let _sockets = refused(&socket_poller, true);
    let mut events = poll(&mut socket_poller);
    if events == [(1, true, false, false, false)] {
      // The error came later than the look.
      events = poll(&mut socket_poller);
    }
    assert_eq!(events, [(1, true, true, false, false)]);
  }

  /// The other end resets the connection, as it is closed with data that it has not read.
  #[test]
  #[cfg(target_os = "linux")]
  #[cfg_attr(miri, ignore = "Miri does not reset connections")]
  fn a_reset_is_reported_to_both_sides() {
    let (mut socket_poller, _interrupt) = socket_poller();
    let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let mut ours = std::net::TcpStream::connect(listener.local_addr().unwrap()).unwrap();
    let mut theirs = listener.accept().unwrap().0;
    ours.write_all(b"xy").unwrap();
    // Now the data is there.
    theirs.read_exact(&mut [0]).unwrap();
    ours.set_nonblocking(true).unwrap();
    let ours = mio::net::TcpStream::from_std(ours);
    let _record = register(&socket_poller, 1, &ours, BOTH);
    assert_eq!(poll(&mut socket_poller), [(1, false, false, false, false)]);
    drop(theirs);
    assert_eq!(poll(&mut socket_poller), [(1, false, true, true, true), (1, true, true, true, true)]);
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
    let (mut socket_poller, _interrupt) = socket_poller();
    let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let ours = std::net::TcpStream::connect(listener.local_addr().unwrap()).unwrap();
    let mut theirs = listener.accept().unwrap().0;
    ours.set_nonblocking(true).unwrap();
    let ours = mio::net::TcpStream::from_std(ours);
    let record = register(&socket_poller, 1, &ours, Interest::READABLE);
    theirs.write_all(b"x").unwrap();
    assert_eq!(poll(&mut socket_poller), [(1, true, false, false, false)]);
    assert!(!record.has_urgent.load(Ordering::SeqCst));
    assert_eq!((&ours).read(&mut [0; 9]).unwrap(), 1);
    assert_eq!(unsafe { send(theirs.as_raw_fd(), b"!".as_ptr(), 1, MSG_OOB) }, 1);
    assert_eq!(poll(&mut socket_poller), [(1, true, false, false, false)]);
    assert!(record.has_urgent.load(Ordering::SeqCst));
    assert_eq!((&ours).read(&mut [0; 9]).unwrap_err().kind(), std::io::ErrorKind::WouldBlock);
  }

  /// More than fit into the first allocation of the list, and into one look at the OS. That is made smaller here, as many systems let a
  /// process open only 1024 files.
  #[test]
  fn many_events_are_all_reported() {
    let n = 300;
    let (mut socket_poller, _interrupt) = socket_poller();
    socket_poller.events = mio::Events::with_capacity(100);
    let pairs: Vec<_> = (0..n / 2).map(|_| UnixStream::pair().unwrap()).collect();
    let sockets = pairs.iter().flat_map(|(a, b)| [a, b]);
    let _records: Vec<_> = (1..).zip(sockets).map(|(id, s)| register(&socket_poller, id, s, BOTH)).collect();
    let mut events = Vec::new();
    while events.len() < n {
      let more = poll(&mut socket_poller);
      assert!((1..=100).contains(&more.len()), "{} of {n}", events.len());
      events.extend(more);
    }
    events.sort_unstable();
    assert_eq!(events, (1..=n as u64).map(|id| (id, false, false, false, false)).collect::<Vec<_>>());
  }

  #[test]
  fn an_interrupt_is_left_out() {
    let (mut socket_poller, interrupt) = socket_poller();
    let (socket, _other) = UnixStream::pair().unwrap();
    let _record = register(&socket_poller, 1, &socket, BOTH);
    interrupt.will_sleep();
    interrupt.wake();
    assert_eq!(poll(&mut socket_poller), [(1, false, false, false, false)]);
  }

  /// Deregistering moves another record in the table.
  #[test]
  fn each_record_knows_its_place() {
    let (mut socket_poller, _interrupt) = socket_poller();
    let pairs = [(); 4].map(|_| UnixStream::pair().unwrap());
    let mut sockets: Vec<_> = (1..).zip(&pairs).map(|(id, (s, _))| (register(&socket_poller, id, s, BOTH), s)).collect();
    // One in the middle, the first, the last, and the only one.
    for i in [1, 0, 1, 0] {
      let (record, socket) = sockets.remove(i);
      assert!(matches!(socket_poller.driver.deregister(&record, &mut Source::new(socket)), IoResult::Ok(())));
      let table = lock(&socket_poller.driver.table);
      assert_eq!(table.records.len(), sockets.len());
      assert!(sockets.iter().all(|(record, _)| Arc::ptr_eq(&table.records[record.place.load(Ordering::Relaxed)], record)));
      assert!(Arc::ptr_eq(table.released.last().unwrap(), &record));
    }
    assert!(!matches!(socket_poller.poll(Some(Duration::from_millis(0))), IoResult::Ok(events) if !events.is_empty()));
  }
}
