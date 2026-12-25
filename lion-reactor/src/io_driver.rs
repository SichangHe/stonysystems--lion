//! What the OS knows of the sockets. It has the address of a `SocketRecord` and returns it with
//! each event, so `register` leaves a reference to the record.

#![cfg_attr(verus_keep_ghost, verus::trusted)]

use crate::io_resource::SocketRecord;
use crate::spec::types::SourceView;
use crate::types::{
  Duration, Interest, InterruptHandle, InterruptHandleInner, IoError, IoEvent, IoMode, IoResult,
  Source,
};
use std::sync::{Arc, Mutex, MutexGuard};
use vstd::prelude::*;

verus! {

/// What a socket needs of its reactor, also on another thread or after the reactor is gone.
#[verifier::external_body]
pub struct IoDriver {
  registry: mio::Registry,
  released: Mutex<Released>,
}

/// The address of the record of the socket that an event is for.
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
  /// By ID, the records that are not freed. `register` leaves a reference to each.
  pub uninterp spec fn records(&self) -> Map<nat, SocketRecord>;

  /// By ID, the sockets that this reactor registered and has not deregistered itself. One that
  /// was deregistered on another thread stays here.
  pub uninterp spec fn sources(&self) -> Map<nat, SourceView>;

  /// The record that this is the address of is not freed.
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
    // SAFETY: from `Arc::into_raw` in `register`. That reference is still there, and stays while
    // `self` is borrowed: only `free_released` drops it.
    unsafe { &*ptr.0 }
  }

  /// Frees what was deregistered before now, also on other threads: the proofs cannot know what
  /// that is. Call it when the events of the last poll are done with.
  #[verifier::external_body]
  pub(crate) fn free_released(&mut self)
    ensures
      final(self).records() <= old(self).records(),
      final(self).sources() == old(self).sources(),
  {
    let records = std::mem::take(&mut lock(&self.driver.released).records);
    drop(records);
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
      released: Mutex::new(Released { records: Vec::new(), closed: false }),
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
  /// Frees what was released, and lets later deregistrations free at once: there will be no
  /// more polls.
  pub(crate) fn close(&mut self) {
    let mut released = lock(&self.driver.released);
    released.closed = true;
    let records = std::mem::take(&mut released.records);
    drop(released);
    drop(records);
  }
}

fn interest_to_mio(interest: Interest) -> mio::Interest {
  match (interest.readable, interest.writable) {
    (true, true) => mio::Interest::READABLE.add(mio::Interest::WRITABLE),
    (true, false) => mio::Interest::READABLE,
    (false, true) => mio::Interest::WRITABLE,
    (false, false) => mio::Interest::READABLE,
  }
}

fn collect_io_events(mio_events: &mio::event::Events) -> Vec<IoEvent> {
  let mut events = Vec::with_capacity(64);
  for e in mio_events.iter() {
    if e.token() == INTERRUPT {
      continue;
    }
    let record_ref = || EventSocketRecordRef(std::ptr::with_exposed_provenance(e.token().0));
    let error = e.is_error();
    let read_closed = e.is_read_closed();
    let write_closed = e.is_write_closed();
    if e.is_readable() {
      events.push(IoEvent {
        record_ref: record_ref(),
        mode: IoMode::Readable,
        error,
        read_closed,
        write_closed,
      });
    }
    if e.is_writable() {
      events.push(IoEvent {
        record_ref: record_ref(),
        mode: IoMode::Writable,
        error,
        read_closed,
        write_closed,
      });
    }
  }
  events
}

struct Released {
  records: Vec<Arc<SocketRecord>>,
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
    record: &Arc<SocketRecord>,
    source: &mut Source,
    interest: Interest,
  ) -> IoResult<()> {
    let record_ref = Arc::into_raw(record.clone());
    let token = mio::Token(record_ref.expose_provenance());
    match self.registry.register(source.inner, token, interest_to_mio(interest)) {
      Ok(()) => IoResult::Ok(()),
      Err(e) => {
        // SAFETY: from `into_raw` just above. An `OsSource` that fails did not register it.
        drop(unsafe { Arc::from_raw(record_ref) });
        IoResult::Err(IoError { inner: e })
      }
    }
  }

  /// # Safety
  ///
  /// `source` must be what `record` was registered with, here, and this must be called at
  /// most once: it gives up the reference that `register` left.
  pub(crate) unsafe fn deregister(
    &self,
    record: &Arc<SocketRecord>,
    source: &mut Source,
  ) -> IoResult<()> {
    if let Err(e) = self.registry.deregister(source.inner) {
      // The OS may still know the address, so the reference of `register` stays for good.
      return IoResult::Err(IoError { inner: e });
    }
    // SAFETY: `register` made this reference, and the caller promises that it is still there.
    let record = unsafe { Arc::from_raw(Arc::as_ptr(record)) };
    let mut released = lock(&self.released);
    if !released.closed {
      // The events of the last poll may still name it.
      released.records.push(record);
    } else {
      drop(released);
      drop(record);
    }
    IoResult::Ok(())
  }
}
