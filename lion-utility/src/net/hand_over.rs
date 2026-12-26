//! A worker registers a socket for somebody who cannot: only the thread of a reactor can register with it.
#![cfg_attr(verus_keep_ghost, verus::trusted)]

use crate::net::io::ENDED;
use crate::net::waiters::Waiters;
use lion_reactor::{Interest, IoResult, OsSource, ReactorHandle, ReactorId, SocketRecordRef};
use std::io::{Error, Result};
use std::os::fd::RawFd;
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};

/// With the current reactor.
pub(crate) fn register(source: &impl OsSource, interest: Interest) -> Result<SocketRecordRef> {
  match ReactorHandle::new().register_io_resource(source, interest) {
    IoResult::Ok(record_ref) => Ok(record_ref),
    IoResult::Err(e) => Err(e.into()),
  }
}

/// What the socket and the worker that was asked share.
pub(crate) struct Asked {
  slot: Mutex<Slot>,
  interest: Interest,
  pub(crate) worker: ReactorId,
  waiters: [Arc<Waiters>; 2],
}

struct Slot {
  /// Open as long as it is here: the socket takes it away before it closes it.
  source: Option<Fd>,
  result: Option<Result<SocketRecordRef>>,
}

struct Fd(RawFd);

// SAFETY: the socket takes it out of the slot before it closes it, and deregisters first if it was registered.
unsafe impl OsSource for Fd {
  fn fd(&self) -> RawFd {
    self.0
  }
}

impl Asked {
  pub(crate) fn new(source: &impl OsSource, interest: Interest, worker: ReactorId, waiters: [&Arc<Waiters>; 2]) -> Arc<Self> {
    let slot = Slot { source: Some(Fd(source.fd())), result: None };
    Arc::new(Asked { slot: Mutex::new(slot), interest, worker, waiters: waiters.map(Arc::clone) })
  }

  fn slot(&self) -> MutexGuard<'_, Slot> {
    self.slot.lock().unwrap_or_else(PoisonError::into_inner)
  }

  /// Takes the result, if there is one. With `withdraw` there will be none later.
  pub(crate) fn result(&self, withdraw: bool) -> Option<Result<SocketRecordRef>> {
    let mut slot = self.slot();
    if withdraw {
      slot.source = None;
    }
    slot.result.take()
  }

  /// To be run by the worker, as a task. A thief may run it instead. Then the socket is registered there, and stays there.
  pub(crate) fn answer(self: Arc<Self>) -> impl std::future::Future<Output = ()> + Send + 'static {
    let answers = Answers(self);
    async move { answers.0.end(|source, interest| register(source, interest)) }
  }

  fn end(&self, result: impl FnOnce(&Fd, Interest) -> Result<SocketRecordRef>) {
    let mut slot = self.slot();
    let Some(source) = slot.source.take() else { return };
    slot.result = Some(result(&source, self.interest));
    drop(slot);
    self.waiters.iter().for_each(|waiters| waiters.wake_all());
  }
}

/// If the worker's runtime ends before this ran, that is the answer.
struct Answers(Arc<Asked>);

impl Drop for Answers {
  fn drop(&mut self) {
    self.0.end(|_, _| Err(Error::other(ENDED)));
  }
}
