//! What the OS knows of the sockets. It has the address of an `IoResource` and returns it with
//! each event, so the registration keeps a reference to the resource.

#![cfg_attr(verus_keep_ghost, verus::trusted)]

use crate::io_resource::IoResource;
use crate::reactor::ext::interest_to_mio;
use crate::types::{Interest, IoError, IoResult, Source};
use std::sync::{Arc, Mutex, MutexGuard};
use vstd::prelude::*;

verus! {

/// What a socket needs of its reactor, also on another thread or after the reactor is gone.
#[verifier::external_body]
pub struct IoDriver {
  registry: mio::Registry,
  released: Mutex<Released>,
}

/// The reference of a registration: while this exists, the resource does.
#[verifier::external_body]
pub tracked struct IoRef {}

impl IoRef {
  pub uninterp spec fn resource(self) -> IoResource;
}

/// The right to deregister a resource, once.
#[verifier::external_body]
pub tracked struct IoKey {}

impl IoKey {
  pub uninterp spec fn resource(self) -> IoResource;
}

/// The address of the resource that an event is for.
#[verifier::external_body]
pub struct IoResourcePtr(*const IoResource);

impl IoResourcePtr {
  pub uninterp spec fn resource(&self) -> IoResource;

  #[verifier::external_body]
  #[inline(always)]
  pub(crate) fn get<'a>(&self, reference: Tracked<&'a IoRef>) -> (r: &'a IoResource)
    requires reference@.resource() == self.resource(),
    ensures *r == self.resource(),
  {
    // SAFETY: from `Arc::into_raw` in `register`, and that reference is still there.
    unsafe { &*self.0 }
  }
}

}

impl IoResourcePtr {
  pub(crate) fn from_token(token: mio::Token) -> Self {
    IoResourcePtr(std::ptr::with_exposed_provenance(token.0))
  }
}

struct Released {
  resources: Vec<Arc<IoResource>>,
  /// Nothing will poll again.
  closed: bool,
}

/// Nothing here runs foreign code under the lock.
fn lock<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
  mutex.lock().unwrap_or_else(|e| e.into_inner())
}

impl IoDriver {
  pub(crate) fn new(poll: &mio::Poll) -> std::io::Result<Arc<Self>> {
    Ok(Arc::new(IoDriver {
      registry: poll.registry().try_clone()?,
      released: Mutex::new(Released { resources: Vec::new(), closed: false }),
    }))
  }

  /// Frees what was released before now. Call it only when no event of an earlier poll is
  /// still to be looked at.
  pub(crate) fn free_released(&self) {
    let resources = std::mem::take(&mut lock(&self.released).resources);
    drop(resources);
  }

  /// As `free_released`, for when there will be no more polls.
  pub(crate) fn close(&self) {
    let mut released = lock(&self.released);
    released.closed = true;
    let resources = std::mem::take(&mut released.resources);
    drop(released);
    drop(resources);
  }

  pub(crate) fn register(
    &self,
    resource: &Arc<IoResource>,
    source: &mut Source,
    interest: Interest,
  ) -> IoResult<()> {
    let registration = Arc::into_raw(resource.clone());
    let token = mio::Token(registration.expose_provenance());
    match self.registry.register(source.inner, token, interest_to_mio(interest)) {
      Ok(()) => IoResult::Ok(()),
      Err(e) => {
        // SAFETY: from `into_raw` just above, and the OS did not take it.
        drop(unsafe { Arc::from_raw(registration) });
        IoResult::Err(IoError { inner: e })
      }
    }
  }

  /// # Safety
  ///
  /// `source` must be what `resource` was registered with, here, and this must be called at
  /// most once: it gives up the registration's reference.
  pub(crate) unsafe fn deregister(
    &self,
    resource: &Arc<IoResource>,
    source: &mut Source,
  ) -> IoResult<()> {
    if let Err(e) = self.registry.deregister(source.inner) {
      // The OS may still know the address, so the registration keeps its reference for good.
      return IoResult::Err(IoError { inner: e });
    }
    // SAFETY: `register` made this reference, and the caller promises that it is still there.
    let registration = unsafe { Arc::from_raw(Arc::as_ptr(resource)) };
    let mut released = lock(&self.released);
    if !released.closed {
      // The events of the last poll may still name it.
      released.resources.push(registration);
    } else {
      drop(released);
      drop(registration);
    }
    IoResult::Ok(())
  }
}
