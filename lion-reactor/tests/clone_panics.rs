//! A park clones a socket's waker after it woke others. That is foreign code too.

use lion_reactor::{Interest, IoResult, Reactor, ReactorGuard, ReactorHandle, Source, Waker};
use mio::net::UnixStream;
use std::cell::RefCell;
use std::io::Write;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::rc::Rc;
use std::sync::Arc;
use std::task::{RawWaker, RawWakerVTable, Wake};

struct Panics;

impl Wake for Panics {
  fn wake(self: Arc<Self>) {
    panic!("a timer's waker");
  }
}

static CLONE_PANICS: RawWakerVTable =
  RawWakerVTable::new(|_| panic!("a socket's waker is cloned"), |_| {}, |_| {}, |_| {});

#[test]
fn a_panic_from_one_park_does_not_come_out_of_the_next() {
  let IoResult::Ok((reactor, _interrupt)) = Reactor::new() else { panic!() };
  let reactor = Rc::new(RefCell::new(reactor));
  let _guard = ReactorGuard::new(Some(reactor.clone()));
  let (a, mut b) = UnixStream::pair().unwrap();
  let handle = ReactorHandle::new();
  let source = &mut Source::new(&a);
  let IoResult::Ok(resource) = handle.register_io_resource(source, Interest::READABLE) else { panic!() };
  let park = || catch_unwind(AssertUnwindSafe(|| { reactor.borrow_mut().park(Some(lion_reactor::Duration::from_millis(5))); }));
  assert!(park().is_ok());
  // SAFETY: it has no data.
  let waker = unsafe { std::task::Waker::from_raw(RawWaker::new(std::ptr::null(), &CLONE_PANICS)) };
  handle.set_waker(&resource, Interest::READABLE, Waker::from_std(waker));
  let IoResult::Ok(_timer) = handle.register_timer(lion_reactor::Instant::now(), Waker::from_std(Arc::new(Panics).into())) else { panic!() };
  b.write_all(b"x").unwrap();
  std::thread::sleep(std::time::Duration::from_millis(10));
  assert!(park().is_err());
  // Nobody is woken any more.
  let next = park();
  assert!(next.is_ok(), "the next park got the panic: {:?}", next.unwrap_err().downcast_ref::<&str>());
}
