//! The two halves of one stream, on one thread. Miri would reject two exclusive references to the stream, with its default rules
//! (Stacked Borrows): `MIRIFLAGS="-Zmiri-disable-isolation -Zmiri-permissive-provenance" cargo +nightly miri test --test stream_halves`.
//! Without Miri, this only checks that the destructor ran and could write.
#![forbid(unsafe_code)]

use lion_executor::Runtime;
use lion_utility::net::{TcpListener, TcpStream};
use std::cell::RefCell;
use std::pin::Pin;
use std::sync::Arc;
use std::task::{Context, Poll, Wake, Waker};
use tokio::io::{AsyncRead, AsyncWrite, ReadBuf};

thread_local! {
  static WRITE_HALF: RefCell<Option<Pin<Box<dyn AsyncWrite>>>> = const { RefCell::new(None) };
  static N_WRITES: RefCell<usize> = const { RefCell::new(0) };
}

struct WritesOnDrop;

impl Wake for WritesOnDrop {
  fn wake(self: Arc<Self>) {}
}

impl Drop for WritesOnDrop {
  fn drop(&mut self) {
    WRITE_HALF.with_borrow_mut(|half| if let Some(half) = half {
      let result = half.as_mut().poll_write(&mut Context::from_waker(Waker::noop()), b"x");
      assert!(matches!(result, Poll::Ready(Ok(1))));
      N_WRITES.with_borrow_mut(|n| *n += 1);
    });
  }
}

/// The second poll of the read half replaces the waker of the first, whose destructor uses the write half.
#[test]
fn a_waker_dropped_in_a_poll_of_one_half_may_use_the_other() {
  Runtime::new().unwrap().block_on(async {
    let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let stream = TcpStream::connect(listener.local_addr().unwrap()).await.unwrap();
    let _peer = listener.accept().await.unwrap();
    let (mut read, write) = stream.into_split();
    WRITE_HALF.set(Some(Box::pin(write)));
    let mut memory = [0; 4];
    let first = Waker::from(Arc::new(WritesOnDrop));
    let poll = Pin::new(&mut read).poll_read(&mut Context::from_waker(&first), &mut ReadBuf::new(&mut memory));
    assert!(poll.is_pending());
    drop(first); // The socket still has a clone.
    assert_eq!(N_WRITES.take(), 0);
    let poll = Pin::new(&mut read).poll_read(&mut Context::from_waker(Waker::noop()), &mut ReadBuf::new(&mut memory));
    assert!(poll.is_pending());
    assert_eq!(N_WRITES.take(), 1);
    WRITE_HALF.take();
  });
}
