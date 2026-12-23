//! A user's waker that panics inside a park. The OS does not send the other events of that park
//! again, so they must be handled all the same.

use lion_executor::Runtime;
use lion_utility::net::TcpStream;
use lion_utility::time::{sleep, timeout};
use std::future::Future;
use std::io::Write;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::pin::pin;
use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};
use std::sync::{Arc, Mutex};
use std::task::{Context, Poll, Wake, Waker};
use std::time::Duration;
use tokio::io::{AsyncRead, AsyncReadExt, ReadBuf};

/// When the timers are due. They must be registered before, also on a busy machine.
const DUE: Duration = Duration::from_millis(if cfg!(miri) { 1000 } else { 100 });
const SHORT: Duration = Duration::from_millis(20);

#[derive(Default)]
struct Panicking(AtomicUsize);

impl Wake for Panicking {
  fn wake(self: Arc<Self>) {
    self.0.fetch_add(1, SeqCst);
    panic!("a user's waker");
  }
}

#[test]
fn a_timers_panicking_waker_loses_no_socket_event_and_no_other_timer() {
  let waker = Arc::new(Panicking::default());
  let rt = Runtime::new().unwrap();
  let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
  let mut stream = rt.block_on(TcpStream::connect(listener.local_addr().unwrap())).unwrap();
  let mut peer = listener.accept().unwrap().0;
  let panicking = waker.clone().into();
  let mut timers = [(); 3].map(|_| Box::pin(sleep(DUE)));
  let panic = catch_unwind(AssertUnwindSafe(|| {
    rt.block_on(async {
      std::future::poll_fn(|cx| {
        // After this, only a new event makes the stream ready.
        let mut data = [0; 8];
        assert!(pin!(&mut stream).poll_read(cx, &mut ReadBuf::new(&mut data)).is_pending());
        for timer in &mut timers {
          assert!(timer.as_mut().poll(&mut Context::from_waker(&panicking)).is_pending());
        }
        // One park finds the timers due and the event there.
        peer.write_all(b"x").unwrap();
        std::thread::sleep(DUE + SHORT);
        Poll::<()>::Pending
      })
      .await
    })
  }));
  let message = *panic.unwrap_err().downcast::<&str>().unwrap();
  assert_eq!((message, waker.0.load(SeqCst)), ("a user's waker", 3));
  let read = rt.block_on(timeout(Duration::from_secs(5), stream.read_u8()));
  assert_eq!(read.expect("the event was lost").unwrap(), b'x');
}

/// A waker that runs a runtime of its own. A waker of that one panics too.
struct Nesting(Mutex<Vec<&'static str>>);

impl Wake for Nesting {
  fn wake(self: Arc<Self>) {
    let waker = || panic!("an inner waker");
    let inner = catch_unwind(|| block_on_with_timers([Arc::new(Calls(waker)).into()]));
    self.0.lock().unwrap().push(message(inner));
    // The inner park has raised its panic, so nothing is left for this one.
    block_on_with_timers([]);
  }
}

struct Calls<F>(F);

impl<F: Fn() + Send + Sync> Wake for Calls<F> {
  fn wake(self: Arc<Self>) {
    (self.0)()
  }
}

fn message(result: std::thread::Result<()>) -> &'static str {
  result.map_or_else(|panic| *panic.downcast::<&str>().unwrap(), |()| "no panic")
}

/// All wakers are woken in one park.
fn block_on_with_timers<const N: usize>(wakers: [Waker; N]) {
  Runtime::new().unwrap().block_on(async {
    let mut timers = [(); N].map(|_| Box::pin(sleep(DUE)));
    for (timer, waker) in timers.iter_mut().zip(&wakers) {
      assert!(timer.as_mut().poll(&mut Context::from_waker(waker)).is_pending());
    }
    std::thread::sleep(DUE + SHORT);
    sleep(SHORT).await;
  })
}

/// Whichever of the outer wakers comes first.
#[test]
fn nested_parks_raise_their_own_panics() {
  let nesting = Arc::new(Nesting(Mutex::default()));
  let nests = || Waker::from(nesting.clone());
  let panics = Arc::new(Calls(|| panic!("an outer waker"))).into();
  let outer = catch_unwind(|| block_on_with_timers([nests(), panics, nests()]));
  assert_eq!(message(outer), "an outer waker");
  assert_eq!(*nesting.0.lock().unwrap(), ["an inner waker"; 2]);
}
