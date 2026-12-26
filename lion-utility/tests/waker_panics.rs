//! A user's waker that panics, inside a park or while `sync` wakes several. The OS does not send the other
//! events of a park again, and who is to be woken has left its queue: so all must be handled all the same.

use lion_executor::Runtime;
use lion_utility::net::TcpStream;
use lion_utility::sync::{broadcast, mpsc, oneshot, Notify, Semaphore};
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

/// Three wait, and the wakers of the first two panic. All must be called: they have left the queue. The
/// panic of the first goes on.
#[track_caller]
fn a_panic_keeps_no_other_from_its_wake<F: Future>(wait: impl Fn() -> F, serve_all: impl FnOnce()) {
  let n_wakes = Arc::new(AtomicUsize::new(0));
  let waker = |message: Option<&'static str>| {
    struct Wakes(Arc<AtomicUsize>, Option<&'static str>);
    impl Wake for Wakes {
      fn wake(self: Arc<Self>) {
        self.0.fetch_add(1, SeqCst);
        if let Some(message) = self.1 {
          std::panic::panic_any(message);
        }
      }
    }
    Waker::from(Arc::new(Wakes(n_wakes.clone(), message)))
  };
  let mut waiters = [Some("first"), Some("second"), None].map(|message| (Box::pin(wait()), waker(message)));
  for (future, waker) in &mut waiters {
    assert!(future.as_mut().poll(&mut Context::from_waker(waker)).is_pending());
  }
  let panic = catch_unwind(AssertUnwindSafe(serve_all)).unwrap_err();
  assert_eq!(panic.downcast_ref(), Some(&"first"));
  assert_eq!(n_wakes.load(SeqCst), 3);
}

#[test]
fn a_waker_that_panics() {
  let semaphore = Semaphore::new(0);
  a_panic_keeps_no_other_from_its_wake(|| semaphore.acquire(), || semaphore.add_permits(3));
  a_panic_keeps_no_other_from_its_wake(|| semaphore.acquire_many(9), || semaphore.close());
  let notify = Notify::new();
  a_panic_keeps_no_other_from_its_wake(|| notify.notified(), || notify.notify_waiters());
}

/// Whether `waits` still waits after `serve` woke a waker that panics, and how often its own was woken.
#[track_caller]
fn wakes_after_a_panic(panics: impl Future, waits: impl Future, serve: impl FnOnce()) -> usize {
  let (panicking, n_wakes) = (Arc::new(Panicking::default()), Arc::new(AtomicUsize::new(0)));
  let counts = n_wakes.clone();
  let counting = Arc::new(Calls(move || { counts.fetch_add(1, SeqCst); })).into();
  let (mut panics, mut waits) = (Box::pin(panics), Box::pin(waits));
  assert!(panics.as_mut().poll(&mut Context::from_waker(&panicking.clone().into())).is_pending());
  assert!(waits.as_mut().poll(&mut Context::from_waker(&counting)).is_pending());
  assert_eq!(message(catch_unwind(AssertUnwindSafe(serve))), "a user's waker");
  assert_eq!(panicking.0.load(SeqCst), 1);
  assert!(waits.as_mut().poll(&mut Context::from_waker(&counting)).is_ready());
  n_wakes.load(SeqCst)
}

#[test]
fn a_oneshot_receivers_waker_that_panics_keeps_no_sender_asleep() {
  let (mut tx, rx) = oneshot::channel::<u8>();
  let rx = Arc::new(Mutex::new(rx));
  let recv = std::future::poll_fn(|cx| pin!(&mut *rx.lock().unwrap()).poll(cx));
  assert_eq!(wakes_after_a_panic(recv, tx.closed(), || rx.lock().unwrap_or_else(|e| e.into_inner()).close()), 1);
}

#[test]
fn a_queued_senders_waker_that_panics() {
  let full = || {
    let (tx, rx) = mpsc::channel(1);
    tx.try_send(Arc::new(1)).unwrap();
    (tx, rx)
  };

  // Those in `closed` are woken all the same.
  let (tx, mut rx) = full();
  assert_eq!(wakes_after_a_panic(tx.reserve(), tx.closed(), || rx.close()), 1);

  // The value in the queue is dropped all the same.
  let (tx, rx) = mpsc::channel(1);
  let value = Arc::new(1);
  tx.try_send(value.clone()).unwrap();
  assert_eq!(wakes_after_a_panic(tx.reserve(), tx.closed(), move || drop(rx)), 1);
  assert_eq!(Arc::strong_count(&value), 1);

  // No value is lost, so the panic is not passed on.
  type Receive = fn(&mut mpsc::Receiver<Arc<i32>>) -> Option<Arc<i32>>;
  let try_recv: Receive = |rx| rx.try_recv().ok();
  let recv: Receive = |rx| match rx.poll_recv(&mut Context::from_waker(Waker::noop())) {
    Poll::Ready(value) => value,
    Poll::Pending => None,
  };
  let recv_many: Receive = |rx| {
    let mut buffer = Vec::new();
    let n = rx.poll_recv_many(&mut Context::from_waker(Waker::noop()), &mut buffer, 9);
    assert!(matches!(n, Poll::Ready(1)));
    buffer.pop()
  };
  for receive in [try_recv, recv, recv_many] {
    let (tx, mut rx) = full();
    let waker = Arc::new(Panicking::default());
    let mut reserve = pin!(tx.reserve());
    assert!(reserve.as_mut().poll(&mut Context::from_waker(&waker.clone().into())).is_pending());
    assert_eq!(receive(&mut rx), Some(Arc::new(1)));
    assert_eq!(waker.0.load(SeqCst), 1);
    assert!(reserve.as_mut().poll(&mut Context::from_waker(Waker::noop())).is_ready());
  }
}

#[derive(Clone)]
struct PanickingValue;

impl Drop for PanickingValue {
  fn drop(&mut self) {
    panic!("a value");
  }
}

/// Two panics at once would abort the process.
#[test]
fn a_waker_and_then_a_value_of_a_broadcast_panic() {
  let waker = Waker::from(Arc::new(Panicking::default()));
  let mut cx = Context::from_waker(&waker);

  // `send` into a full channel wakes a receiver, and drops the oldest value.
  let (tx, seen_none) = broadcast::channel(1);
  assert!(tx.send(PanickingValue).is_ok());
  let mut waits = tx.subscribe();
  let mut recv = Box::pin(waits.recv());
  assert!(recv.as_mut().poll(&mut cx).is_pending());
  assert_eq!(message(catch_unwind(AssertUnwindSafe(|| drop(tx.send(PanickingValue))))), "a user's waker");
  // The second value is still in there, and would panic here.
  std::mem::forget(recv);
  std::mem::forget((waits, seen_none));
  std::mem::forget(tx);

  // The last receiver wakes who waits in `closed`, and drops what it has not seen.
  let (tx, rx) = broadcast::channel(1);
  let mut closed = pin!(tx.closed());
  assert!(closed.as_mut().poll(&mut cx).is_pending());
  assert!(tx.send(PanickingValue).is_ok());
  assert_eq!(message(catch_unwind(AssertUnwindSafe(|| drop(rx)))), "a user's waker");
}
