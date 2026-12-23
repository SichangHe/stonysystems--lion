//! More fixed orders of events for a socket that is used on another thread than its reactor's.
//! The short reads and writes are caught in the C functions `recv` and `send`, which std calls.
#![cfg(all(target_os = "linux", not(miri)))]

use lion_executor::Runtime;
use lion_utility::net::{AsyncFd, TcpStream};
use lion_utility::time::{sleep, timeout, Duration};
use std::cell::RefCell;
use std::ffi::{c_int, c_void};
use std::future::{poll_fn, Future};
use std::io::{ErrorKind, Read, Write};
use std::os::unix::net::UnixStream;
use std::pin::{pin, Pin};
use std::ptr::null;
use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};
use std::sync::{mpsc, Arc, Mutex};
use std::task::{Context, Wake, Waker};
use std::thread;
use tokio::io::{AsyncRead, AsyncReadExt, AsyncWriteExt, Interest, ReadBuf};

const BOUND: Duration = Duration::from_secs(5);

type Hook = Box<dyn FnOnce(isize)>;

thread_local! {
  /// Runs once, after the next `recv` or `send` of this thread and before it returns.
  static AFTER_CALL: RefCell<Option<Hook>> = const { RefCell::new(None) };
}

fn run_hook(n: isize) {
  if let Some(hook) = AFTER_CALL.with(|h| h.borrow_mut().take()) {
    hook(n);
  }
}

unsafe extern "C" {
  fn recvfrom(fd: c_int, buf: *mut c_void, len: usize, flags: c_int, addr: *mut c_void, n: *mut u32) -> isize;
  fn sendto(fd: c_int, buf: *const c_void, len: usize, flags: c_int, addr: *const c_void, n: u32) -> isize;
  fn __errno_location() -> *mut c_int;
}

/// SAFETY: as libc's `recv`, which this replaces in this program.
#[unsafe(no_mangle)]
unsafe extern "C" fn recv(fd: c_int, buf: *mut c_void, len: usize, flags: c_int) -> isize {
  let n = unsafe { recvfrom(fd, buf, len, flags, std::ptr::null_mut(), std::ptr::null_mut()) };
  let errno = unsafe { *__errno_location() };
  run_hook(n);
  unsafe { *__errno_location() = errno };
  n
}

/// SAFETY: as libc's `send`, which this replaces in this program.
#[unsafe(no_mangle)]
unsafe extern "C" fn send(fd: c_int, buf: *const c_void, len: usize, flags: c_int) -> isize {
  let n = unsafe { sendto(fd, buf, len, flags, null(), 0) };
  let errno = unsafe { *__errno_location() };
  run_hook(n);
  unsafe { *__errno_location() = errno };
  n
}

async fn pair() -> (TcpStream, std::net::TcpStream) {
  let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
  let stream = TcpStream::connect(listener.local_addr().unwrap()).await.unwrap();
  (stream, listener.accept().unwrap().0)
}

/// As in `socket_threads.rs`.
fn elsewhere<S: Send + 'static, T: Future<Output = ()>>(
  make: impl AsyncFnOnce() -> S,
  test: impl FnOnce(S, Arc<dyn Fn() + Send + Sync>) -> T + Send + 'static,
) {
  Runtime::new().unwrap().block_on(async {
    let (socket, (mut marker, marker_peer)) = (make().await, pair().await);
    let (noted, wait) = mpsc::channel();
    let wait = Mutex::new((marker_peer, wait));
    let wait_noted = move || {
      let mut wait = wait.lock().unwrap();
      wait.0.write_all(b"x").unwrap();
      wait.1.recv().unwrap();
    };
    let tester = thread::spawn(move || {
      let wait_noted = Arc::new(wait_noted);
      Runtime::new().unwrap().block_on(async {
        timeout(BOUND, test(socket, wait_noted.clone())).await.expect("the event was lost")
      })
    });
    while marker.read_u8().await.is_ok() {
      noted.send(()).unwrap();
    }
    tester.join().unwrap();
  });
}

#[test]
fn a_short_read_keeps_an_event_that_came_since() {
  elsewhere(pair, |(mut stream, mut peer), wait_noted| async move {
    peer.write_all(b"a").unwrap();
    wait_noted();
    let (n_read, short) = mpsc::channel();
    AFTER_CALL.set(Some(Box::new(move |n| {
      n_read.send(n).unwrap();
      peer.write_all(b"b").unwrap();
      wait_noted();
      std::mem::forget(peer);
    })));
    let mut data = [0; 8];
    assert_eq!(stream.read(&mut data).await.unwrap(), 1);
    assert_eq!(short.try_recv(), Ok(1), "the hook did not see the read");
    assert_eq!(stream.read(&mut data).await.unwrap(), 1);
    assert_eq!(data[0], b'b');
  });
}

#[test]
fn a_short_write_keeps_an_event_that_came_since() {
  elsewhere(pair, |(mut stream, mut peer), wait_noted| async move {
    let (n_written, short) = mpsc::channel();
    AFTER_CALL.set(Some(Box::new(move |n| {
      n_written.send(n).unwrap();
      peer.read_exact(&mut vec![0; n as usize]).unwrap();
      wait_noted();
      std::mem::forget(peer);
    })));
    let data = vec![7; 50_000_000];
    let n = stream.write(&data).await.unwrap();
    assert_eq!(short.try_recv(), Ok(n as isize), "the hook did not see the write");
    assert!(n < data.len());
    assert!(stream.write(&data[..1]).await.unwrap() == 1);
  });
}

/// Runs `on_wake` when it is woken.
struct OnWake<F>(F);

impl<F: Fn() + Send + Sync> Wake for OnWake<F> {
  fn wake(self: Arc<Self>) {
    (self.0)()
  }
}

/// The timer's waker polls the socket inside the park that has also polled the socket's event.
#[test]
fn a_waker_that_polls_a_socket_inside_a_park_misses_no_event() {
  Runtime::new().unwrap().block_on(async {
    let (mut stream, mut peer) = pair().await;
    assert_eq!(stream.try_read(&mut [0; 8]).unwrap_err().kind(), ErrorKind::WouldBlock);
    let n_wakes = Arc::new(AtomicUsize::new(0));
    let polls = Arc::new(Mutex::new(Vec::new()));
    let (counter, log) = (n_wakes.clone(), polls.clone());
    let slot = Arc::new(Mutex::new(None::<TcpStream>));
    let in_park = slot.clone();
    let waker = Waker::from(Arc::new(OnWake(move || {
      let socket_waker = Waker::from(Arc::new(OnWake({
        let counter = counter.clone();
        move || {
          counter.fetch_add(1, SeqCst);
        }
      })));
      let mut data = [0; 8];
      let mut stream = in_park.lock().unwrap();
      let stream = Pin::new(stream.as_mut().unwrap());
      let poll = stream.poll_read(&mut Context::from_waker(&socket_waker), &mut ReadBuf::new(&mut data));
      log.lock().unwrap().push(poll.is_pending());
    })));
    // Not ready any more, and no waker of its own.
    let mut data = [0; 8];
    poll_fn(|cx| {
      assert!(Pin::new(&mut stream).poll_read(cx, &mut ReadBuf::new(&mut data)).is_pending());
      std::task::Poll::Ready(())
    })
    .await;
    *slot.lock().unwrap() = Some(stream);
    let mut timer = pin!(sleep(Duration::from_millis(5)));
    assert!(timer.as_mut().poll(&mut Context::from_waker(&waker)).is_pending());
    // Both are due at the next park.
    peer.write_all(b"x").unwrap();
    thread::sleep(std::time::Duration::from_millis(20));
    sleep(Duration::from_millis(50)).await;
    assert_eq!(*polls.lock().unwrap(), [true], "the timer's waker found the socket not ready");
    assert_eq!(n_wakes.load(SeqCst), 1, "the event was lost");
  });
}

/// Reading does not answer, writing does, and then an event for reading comes.
#[test]
fn a_guard_for_both_directions_holds_what_was_seen_last() {
  let make = async || {
    let (socket, peer) = UnixStream::pair().unwrap();
    socket.set_nonblocking(true).unwrap();
    (AsyncFd::new(socket).unwrap(), peer)
  };
  elsewhere(make, |(fd, mut peer), wait_noted| async move {
    let both = Interest::READABLE | Interest::WRITABLE;
    let mut guard = fd.readable().await.unwrap();
    guard.clear_ready();
    // Waits for reading in vain, then finds that it can write.
    let mut guard = fd.ready(both).await.unwrap();
    assert!(guard.ready().is_writable() && !guard.ready().is_readable());
    peer.write_all(b"x").unwrap();
    wait_noted();
    guard.clear_ready();
    // The event was for reading, and came after the guard was made.
    let mut guard = fd.readable().await.unwrap();
    assert_eq!(guard.get_inner().read(&mut [0; 8]).unwrap(), 1);
    guard.clear_ready();
    assert!(timeout(Duration::from_millis(20), fd.readable()).await.is_err());
  });
}

/// Each byte is one event, and whoever reads it answers.
#[test]
fn several_threads_wait_for_one_stream() {
  const ROUNDS: usize = 20_000;
  Runtime::new().unwrap().block_on(async {
    let (stream, mut peer) = pair().await;
    let stream = Arc::new(stream);
    let (all_done, mut done) = lion_utility::sync::mpsc::channel::<()>(1);
    let mut threads = Vec::new();
    for _ in 0..3 {
      let (stream, done) = (stream.clone(), all_done.clone());
      threads.push(thread::spawn(move || {
        let _done = done;
        Runtime::new().unwrap().block_on(async {
          loop {
            stream.readable().await.unwrap();
            match stream.try_read(&mut [0; 8]) {
              Ok(0) => return,
              Ok(_) => assert_eq!(stream.try_write(b"y").unwrap(), 1),
              Err(e) => assert_eq!(e.kind(), ErrorKind::WouldBlock),
            }
          }
        })
      }));
    }
    drop(all_done);
    threads.push(thread::spawn(move || {
      peer.set_nodelay(true).unwrap();
      peer.set_read_timeout(Some(BOUND)).unwrap();
      for round in 0..ROUNDS {
        for _ in 0..round * 7 % 300 {
          std::hint::spin_loop();
        }
        peer.write_all(b"x").unwrap();
        peer.read_exact(&mut [0]).expect("an event was lost");
      }
    }));
    assert!(done.recv().await.is_none());
    threads.into_iter().for_each(|t| t.join().unwrap());
  });
}
