//! Attacks on the runtime with work stealing after its merge with the others (authored by agents).
#![cfg(target_os = "linux")]

use lion::io::{AsyncReadExt, AsyncWriteExt};
use lion::net::{UnixListener, UnixStream};
use lion::runtime::{Builder, EnterGuard, Handle, Runtime};
use lion::task::{block_in_place, yield_now};
use lion::time::{sleep, timeout};
use lion::StealingRuntime;
use std::cell::RefCell;
use std::future::{poll_fn, Future};
use std::sync::atomic::{AtomicBool, Ordering::SeqCst};
use std::sync::{mpsc, Arc};
use std::task::{Context, Poll, Wake, Waker};
use std::thread;
use std::time::{Duration, Instant};

const BOUND: Duration = Duration::from_secs(if cfg!(miri) { 900 } else { 10 });
const MS: Duration = Duration::from_millis(1);
/// Not yet over when it is first polled, also on a slow machine.
const NAP: Duration = Duration::from_millis(if cfg!(miri) { 500 } else { 20 });

fn stealing(n: usize) -> Runtime {
  Builder::new_multi_thread().worker_threads(n).work_stealing(true).enable_all().build().unwrap()
}

fn bounded(f: impl FnOnce() + Send + 'static) {
  let (send, done) = mpsc::channel();
  let thread = thread::spawn(move || {
    f();
    send.send(()).unwrap();
  });
  if done.recv_timeout(3 * BOUND) == Err(mpsc::RecvTimeoutError::Timeout) {
    panic!("it hangs");
  }
  thread.join().unwrap();
}

async fn ping(stream: &mut UnixStream, n: u8) {
  stream.write_u8(n).await.unwrap();
  assert_eq!(timeout(BOUND, stream.read_u8()).await.expect("an event was lost").unwrap(), n);
}

async fn echo(mut stream: UnixStream) {
  while let Ok(byte) = stream.read_u8().await {
    stream.write_u8(byte).await.unwrap();
  }
}

/// Echo over sockets whose reads are now in the task, now in a nested call, while tasks move.
#[test]
fn nested_calls_under_load() {
  bounded(|| {
    let rt = stealing(4);
    // At most 3 of the 4 workers block at once, or nobody is left to run the servers.
    let free = Arc::new(lion::sync::Semaphore::new(3));
    let clients: Vec<_> = (0..16).map(|c| (c, free.clone())).map(|(c, free)| rt.spawn(async move {
      let (mut ours, theirs) = UnixStream::pair().unwrap();
      let server = lion::spawn(echo(theirs));
      for i in 0..if cfg!(miri) { 4 } else { 400 } {
        if (i + c) % 3 == 0 {
          let _permit = free.acquire().await.unwrap();
          block_in_place(|| Handle::current().block_on(async {
            ping(&mut ours, i as u8).await;
            if i % 16 == 0 { sleep(MS).await }
          }));
        } else {
          ping(&mut ours, i as u8).await;
        }
        if i % 5 == 0 { yield_now().await }
      }
      drop(ours);
      timeout(BOUND, server).await.unwrap().unwrap();
    })).collect();
    rt.block_on(async { for client in clients { client.await.unwrap() } });
  });
}

/// The runtime goes from thread to thread, with sockets and a sleep that its `block_on` left.
#[test]
fn the_runtime_changes_threads_between_calls() {
  bounded(|| {
    let mut rt = StealingRuntime::new(2).unwrap();
    let (mut a, b) = rt.block_on(async { UnixStream::pair().unwrap() });
    let task = rt.handle().spawn(echo(b));
    let mut nap = Box::pin(sleep(15 * NAP));
    let start = Instant::now();
    assert!(rt.block_on(poll_fn(|cx| Poll::Ready(nap.as_mut().poll(cx).is_pending()))));
    for i in 0..20 {
      (rt, a) = thread::spawn(move || {
        rt.block_on(ping(&mut a, i));
        if i % 2 == 0 { rt.handle().block_on(ping(&mut a, i)) }
        (rt, a)
      }).join().unwrap();
    }
    rt.block_on(async { timeout(BOUND, nap).await }).expect("the sleep hangs");
    assert!(start.elapsed() >= 15 * NAP);
    drop(a);
    rt.block_on(task).unwrap();
  });
}

/// A sleep that `block_on` polled first ends in a task, and one of a task in `block_on`.
#[test]
fn sleeps_change_threads() {
  bounded(|| {
    let rt = stealing(2);
    for _ in 0..if cfg!(miri) { 2 } else { 20 } {
      let mut nap = Box::pin(sleep(NAP));
      rt.block_on(poll_fn(|cx| { assert!(nap.as_mut().poll(cx).is_pending()); Poll::Ready(()) }));
      let task = rt.spawn(async move {
        nap.await;
        let mut next = Box::pin(sleep(NAP));
        poll_fn(|cx| { assert!(next.as_mut().poll(cx).is_pending()); Poll::Ready(()) }).await;
        next
      });
      let next = rt.block_on(async { timeout(BOUND, task).await }).expect("hangs").unwrap();
      rt.handle().block_on(async { timeout(BOUND, next).await }).expect("hangs");
    }
  });
}

/// The end comes while workers are in nested calls that wait for sleeps, sockets and each other's tasks.
#[test]
fn shutdown_during_nested_calls() {
  bounded(|| {
    for round in 0..if cfg!(miri) { 2 } else { 100 } {
      let rt = stealing(3);
      for i in 0..6 {
        rt.spawn(async move {
          loop {
            block_in_place(|| Handle::current().block_on(async {
              let (mut ours, theirs) = UnixStream::pair().unwrap();
              let task = lion::spawn(echo(theirs));
              if i % 2 == 0 {
                let _ = timeout(2 * MS, ping(&mut ours, 1)).await;
              }
              drop(ours);
              let _ = timeout(2 * MS, task).await;
            }));
            yield_now().await;
          }
        });
      }
      thread::sleep(Duration::from_micros(round * 50));
      if round % 2 == 0 { drop(rt) } else { rt.shutdown_timeout(Duration::from_micros(round)) }
    }
  });
}

struct Panics(AtomicBool);

impl Wake for Panics {
  fn wake(self: Arc<Self>) {
    self.0.store(true, SeqCst);
    panic!("a waker");
  }
}

/// A foreign waker panics in the thread that polls the reactor of `block_on` between two calls.
#[test]
fn a_waker_panics_between_two_calls() {
  bounded(|| {
    let rt = stealing(1);
    let waker = Arc::new(Panics(AtomicBool::new(false)));
    let mut nap = Box::pin(sleep(NAP));
    let (mut a, mut b) = rt.block_on(async {
      assert!(nap.as_mut().poll(&mut Context::from_waker(&waker.clone().into())).is_pending());
      UnixStream::pair().unwrap()
    });
    while !waker.0.load(SeqCst) { thread::sleep(MS) }
    for i in 0..3 {
      thread::scope(|scope| {
        let handle = rt.handle();
        let read = scope.spawn(|| handle.block_on(async { timeout(BOUND, b.read_u8()).await.expect("lost").unwrap() }));
        thread::sleep(5 * MS);
        rt.block_on(a.write_u8(i)).unwrap();
        assert_eq!(read.join().unwrap(), i);
      });
    }
  });
}

fn cpu_time() -> Duration {
  let mut time = unsafe { std::mem::zeroed() };
  // SAFETY: only writes `time`.
  unsafe { clock_gettime(2, &mut time) };
  let [s, ns]: [i64; 2] = time;
  Duration::new(s as u64, ns as u32)
}
extern "C" { fn clock_gettime(clock: i32, time: *mut [i64; 2]) -> i32; }

/// With a closed socket, a listener and a long sleep left behind.
#[test]
#[ignore = "measures the CPU time of the process: alone"]
fn who_waits_does_not_spin() {
  let rt = stealing(3);
  let path = std::env::temp_dir().join(format!("lion-review-{}", std::process::id()));
  let left = rt.block_on(async {
    let (a, b) = UnixStream::pair().unwrap();
    drop(b);
    let mut nap = Box::pin(sleep(100 * BOUND));
    assert!(nap.as_mut().poll(&mut Context::from_waker(Waker::noop())).is_pending());
    (a, UnixListener::bind(&path).unwrap(), nap)
  });
  std::fs::remove_file(path).unwrap();
  rt.spawn(async { block_in_place(|| Handle::current().block_on(sleep(BOUND))) });
  rt.spawn(async { sleep(BOUND).await });
  thread::sleep(100 * MS);
  let start = cpu_time();
  thread::sleep(1000 * MS);
  assert!(cpu_time() - start < 20 * MS, "{:?}", cpu_time() - start);
  rt.shutdown_background();
  drop(left);
}

struct AtExit;

impl Drop for AtExit {
  fn drop(&mut self) {
    let rt = stealing(1);
    rt.block_on(async { sleep(MS).await });
    let task = rt.spawn(async { lion::spawn(async { sleep(MS).await; 1 }).await.unwrap() });
    assert_eq!(rt.block_on(task).unwrap(), 1);
  }
}

thread_local!(static AT_EXIT: AtExit = const { AtExit });

#[test]
fn a_runtime_during_a_threads_exit() {
  bounded(|| {
    AT_EXIT.with(|_| {});
    drop(AtExit);
  });
}

thread_local!(static KEPT: RefCell<Option<EnterGuard<'static>>> = const { RefCell::new(None) });

/// A guard of `enter` that outlives the `block_on` around it still has that call's reactor, which is
/// then on another thread. While a panic goes on, nobody notices the wrong order. All in safe code.
#[test]
fn a_kept_guard_shares_no_reactor_with_another_thread() {
  struct InPanic(StealingRuntime);
  impl Drop for InPanic {
    fn drop(&mut self) {
      let handle: &'static Handle = Box::leak(Box::new(self.0.handle().clone()));
      // The socket keeps the reactor in use, so that a thread polls it after the call.
      let _socket = self.0.block_on(async {
        // Before `enter`, after which there is no reactor for it.
        let pair = UnixStream::pair();
        KEPT.set(Some(handle.enter()));
        pair
      });
      // Makes the reactor the current one here.
      drop(KEPT.take());
      let elsewhere = thread::current().id();
      // As a sleep registers its timer: borrows the `RefCell` that the other thread parks.
      handle.block_on(async { for _ in 0..20 { sleep(MS).await } });
      assert_eq!(elsewhere, thread::current().id());
    }
  }
  bounded(|| {
    let runtime = StealingRuntime::new(1).unwrap();
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
      let _in_panic = InPanic(runtime);
      panic!("the first");
    }));
    assert!(result.is_err());
  });
}
