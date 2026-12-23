//! Attacks on `Handle::block_on` that parks the reactor of its own thread.
#![cfg(target_os = "linux")]

use lion::io::AsyncReadExt;
use lion::net::UnixStream;
use lion::runtime::{Builder, Handle, Runtime};
use lion::sync::{mpsc::unbounded_channel, oneshot};
use lion::task::{block_in_place, yield_now};
use lion::time::{sleep, timeout};
use std::future::Future;
use std::io::Write;
use std::mem::ManuallyDrop;
use std::os::unix::net::UnixStream as Peer;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::pin::Pin;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::SeqCst};
use std::sync::{mpsc, Arc, Mutex};
use std::task::{Context, RawWaker, RawWakerVTable, Wake, Waker};
use std::thread;
use std::time::{Duration, Instant};
use tokio::io::{AsyncRead, ReadBuf};

const BOUND: Duration = Duration::from_secs(if cfg!(miri) { 1000 } else { 5 });

/// Longer under Miri, which is slow.
const fn ms(n: u64) -> Duration {
  Duration::from_millis(if cfg!(miri) { 50 * n } else { n })
}

fn many() -> Runtime {
  Builder::new_multi_thread().worker_threads(1).enable_all().build().unwrap()
}

fn one() -> Runtime {
  Builder::new_current_thread().enable_all().build().unwrap()
}

fn pair() -> (UnixStream, Peer) {
  let (stream, peer) = Peer::pair().unwrap();
  (UnixStream::from_std(stream).unwrap(), peer)
}

fn write_later(mut peer: Peer) -> thread::JoinHandle<Peer> {
  thread::spawn(move || {
    thread::sleep(ms(20));
    peer.write_all(b"x").unwrap();
    peer
  })
}

/// Its first clone runs `on_clone`.
struct CloneHook {
  on_clone: Mutex<Option<Box<dyn FnOnce() + Send>>>,
  n_wakes: AtomicUsize,
}

impl Wake for CloneHook {
  fn wake(self: Arc<Self>) {
    self.n_wakes.fetch_add(1, SeqCst);
  }
}

static HOOKED: RawWakerVTable = RawWakerVTable::new(
  |data| {
    // SAFETY: `with_hook`'s reference.
    let hook = unsafe { &*(data as *const Arc<CloneHook>) };
    let on_clone = hook.on_clone.lock().unwrap().take();
    if let Some(on_clone) = on_clone {
      on_clone();
    }
    let waker = ManuallyDrop::new(Waker::from(hook.clone()));
    RawWaker::new(waker.data(), waker.vtable())
  },
  |_| unreachable!(),
  |_| unreachable!(),
  |_| {},
);

/// Calls `f` with a waker whose first clone runs `on_clone`, and returns what counts its wakes.
fn with_hook(on_clone: impl FnOnce() + Send + 'static, f: impl FnOnce(&mut Context<'_>)) -> Arc<CloneHook> {
  let hook = Arc::new(CloneHook { on_clone: Mutex::new(Some(Box::new(on_clone))), n_wakes: AtomicUsize::new(0) });
  // SAFETY: `hook` outlives this waker.
  let waker = unsafe { Waker::from_raw(RawWaker::new(&hook as *const _ as *const (), &HOOKED)) };
  f(&mut Context::from_waker(&waker));
  hook
}

/// A socket's poll clones the waker after it found nothing. If that parks the reactor, the event comes in the
/// middle of the poll, on the reactor's own thread.
#[test]
fn an_event_that_a_park_in_the_middle_of_a_sockets_poll_takes() {
  one().block_on(async {
    let (mut stream, mut peer) = pair();
    let handle = Handle::current();
    let nested = move || {
      peer.write_all(b"x").unwrap();
      handle.block_on(sleep(ms(5)));
      std::mem::forget(peer);
    };
    let hook = with_hook(nested, |cx| {
      assert!(Pin::new(&mut stream).poll_read(cx, &mut ReadBuf::new(&mut [0; 8])).is_pending());
    });
    sleep(ms(300)).await;
    assert!(hook.n_wakes.load(SeqCst) > 0, "the event was lost");
  });
}

/// The waker of an earlier poll was the last to hold a future whose destructor blocks to clean up. The next
/// poll replaces that waker.
#[test]
fn an_event_that_a_destructor_of_the_replaced_waker_takes() {
  struct Holds(#[allow(dead_code)] Mutex<OnDrop<Box<dyn FnOnce() + Send>>>);
  impl Wake for Holds {
    fn wake(self: Arc<Self>) {}
  }
  one().block_on(async {
    let (mut stream, mut peer) = pair();
    let handle = Handle::current();
    let clean_up = move || {
      peer.write_all(b"x").unwrap();
      handle.block_on(sleep(ms(5)));
      std::mem::forget(peer);
    };
    let first = Waker::from(Arc::new(Holds(Mutex::new(OnDrop(Some(Box::new(clean_up)))))));
    let count = with_hook(|| (), |_| ());
    let second = Waker::from(count.clone());
    let mut poll = |waker: &Waker| {
      let mut cx = Context::from_waker(waker);
      assert!(Pin::new(&mut stream).poll_read(&mut cx, &mut ReadBuf::new(&mut [0; 8])).is_pending());
    };
    poll(&first);
    drop(first);
    poll(&second);
    sleep(ms(300)).await;
    assert!(count.n_wakes.load(SeqCst) > 0, "the event was lost");
  });
}

/// As above, with a timer that ends in the middle of its own poll.
#[test]
fn a_timer_that_ends_in_the_middle_of_its_poll() {
  one().block_on(async {
    for polled_before in [false, true] {
      let mut timer = Box::pin(sleep(ms(10)));
      if polled_before {
        assert!(timer.as_mut().poll(&mut Context::from_waker(Waker::noop())).is_pending());
      }
      let handle = Handle::current();
      let hook = with_hook(move || handle.block_on(sleep(ms(20))), |cx| {
        assert!(timer.as_mut().poll(cx).is_pending());
      });
      sleep(ms(300)).await;
      assert!(hook.n_wakes.load(SeqCst) > 0, "the timer was lost, polled before: {polled_before}");
      timeout(BOUND, timer).await.unwrap();
    }
  });
}

/// `Runtime::handle()` is not the worker's handle, but means the same runtime.
fn on_worker_with_the_runtimes_handle(f: impl FnOnce(&Handle, UnixStream) -> std::io::Result<u8> + Send + 'static) {
  let runtime = many();
  let handle = runtime.handle().clone();
  let task = runtime.spawn(async move {
    let (mut stream, mut peer) = pair();
    // The socket has the worker's reactor, and waits for a new event.
    peer.write_all(b"x").unwrap();
    stream.read_u8().await.unwrap();
    let _writer = write_later(peer);
    block_in_place(|| f(&handle, stream)).unwrap()
  });
  assert_eq!(runtime.block_on(task).unwrap(), b'x');
}

#[test]
fn the_runtimes_handle_once_on_a_worker() {
  on_worker_with_the_runtimes_handle(|handle, mut stream| {
    handle.block_on(async { timeout(BOUND, stream.read_u8()).await.expect("the event was lost") })
  });
}

#[test]
fn the_runtimes_handle_twice_on_a_worker() {
  on_worker_with_the_runtimes_handle(|handle, mut stream| {
    handle.block_on(async {
      handle.block_on(async { timeout(BOUND, stream.read_u8()).await.expect("the event was lost") })
    })
  });
}

#[test]
#[ignore = "after `enter` the worker has no current reactor; see TOKIO_GAPS.md"]
fn the_runtimes_handle_entered_on_a_worker() {
  on_worker_with_the_runtimes_handle(|handle, mut stream| {
    let _guard = handle.enter();
    handle.block_on(async { timeout(BOUND, stream.read_u8()).await.expect("the event was lost") })
  });
}

/// Before, inside and after `block_on`, on the thread that made the runtime.
#[test]
fn the_runtimes_handle_at_home() {
  let runtime = many();
  let handle = runtime.handle().clone();
  let (mut stream, peer) = handle.block_on(async { pair() });
  let mut writer = write_later(peer);
  for round in 0..6 {
    let read = async { timeout(BOUND, stream.read_u8()).await.expect("the event was lost").unwrap() };
    match round % 3 {
      0 => handle.block_on(read),
      1 => runtime.block_on(async { handle.block_on(read) }),
      _ => runtime.block_on(read),
    };
    writer = write_later(writer.join().unwrap());
  }
  let task = runtime.spawn(async move { stream.read_u8().await.unwrap() });
  assert_eq!(handle.block_on(async { timeout(BOUND, task).await.expect("the event was lost").unwrap() }), b'x');
}

struct OnDrop<F: FnOnce()>(Option<F>);

impl<F: FnOnce()> Drop for OnDrop<F> {
  fn drop(&mut self) {
    (self.0.take().unwrap())()
  }
}

/// As programs do that need `.await` to clean up.
#[test]
fn destructors_of_tasks_block_while_the_runtime_ends() {
  for runtime in [one(), many()] {
    let (send, receive) = mpsc::channel();
    for _ in 0..3 {
      let send = send.clone();
      let clean_up = OnDrop(Some(move || {
        Handle::current().block_on(async {
          let (mut stream, peer) = pair();
          let _writer = write_later(peer);
          let read = timeout(BOUND, stream.read_u8()).await;
          sleep(ms(1)).await;
          send.send(read.is_ok()).unwrap();
        })
      }));
      runtime.spawn(async move {
        let _clean_up = clean_up;
        sleep(ms(3_600_000)).await;
      });
    }
    runtime.block_on(sleep(ms(20)));
    drop(runtime);
    for _ in 0..3 {
      assert_eq!(receive.recv_timeout(BOUND), Ok(true));
    }
  }
}

/// A task of the worker gets messages from another thread. Some that never rest, and one poll per turn, keep
/// the worker from the end of its queue, and another task blocks in all ways. A lost interrupt then hides a
/// message for good.
#[test]
fn no_message_from_another_thread_is_lost_beside_nested_calls() {
  const N: usize = 3000;
  let runtime = Builder::new_multi_thread().worker_threads(1).event_interval(1).enable_all().build().unwrap();
  let is_over = Arc::new(AtomicBool::new(false));
  for _ in 0..4 {
    let over = is_over.clone();
    runtime.spawn(async move {
      while !over.load(SeqCst) {
        yield_now().await;
      }
    });
  }
  let over = is_over.clone();
  let nesting = runtime.spawn(async move {
    let mut n = 0u32;
    while !over.load(SeqCst) {
      let handle = Handle::current();
      match n % 5 {
        0 => handle.block_on(async {}),
        1 => handle.block_on(yield_now()),
        2 => handle.block_on(sleep(ms(1))),
        3 => handle.block_on(async { handle.block_on(yield_now()) }),
        _ => one().block_on(async { handle.block_on(yield_now()) }),
      }
      if n % 50 == 0 {
        std::panic::set_hook(Box::new(|_| {}));
        assert!(catch_unwind(AssertUnwindSafe(|| handle.block_on(async { yield_now().await; panic!() }))).is_err());
        let _ = std::panic::take_hook();
      }
      n += 1;
      yield_now().await;
    }
  });
  // Only one: messages of another would make the worker look, and so hide a loss.
  let messages = {
    let (send, mut receive) = unbounded_channel::<usize>();
    let (answer, answers) = mpsc::channel();
    runtime.spawn(async move {
      while let Some(n) = receive.recv().await {
        answer.send(n).unwrap();
      }
    });
    thread::spawn(move || {
      for n in 0..N {
        for _ in 0..n * 7 % 3000 {
          std::hint::spin_loop();
        }
        send.send(n).unwrap();
        assert_eq!(answers.recv_timeout(BOUND), Ok(n), "a message was lost");
      }
    })
  };
  let result = messages.join();
  is_over.store(true, SeqCst);
  runtime.block_on(nesting).unwrap();
  result.unwrap();
}

/// Two runtimes on one thread, in the order first, second, first. Other threads wake the futures of all levels.
#[test]
fn three_levels_of_two_runtimes() {
  let (first, second) = (one(), one());
  for round in 0..100 {
    let start = Instant::now();
    let (sends, waits): (Vec<_>, Vec<_>) = (0..4).map(|_| oneshot::channel::<()>()).unzip();
    let waker = thread::spawn(move || {
      for (i, send) in sends.into_iter().enumerate() {
        thread::sleep(Duration::from_micros((round * (i as u64 + 3) * 37) % 900));
        send.send(()).unwrap();
      }
    });
    let mut waits = waits.into_iter();
    let (outer, task, middle, inner) =
      (waits.next().unwrap(), waits.next().unwrap(), waits.next().unwrap(), waits.next().unwrap());
    let handle = first.handle().clone();
    first.block_on(async {
      let task = lion::spawn(async move { task.await.unwrap() });
      let nested = async {
        yield_now().await;
        second.block_on(async {
          let innermost = async {
            yield_now().await;
            handle.block_on(async { inner.await.unwrap() });
          };
          lion::join!(biased; async { middle.await.unwrap() }, innermost);
        });
      };
      lion::join!(biased; async { outer.await.unwrap() }, nested);
      task.await.unwrap();
    });
    waker.join().unwrap();
    assert!(start.elapsed() < ms(80), "a wake was late: {:?}", start.elapsed());
  }
}

/// Of this thread, in user and kernel mode.
fn cpu_time() -> Duration {
  let stat = std::fs::read_to_string("/proc/thread-self/schedstat").unwrap();
  Duration::from_nanos(stat.split(' ').next().unwrap().parse().unwrap())
}

#[test]
fn a_nested_call_that_waits_does_not_spin() {
  one().block_on(async {
    // Everything of the outer tasks is ready, and nobody takes it.
    let (stream, mut peer) = pair();
    let reads = lion::spawn(async move { while stream.readable().await.is_ok() { let _ = stream.try_read(&mut [0; 8]); } });
    let sleeps = [1, 2, 3].map(|n| lion::spawn(sleep(ms(n))));
    yield_now().await;
    peer.write_all(b"x").unwrap();
    let start = cpu_time();
    Handle::current().block_on(sleep(ms(500)));
    let used = cpu_time() - start;
    assert!(used < ms(50), "{used:?}");
    reads.abort();
    for task in sleeps {
      task.await.unwrap();
    }
  });
}

/// Other clocks and `enter` between, and what is polled inside and outside.
#[test]
fn sleeps_do_not_end_early() {
  let paused = Builder::new_current_thread().enable_all().start_paused(true).build().unwrap();
  one().block_on(async {
    for round in 0..100u64 {
      let start = Instant::now();
      let (short, long) = (ms(round % 7 + 1), ms(round % 11 + 4));
      let mut outer = Box::pin(sleep(long));
      lion::select! { biased; _ = &mut outer => {}, _ = yield_now() => {} }
      paused.block_on(sleep(ms(100_000)));
      let handle = Handle::current();
      handle.block_on(async {
        paused.block_on(sleep(ms(100_000)));
        sleep(short).await;
        assert!(start.elapsed() >= short, "{:?} of {short:?}", start.elapsed());
        drop(handle.enter());
      });
      drop(handle.enter());
      outer.await;
      assert!(start.elapsed() >= long, "{:?} of {long:?}", start.elapsed());
    }
  });
}

#[test]
fn a_process_inside() {
  one().block_on(async {
    Handle::current().block_on(async {
      let output = timeout(BOUND, lion::process::Command::new("echo").arg("x").output()).await;
      assert_eq!(output.expect("the end was lost").unwrap().stdout, b"x\n");
    });
  });
}

/// Another thread, which the clock does not know of, ends the inner call. A task outside has a timer. The
/// clock goes there, as it does in `Runtime::block_on`.
#[test]
fn a_paused_clock_while_a_nested_call_waits_for_another_thread() {
  let runtime = Builder::new_current_thread().enable_all().start_paused(true).build().unwrap();
  runtime.block_on(async {
    let start = lion::time::Instant::now();
    let _other = lion::spawn(sleep(ms(3_600_000)));
    yield_now().await;
    let (send, wait) = oneshot::channel::<()>();
    let _sender = thread::spawn(move || {
      thread::sleep(ms(30));
      send.send(()).unwrap();
    });
    Handle::current().block_on(async { wait.await.unwrap() });
    assert_eq!(start.elapsed(), ms(3_600_000));
  });
}
