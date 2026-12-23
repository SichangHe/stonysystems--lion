//! `Handle::block_on` inside a task, on the reactor of the task's own thread.
#![cfg(target_os = "linux")]

use lion::io::{AsyncReadExt, AsyncWriteExt};
use lion::net::UnixStream;
use lion::runtime::{Builder, Handle, Runtime};
use lion::sync::oneshot;
use lion::task::{block_in_place, coop, yield_now};
use lion::time::{sleep, timeout, Sleep};
use std::future::Future;
use std::os::unix::net::UnixStream as Peer;
use std::panic::{catch_unwind, resume_unwind, AssertUnwindSafe};
use std::pin::Pin;
use std::sync::atomic::{AtomicBool, Ordering::SeqCst};
use std::sync::{mpsc, Arc, Mutex};
use std::task::{Context, Wake, Waker};
use std::thread;
use std::time::{Duration, Instant};

const BOUND: Duration = Duration::from_secs(if cfg!(miri) { 1000 } else { 5 });

/// Longer under Miri, which is slow.
const fn ms(n: u64) -> Duration {
  Duration::from_millis(if cfg!(miri) { 50 * n } else { n })
}

/// A lost flag costs 100 ms, after which every park ends. A busy machine may be late too, but not each time.
fn one_of_five_is_quick(late: impl Fn() -> Duration) {
  let late: Vec<_> = (0..5).map(|_| late()).collect();
  assert!(cfg!(miri) || late.iter().any(|late| *late < ms(50)), "a wake was late: {late:?}");
}

fn many() -> Runtime {
  Builder::new_multi_thread().worker_threads(1).enable_all().build().unwrap()
}

fn one() -> Runtime {
  Builder::new_current_thread().enable_all().build().unwrap()
}

/// Runs `task` on the only worker.
fn on_worker<T: Send + 'static>(task: impl Future<Output = T> + Send + 'static) -> T {
  on_worker_of(many(), task)
}

fn on_worker_of<T: Send + 'static>(runtime: Runtime, task: impl Future<Output = T> + Send + 'static) -> T {
  runtime.block_on(runtime.spawn(task)).unwrap_or_else(|e| resume_unwind(e.into_panic()))
}

fn inside<F: Future>(future: F) -> F::Output {
  let bounded = async { timeout(BOUND, future).await.expect("an event was lost") };
  block_in_place(|| Handle::current().block_on(bounded))
}

fn pair() -> (UnixStream, Peer) {
  let (stream, peer) = Peer::pair().unwrap();
  (UnixStream::from_std(stream).unwrap(), peer)
}

/// Not ready before it is waited for.
fn write_later(mut peer: Peer, data: &'static [u8]) -> thread::JoinHandle<Peer> {
  thread::spawn(move || {
    for byte in data {
      thread::sleep(ms(10));
      std::io::Write::write_all(&mut peer, &[*byte]).unwrap();
    }
    peer
  })
}

#[test]
fn a_socket_that_the_worker_made() {
  on_worker(async {
    let (mut stream, peer) = pair();
    write_later(peer, b"ab");
    assert_eq!(stream.read_u8().await.unwrap(), b'a');
    assert_eq!(inside(stream.read_u8()).unwrap(), b'b');
  });
}

/// The first wait is in the task, or inside.
#[test]
fn a_socket_that_moves_to_the_worker() {
  for moves_inside in [false, true] {
    let runtime = many();
    let (mut stream, peer) = runtime.block_on(async { pair() });
    let task = runtime.spawn(async move {
      write_later(peer, b"ab");
      let first = if moves_inside { inside(stream.read_u8()) } else { stream.read_u8().await };
      assert_eq!(first.unwrap(), b'a');
      assert_eq!(inside(stream.read_u8()).unwrap(), b'b');
    });
    runtime.block_on(task).unwrap();
  }
}

/// An unrelated task blocks the worker that has the socket, until the reader is done.
#[test]
fn others_read_from_a_socket_of_the_worker_meanwhile() {
  let runtime = many();
  runtime.block_on(async {
    let (mut stream, peer) = pair();
    let peer = write_later(peer, b"a");
    let task = runtime.spawn(async move { (stream.read_u8().await.unwrap(), stream) });
    let (_, mut stream) = task.await.unwrap();
    let (done, wait_done) = oneshot::channel();
    let (blocks, wait_blocks) = oneshot::channel();
    let blocking = runtime.spawn(async {
      blocks.send(()).unwrap();
      inside(wait_done).unwrap();
    });
    wait_blocks.await.unwrap();
    write_later(peer.join().unwrap(), b"b");
    assert_eq!(timeout(BOUND, stream.read_u8()).await.expect("an event was lost").unwrap(), b'b');
    done.send(()).unwrap();
    blocking.await.unwrap();
  });
}

/// `inner` runs inside a task while another thread wakes, or spawns, a task of the same worker. Returns
/// how long after `inner` that task runs.
///
/// Other tasks keep the worker busy after `inner`, for a second or until that task ran. Then only the
/// interrupt tells it to look at what other threads woke; an idle one looks anyway.
fn late_after(inner: fn(Pin<Box<dyn Future<Output = ()>>>), spawns: bool) -> Duration {
  // Each tick polls one task, and does not come to the end of the queue.
  let runtime = Builder::new_multi_thread().worker_threads(1).event_interval(1).enable_all().build().unwrap();
  on_worker_of(runtime, async move {
    let ((wake, wait), (ran, wait_ran)) = (oneshot::channel::<()>(), oneshot::channel());
    let is_over = Arc::new(AtomicBool::new(false));
    let is_over_too = is_over.clone();
    let task = async move {
      wait.await.unwrap();
      is_over_too.store(true, SeqCst);
      ran.send(Instant::now()).unwrap();
    };
    let handle = Handle::current();
    let waker = if spawns {
      wake.send(()).unwrap();
      thread::spawn(move || {
        thread::sleep(ms(10));
        drop(handle.spawn(task));
      })
    } else {
      lion::spawn(task);
      // Until it waits.
      sleep(ms(5)).await;
      thread::spawn(move || {
        thread::sleep(ms(10));
        wake.send(()).unwrap();
      })
    };
    for _ in 0..3 {
      let (is_over, start) = (is_over.clone(), Instant::now());
      lion::spawn(async move {
        while !is_over.load(SeqCst) && start.elapsed() < ms(1000) {
          yield_now().await;
        }
      });
    }
    // Takes the interrupt.
    inner(Box::pin(sleep(ms(30))));
    let over = Instant::now();
    waker.join().unwrap();
    wait_ran.await.unwrap().saturating_duration_since(over)
  })
}

fn just_waits(future: Pin<Box<dyn Future<Output = ()>>>) {
  inside(future);
}

fn panics(future: Pin<Box<dyn Future<Output = ()>>>) {
  let panic = catch_unwind(AssertUnwindSafe(|| {
    inside(async {
      future.await;
      panic!("inside");
    })
  }));
  assert_eq!(*panic.unwrap_err().downcast::<&str>().unwrap(), "inside");
}

#[test]
fn a_task_woken_by_another_thread_meanwhile_runs_right_after() {
  one_of_five_is_quick(|| late_after(just_waits, false));
}

#[test]
fn a_task_spawned_by_another_thread_meanwhile_runs_right_after() {
  one_of_five_is_quick(|| late_after(just_waits, true));
}

#[test]
fn a_task_woken_meanwhile_runs_right_after_a_panic_inside() {
  one_of_five_is_quick(|| late_after(panics, false));
}

/// Between the two calls is a `block_on` of another runtime. Its future is woken on this thread by the
/// innermost one, which parks the first runtime's reactor and interrupts only that.
#[test]
fn the_future_of_a_block_on_in_between_is_polled_right_after() {
  for panics in [false, true] {
    one_of_five_is_quick(|| {
      let (first, second) = (one(), one());
      let handle = first.handle().clone();
      first.block_on(async {
        second.block_on(async {
          let (wake, wait) = oneshot::channel::<()>();
          let innermost = async {
            let run = || {
              handle.block_on(async {
                wake.send(()).unwrap();
                // Its park takes the flag.
                sleep(ms(10)).await;
                assert!(!panics);
              })
            };
            assert_eq!(catch_unwind(AssertUnwindSafe(run)).is_err(), panics);
            Instant::now()
          };
          // `wait` waits before `innermost` runs.
          let waited = async {
            wait.await.unwrap();
            Instant::now()
          };
          let (woken, over) = lion::join!(biased; waited, innermost);
          woken.saturating_duration_since(over)
        })
      })
    });
  }
}

#[test]
fn nested_twice() {
  on_worker(async {
    let (mut stream, peer) = pair();
    write_later(peer, b"abc");
    let (mut outer, mut middle) = (Box::pin(sleep(ms(5))), Box::pin(sleep(ms(5))));
    lion::select! { biased; _ = &mut outer => panic!("too early"), _ = std::future::ready(()) => {} }
    assert_eq!(stream.read_u8().await.unwrap(), b'a');
    inside(async {
      lion::select! { biased; _ = &mut middle => {}, _ = yield_now() => {} }
      assert_eq!(inside(stream.read_u8()).unwrap(), b'b');
      middle.await;
      assert_eq!(stream.read_u8().await.unwrap(), b'c');
    });
    outer.await;
  });
}

#[test]
fn a_timer_of_another_task_that_is_due_meanwhile() {
  one_of_five_is_quick(|| {
    on_worker(async {
      let sleeps = lion::spawn(async {
        sleep(ms(50)).await;
        Instant::now()
      });
      yield_now().await;
      yield_now().await;
      inside(sleep(ms(70)));
      let over = Instant::now();
      let woken = sleeps.await.unwrap();
      assert!(woken >= over);
      woken - over
    })
  });
}

/// It stops at the outer task's timer on the way.
#[test]
fn a_paused_clock_goes_to_the_inner_timer() {
  const HOUR: Duration = Duration::from_secs(3600);
  let runtime = Builder::new_current_thread().enable_all().start_paused(true).build().unwrap();
  let start = Instant::now();
  runtime.block_on(async {
    let begin = lion::time::Instant::now();
    let other = lion::spawn(async move {
      sleep(HOUR / 2).await;
      begin.elapsed()
    });
    let task = lion::spawn(async move {
      yield_now().await;
      block_in_place(|| Handle::current().block_on(sleep(HOUR)));
      begin.elapsed()
    });
    assert_eq!(task.await.unwrap(), HOUR);
    assert_eq!(other.await.unwrap(), HOUR);
  });
  assert!(start.elapsed() < BOUND);
}

struct OnWake<F>(F);

impl<F: Fn() + Send + Sync> Wake for OnWake<F> {
  fn wake(self: Arc<Self>) {
    (self.0)()
  }
}

/// The park has borrowed the reactor, so this needs one of its own.
#[test]
fn in_a_waker_during_a_park() {
  let runtime = one();
  let handle = runtime.handle().clone();
  let (send, receive) = mpsc::channel();
  let send = Mutex::new(send);
  let waker = Waker::from(Arc::new(OnWake(move || {
    let read = handle.block_on(async {
      let (mut stream, peer) = pair();
      write_later(peer, b"a");
      timeout(BOUND, stream.read_u8()).await.expect("an event was lost").unwrap()
    });
    send.lock().unwrap().send(read).unwrap();
  })));
  runtime.block_on(async {
    let mut timer = Box::pin(sleep(ms(5)));
    assert!(timer.as_mut().poll(&mut Context::from_waker(&waker)).is_pending());
    sleep(ms(20)).await;
  });
  assert_eq!(receive.recv_timeout(BOUND), Ok(b'a'));
}

#[test]
fn the_runtime_is_dropped_inside() {
  for runtime in [one(), many()] {
    let handle = runtime.handle().clone();
    handle.block_on(async move {
      let (mut stream, peer) = pair();
      sleep(ms(1)).await;
      drop(runtime);
      write_later(peer, b"a");
      assert_eq!(timeout(BOUND, stream.read_u8()).await.expect("an event was lost").unwrap(), b'a');
      sleep(ms(1)).await;
    });
  }
}

/// Each yield is noted by `BLOCK_ON_WOKEN`. If it were not, it would take 100 ms.
#[test]
fn yields_also_with_the_budget_used_up() {
  one_of_five_is_quick(|| {
    on_worker(async {
      // The task's own budget is given back after the call, and does not limit it.
      while coop::has_budget_remaining() {
        coop::consume_budget().await;
      }
      let start = Instant::now();
      inside(async {
        yield_now().await;
        let mut n_turns = 0;
        for _ in 0..1000 {
          let had_budget = coop::has_budget_remaining();
          coop::consume_budget().await;
          n_turns += !had_budget as usize;
        }
        // 128 fit into one turn.
        assert!((6..=8).contains(&n_turns), "{n_turns}");
        while coop::has_budget_remaining() {
          coop::consume_budget().await;
        }
        yield_now().await;
        assert!(coop::has_budget_remaining());
      });
      let took = start.elapsed();
      assert!(!coop::has_budget_remaining());
      took
    })
  });
}

#[test]
fn a_socket_made_inside_works_on() {
  on_worker(async {
    let (mut stream, peer) = inside(async {
      let (mut stream, peer) = pair();
      let peer = write_later(peer, b"a");
      assert_eq!(stream.read_u8().await.unwrap(), b'a');
      (stream, peer.join().unwrap())
    });
    let writer = write_later(peer, b"b");
    let read = timeout(BOUND, stream.read_u8()).await;
    assert_eq!(read.expect("an event was lost").unwrap(), b'b');
    let _peer = writer.join().unwrap();
    stream.write_all(b"c").await.unwrap();
  });
}

#[test]
fn a_timer_made_inside_works_on() {
  on_worker(async {
    let start = Instant::now();
    let mut timer: Pin<Box<Sleep>> = inside(async {
      let mut timer = Box::pin(sleep(ms(30)));
      lion::select! { biased; _ = &mut timer => panic!("too early"), _ = yield_now() => {} }
      timer
    });
    timeout(BOUND, &mut timer).await.expect("the timer was lost");
    assert!(start.elapsed() >= ms(30));
  });
}

/// The reactor drops their wakers in its next park at the latest.
#[test]
fn what_was_dropped_inside_is_freed() {
  let count = Arc::new(OnWake(|| ()));
  let waker = Waker::from(count.clone());
  on_worker(async move {
    inside(async {
      let mut cx = Context::from_waker(&waker);
      let (stream, _peer) = pair();
      while stream.try_read(&mut [0]).is_ok() {}
      assert!(stream.poll_read_ready(&mut cx).is_pending());
      assert!(Box::pin(sleep(BOUND)).as_mut().poll(&mut cx).is_pending());
    });
    drop(waker);
    sleep(ms(1)).await;
    assert_eq!(Arc::strong_count(&count), 1);
  });
}

/// In a thread-local's destructor, before or after those of Lion's own thread-locals. A panic there would abort
/// the program. With the runtime's own reactor, and with a new one as the runtime is another thread's.
#[test]
fn while_the_thread_exits() {
  struct AtExit(Handle, Option<Runtime>, mpsc::Sender<u8>);

  impl Drop for AtExit {
    fn drop(&mut self) {
      let read = self.0.block_on(async {
        let (mut stream, peer) = pair();
        write_later(peer, b"a");
        yield_now().await;
        sleep(ms(1)).await;
        timeout(BOUND, stream.read_u8()).await.expect("an event was lost").unwrap()
      });
      drop(self.1.take());
      self.2.send(read).unwrap();
    }
  }
  thread_local! {
    static AT_EXIT: std::cell::RefCell<Option<AtExit>> = const { std::cell::RefCell::new(None) };
  }
  let elsewhere = many();
  for (is_own, is_first) in [(false, false), (false, true), (true, false), (true, true)] {
    let (send, receive) = mpsc::channel();
    let handle = elsewhere.handle().clone();
    let run = move || {
      // The slot's destructor is known from its first use.
      let mut slot = None;
      if is_first {
        AT_EXIT.with(|_| ());
      }
      one().block_on(sleep(ms(1)));
      if is_own {
        let runtime = one();
        slot = Some(AtExit(runtime.handle().clone(), Some(runtime), send));
      } else {
        slot.replace(AtExit(handle, None, send));
      }
      AT_EXIT.set(slot);
    };
    thread::spawn(run).join().unwrap();
    assert_eq!(receive.recv_timeout(BOUND), Ok(b'a'), "own: {is_own}, first: {is_first}");
  }
}
