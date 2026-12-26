//! Which runtime `spawn`, timers and sockets use.

use lion_executor::{spawn, Runtime};
use lion_utility::net::{TcpListener, TcpStream, UdpSocket};
use lion_utility::time::{sleep, Sleep};
use lion_utility::yield_now;
use std::cell::Cell;
use std::future::Future;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::pin::{pin, Pin};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{mpsc, Arc};
use std::task::{Context, Wake};
use std::time::Duration;

const SHORT: Duration = Duration::from_millis(5);

/// Fails instead of hanging.
fn run(test: impl FnOnce() + Send + 'static) {
  let (tx, rx) = mpsc::channel();
  let thread = std::thread::spawn(move || {
    test();
    tx.send(()).unwrap();
  });
  if let Err(mpsc::RecvTimeoutError::Timeout) = rx.recv_timeout(Duration::from_secs(20)) {
    panic!("the test hangs");
  }
  if let Err(e) = thread.join() {
    std::panic::resume_unwind(e);
  }
}

/// Hangs or panics unless the runtime that runs this is the current one.
async fn use_all() {
  sleep(SHORT).await;
  spawn(sleep(SHORT)).await.unwrap();
}

#[test]
fn each_of_two_runtimes_has_its_own_timers_and_tasks() {
  run(|| {
    let (first, second) = (Runtime::new().unwrap(), Runtime::new().unwrap());
    for rt in [&first, &second, &first] {
      rt.block_on(use_all());
      assert_eq!(rt.block_on(rt.handle().spawn(async { sleep(SHORT).await; 3 })).unwrap(), 3);
    }
    drop(second);
    first.block_on(use_all());
    drop(first);
  });
}

#[test]
fn each_of_two_runtimes_has_its_own_sockets() {
  run(|| {
    let (first, _second) = (Runtime::new().unwrap(), Runtime::new().unwrap());
    first.block_on(async {
      let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
      let addr = listener.local_addr().unwrap();
      let client = spawn(async move { TcpStream::connect(addr).await.unwrap() });
      listener.accept().await.unwrap();
      client.await.unwrap();
    });
  });
}

#[test]
fn runtimes_may_be_dropped_in_any_order() {
  run(|| {
    let (first, second) = (Runtime::new().unwrap(), Runtime::new().unwrap());
    drop(first.handle().spawn(sleep(Duration::from_secs(100))));
    first.block_on(async { yield_now().await; yield_now().await });
    drop(first);
    second.block_on(use_all());
  });
}

/// Whether or not the inner future has to wait.
#[test]
fn block_on_inside_a_task_of_the_same_runtime_panics() {
  thread_local!(static RUNTIME: Cell<Option<&'static Runtime>> = const { Cell::new(None) });
  run(|| {
    let rt: &Runtime = Box::leak(Box::new(Runtime::new().unwrap()));
    RUNTIME.set(Some(rt));
    let task = async {
      let panics = |inner: fn()| catch_unwind(inner).is_err();
      let at_once = panics(|| RUNTIME.get().unwrap().block_on(async {}));
      let waits = panics(|| RUNTIME.get().unwrap().block_on(yield_now()));
      (at_once, waits)
    };
    assert_eq!(rt.block_on(rt.handle().spawn(task)).unwrap(), (true, true));
    rt.block_on(async { rt.block_on(use_all()) });
    rt.block_on(use_all());
  });
}

#[test]
fn a_nested_runtime_gives_the_outer_one_back() {
  run(|| {
    let outer = Runtime::new().unwrap();
    outer.block_on(async {
      spawn(async {
        Runtime::new().unwrap().block_on(use_all());
        use_all().await;
      }).await.unwrap();
    });
  });
}

#[test]
fn a_nested_block_on_that_panics_gives_the_outer_runtime_back() {
  run(|| {
    let (outer, inner) = (Runtime::new().unwrap(), Runtime::new().unwrap());
    outer.block_on(async {
      let nested = catch_unwind(AssertUnwindSafe(|| inner.block_on(async { panic!("on purpose") })));
      assert!(nested.is_err());
      use_all().await;
    });
  });
}

#[test]
fn a_runtime_built_inside_block_on_waits_for_its_own() {
  run(|| {
    let outer = Runtime::new().unwrap();
    let inner = outer.block_on(async {
      let inner = Runtime::new().unwrap();
      use_all().await;
      inner
    });
    inner.block_on(use_all());
    drop(outer);
    inner.block_on(use_all());
  });
}

/// As long as there was only one runtime, `spawn` outside of `block_on` meant that one. With several, it
/// means the latest that still lives.
#[test]
fn outside_of_block_on_the_latest_runtime_counts() {
  run(|| {
    let first = Runtime::new().unwrap();
    let on_first = spawn(async { 1 });
    let second = Runtime::new().unwrap();
    let on_second = spawn(async { 2 });
    assert_eq!(first.block_on(on_first).unwrap(), 1);
    assert_eq!(second.block_on(on_second).unwrap(), 2);
    drop(second);
    let on_first = spawn(async { 3 });
    assert_eq!(first.block_on(on_first).unwrap(), 3);
    drop(first);
    assert!(catch_unwind(|| drop(spawn(async {}))).is_err());
  });
}

/// Destructors run while the runtime is dropped, and may spawn.
#[test]
fn a_destructor_may_spawn_at_shutdown() {
  struct Spawns(mpsc::Sender<bool>);
  impl Drop for Spawns {
    fn drop(&mut self) {
      let result = catch_unwind(|| drop(spawn(async {})));
      self.0.send(result.is_ok()).unwrap();
    }
  }
  let (tx, rx) = mpsc::channel();
  let rt = Runtime::new().unwrap();
  let spawns = Spawns(tx);
  drop(rt.handle().spawn(async move { let _spawns = spawns; std::future::pending::<()>().await }));
  rt.block_on(async { yield_now().await; yield_now().await });
  drop(rt);
  assert!(rx.recv().unwrap());
}

/// A timer leaves the reactor of its own runtime, not that of the latest.
#[test]
fn a_dropped_runtime_leaves_the_timers_of_others_alone() {
  run(|| {
    let (first, second) = (Runtime::new().unwrap(), Runtime::new().unwrap());
    let start = |rt: &Runtime, time| {
      let task = rt.handle().spawn(sleep(time));
      rt.block_on(async { yield_now().await; yield_now().await });
      task
    };
    drop(start(&first, Duration::from_secs(100)));
    let task = start(&second, Duration::from_millis(50));
    drop(first);
    second.block_on(task).unwrap();
  });
}

#[derive(Default)]
struct CountWakes(AtomicUsize);

impl Wake for CountWakes {
  fn wake(self: Arc<Self>) {
    self.0.fetch_add(1, Ordering::SeqCst);
  }
}

impl CountWakes {
  /// Polls `future`, which must not be ready, so that it waits with this waker.
  fn wait_for(self: &Arc<Self>, future: Pin<&mut impl Future>) {
    let waker = self.clone().into();
    assert!(future.poll(&mut Context::from_waker(&waker)).is_pending());
  }
}

/// The first timers of two runtimes, whose reactors number them alike. `leave` gets that of the first runtime,
/// inside the second one.
/// What `leave` returns stays until the second runtime's own sleep is over.
fn a_foreign_sleep_leaves_the_own_one_alone<R>(leave: impl FnOnce(Pin<Box<Sleep>>) -> R + Send + 'static) {
  run(|| {
    let (first, second) = (Runtime::new().unwrap(), Runtime::new().unwrap());
    let wakes = Arc::new(CountWakes::default());
    let mut foreign = Box::pin(sleep(Duration::from_secs(100)));
    first.block_on(async { wakes.wait_for(foreign.as_mut()) });
    let own = second.handle().spawn(sleep(SHORT * 10));
    second.block_on(async move {
      yield_now().await;
      yield_now().await;
      let _kept = leave(foreign);
      sleep(SHORT).await;
      own.await.unwrap();
    });
    assert_eq!(wakes.0.load(Ordering::SeqCst), 0);
  });
}

#[test]
fn a_sleep_dropped_in_another_runtime_stops_no_other() {
  a_foreign_sleep_leaves_the_own_one_alone(drop);
}

#[test]
fn a_sleep_polled_in_another_runtime_stops_no_other() {
  a_foreign_sleep_leaves_the_own_one_alone(|mut foreign| {
    let wakes = Arc::new(CountWakes::default());
    wakes.wait_for(foreign.as_mut());
    foreign
  });
}

#[test]
fn a_sleep_ends_in_the_runtime_that_polls_it() {
  run(|| {
    let (first, second) = (Runtime::new().unwrap(), Runtime::new().unwrap());
    // Under Miri, 20 ms may be over before the first poll.
    let mut moved = Box::pin(sleep(if cfg!(miri) { SHORT * 100 } else { SHORT * 4 }));
    let wakes = Arc::new(CountWakes::default());
    first.block_on(async { wakes.wait_for(moved.as_mut()) });
    second.block_on(moved);
    first.block_on(use_all());
  });
}

/// As above, with the first socket of each runtime.
#[test]
#[cfg_attr(miri, ignore = "Miri has no UDP")]
fn a_socket_dropped_in_another_runtime_silences_no_other() {
  a_foreign_socket_leaves_the_own_one_alone(false);
}

#[test]
#[cfg_attr(miri, ignore = "Miri has no UDP")]
fn a_socket_polled_in_another_runtime_silences_no_other() {
  a_foreign_socket_leaves_the_own_one_alone(true);
}

fn a_foreign_socket_leaves_the_own_one_alone(polls: bool) {
  run(move || {
    let (first, second) = (Runtime::new().unwrap(), Runtime::new().unwrap());
    let foreign = first.block_on(UdpSocket::bind("127.0.0.1:0")).unwrap();
    second.block_on(async {
      let own = UdpSocket::bind("127.0.0.1:0").await.unwrap();
      let address = own.local_addr().unwrap();
      let received = spawn(async move { own.recv_from(&mut [0; 1]).await.unwrap().0 });
      sleep(SHORT).await;
      if polls {
        let wakes = Arc::new(CountWakes::default());
        wakes.wait_for(pin!(foreign.recv_from(&mut [0; 1])));
      } else {
        drop(foreign);
      }
      std::net::UdpSocket::bind("127.0.0.1:0").unwrap().send_to(b"x", address).unwrap();
      assert_eq!(received.await.unwrap(), 1);
    });
  });
}

/// Only its own runtime sees the event, as in Tokio. The waker is the one set last, in the other runtime.
#[test]
#[cfg_attr(miri, ignore = "Miri has no UDP")]
fn a_socket_polled_in_another_runtime_is_woken_when_its_own_runs() {
  run(|| {
    let (first, second) = (Runtime::new().unwrap(), Runtime::new().unwrap());
    let socket = first.block_on(UdpSocket::bind("127.0.0.1:0")).unwrap();
    first.block_on(sleep(SHORT));
    let wakes = Arc::new(CountWakes::default());
    let mut buf = [0; 1];
    let mut receive = pin!(socket.recv_from(&mut buf));
    second.block_on(async { wakes.wait_for(receive.as_mut()) });
    std::net::UdpSocket::bind("127.0.0.1:0").unwrap().send_to(b"x", socket.local_addr().unwrap()).unwrap();
    first.block_on(sleep(SHORT));
    assert_eq!(wakes.0.load(Ordering::SeqCst), 1);
    assert_eq!(first.block_on(receive).unwrap().0, 1);
  });
}

/// A spawn that is refused, as its runtime is being dropped, drops the future when nothing is borrowed.
#[test]
fn a_refused_future_may_build_a_runtime_when_dropped() {
  struct Builds;
  impl Drop for Builds {
    fn drop(&mut self) { drop(Runtime::new().unwrap()); }
  }
  struct Spawns;
  impl Drop for Spawns {
    fn drop(&mut self) {
      let builds = Builds;
      drop(spawn(async move { let _builds = builds; }));
    }
  }
  let rt = Runtime::new().unwrap();
  let spawns = Spawns;
  drop(rt.handle().spawn(async move { let _spawns = spawns; std::future::pending::<()>().await }));
  rt.block_on(async { yield_now().await; yield_now().await });
  drop(rt);
}
