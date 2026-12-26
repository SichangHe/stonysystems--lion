//! A timer belongs to the worker that made it. Here: one that is dropped elsewhere.

use lion::runtime::MultiRuntime;
use lion::sync::oneshot;
use lion::time::{sleep, timeout, Sleep};
use std::future::Future;
use std::pin::Pin;
use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};
use std::sync::mpsc::{channel, Sender};
use std::sync::{Arc, Mutex, Weak};
use std::task::{Context, Wake, Waker};
use std::thread;
use std::time::{Duration, Instant};

const HOUR: Duration = Duration::from_secs(3600);
/// Later than its first poll, also on a busy machine: before a worker's first sleep, that asks the real clock.
const SOON: Duration = Duration::from_millis(if cfg!(miri) { 2_000 } else { 50 });
const BOUND: Duration = Duration::from_secs(if cfg!(miri) { 200 } else { 5 });
/// Well below the 100 ms after which a worker looks again by itself.
const LIMIT: Duration = Duration::from_millis(50);
const N_ROUNDS: u32 = if cfg!(miri) { 20 } else { 300 };

/// Runs one closure as it wakes, and one as it is dropped.
struct Does<W: Fn() + Send + Sync, D: Fn() + Send + Sync>(W, D);

impl<W: Fn() + Send + Sync, D: Fn() + Send + Sync> Wake for Does<W, D> {
  fn wake(self: Arc<Self>) {
    (self.0)()
  }
}

impl<W: Fn() + Send + Sync, D: Fn() + Send + Sync> Drop for Does<W, D> {
  fn drop(&mut self) {
    (self.1)()
  }
}

type Timer = Pin<Box<Sleep>>;

/// To be called on the worker that is to have the timer, which then has the only reference to the waker.
fn timer<W, D>(duration: Duration, wake: W, drop: D) -> (Timer, Weak<Does<W, D>>)
where
  W: Fn() + Send + Sync + 'static,
  D: Fn() + Send + Sync + 'static,
{
  let waker = Arc::new(Does(wake, drop));
  let weak = Arc::downgrade(&waker);
  let mut timer = Box::pin(sleep(duration));
  assert!(timer.as_mut().poll(&mut Context::from_waker(&Waker::from(waker))).is_pending());
  (timer, weak)
}

fn is_gone_soon<T>(waker: &Weak<T>) {
  let start = Instant::now();
  while waker.strong_count() > 0 {
    assert!(start.elapsed() < BOUND, "the reactor still has the timer");
    thread::sleep(Duration::from_millis(1));
  }
}

/// For the worker that has the timer.
async fn is_gone_after_sleeps<T>(waker: &Weak<T>) {
  let start = Instant::now();
  while waker.strong_count() > 0 {
    assert!(start.elapsed() < BOUND, "the reactor still has the timer");
    sleep(Duration::from_millis(1)).await;
  }
}

fn that_never_steals() -> MultiRuntime {
  MultiRuntime::with_workers(2, lion::RuntimeBuilder::new().never_steal()).unwrap()
}

/// Runs `make` on one of two workers, which do not steal, as `make` could wait for a timer of a worker that then takes the blocking task.
/// Meanwhile the other drops what it is sent, after the time that comes with it, and then tells.
fn with_two<T, F>(make: impl FnOnce(Sender<(Timer, Duration, Sender<()>)>) -> F) -> T
where
  T: Send + 'static,
  F: Future<Output = T> + Send + 'static,
{
  let rt = that_never_steals();
  let (send, timers) = channel::<(Timer, Duration, Sender<()>)>();
  let dropper = rt.handle().spawn(async move {
    for (timer, wait, done) in timers {
      let start = Instant::now();
      while start.elapsed() < wait {
        std::hint::spin_loop();
      }
      drop(timer);
      done.send(()).unwrap();
    }
    thread::current().id()
  });
  let make = make(send);
  let maker = rt.handle().spawn(async { (make.await, thread::current().id()) });
  rt.block_on(async {
    let (result, here) = maker.await.unwrap();
    assert_ne!(dropper.await.unwrap(), here);
    result
  })
}

#[test]
fn a_timer_dropped_on_another_worker_goes_before_its_time() {
  with_two(|send| async move {
    let (timer, waker) = timer(HOUR, || (), || ());
    let (done, is_done) = channel();
    send.send((timer, Duration::ZERO, done)).unwrap();
    is_done.recv().unwrap();
    assert_eq!(waker.strong_count(), 1);
    is_gone_after_sleeps(&waker).await;
  });
}

/// On the timer's own worker, from the destructor, after the timer's owner has nothing else to do.
#[test]
fn the_destructor_of_its_waker_can_wake_a_task() {
  let times = with_two(|send| async move {
    let mut times = Vec::new();
    for _ in 0..9 {
      let (wake, is_woken) = oneshot::channel();
      let wake = Mutex::new(Some(wake));
      let (timer, _) = timer(HOUR, || (), move || wake.lock().unwrap().take().unwrap().send(()).unwrap());
      let (done, is_done) = channel();
      send.send((timer, Duration::ZERO, done)).unwrap();
      is_done.recv().unwrap();
      let start = Instant::now();
      timeout(BOUND, is_woken).await.expect("nothing dropped the waker").unwrap();
      times.push(start.elapsed());
    }
    times.sort();
    times
  });
  // The median, as a busy machine may be slow.
  assert!(cfg!(miri) || times[4] < LIMIT, "{times:?}");
}

/// Several at once: the reactor keeps the last one for the next timer, and returns its waker only later.
#[test]
fn the_destructors_of_their_wakers_can_set_timers() {
  with_two(|send| async move {
    let n_dropped = Arc::new(AtomicUsize::new(0));
    let (done, is_done) = channel();
    let wakers: Vec<_> = (0..3).map(|_| {
      let n_dropped = n_dropped.clone();
      let (timer, waker) = timer(HOUR, || (), move || {
        // Panics if the reactor is in use.
        drop(self::timer(HOUR, || (), || ()));
        n_dropped.fetch_add(1, SeqCst);
      });
      send.send((timer, Duration::ZERO, done.clone())).unwrap();
      waker
    }).collect();
    // This worker does not sleep before all three are in its list.
    (0..3).for_each(|_| is_done.recv().unwrap());
    for waker in wakers {
      is_gone_after_sleeps(&waker).await;
    }
    assert_eq!(n_dropped.load(SeqCst), 3);
  });
}

#[test]
fn a_timer_may_be_due_as_it_is_dropped() {
  let n_woken = with_two(|send| async move {
    let n_woken = Arc::new(AtomicUsize::new(0));
    for i in 0..N_ROUNDS {
      let count = Arc::new(AtomicUsize::new(0));
      let (ours, all) = (count.clone(), n_woken.clone());
      let wake = move || {
        ours.fetch_add(1, SeqCst);
        all.fetch_add(1, SeqCst);
      };
      let (timer, waker) = timer(Duration::from_millis(1), wake, || ());
      let (done, is_done) = channel();
      send.send((timer, Duration::from_micros(500 + u64::from(i) * 37 % 4000), done)).unwrap();
      // Its place in the wheel may go to these.
      sleep(Duration::from_millis(1)).await;
      sleep(Duration::from_millis(1)).await;
      is_done.recv().unwrap();
      is_gone_after_sleeps(&waker).await;
      assert!(count.load(SeqCst) <= 1);
    }
    n_woken.load(SeqCst)
  });
  println!("{n_woken} of {N_ROUNDS} were due first");
}

#[test]
fn the_worker_of_a_timer_may_have_ended() {
  let rt = MultiRuntime::new(2).unwrap();
  let ended = rt.block_on(rt.handle().spawn(async { timer(HOUR, || (), || ()) })).unwrap();
  drop(rt);
  is_gone_soon(&ended.1);
  // The number of its reactor is that of no worker here.
  with_two(|send| async move {
    let (done, is_done) = channel();
    send.send((ended.0, Duration::ZERO, done)).unwrap();
    is_done.recv().unwrap();
  });

  // A panic of a waker ends its worker, but not the runtime. Without steals the next task goes to the other worker.
  let rt = that_never_steals();
  let make = async { (timer(HOUR, || (), || ()), timer(SOON, || panic!("a waker"), || ())) };
  let ((timer, waker), panics) = rt.block_on(rt.handle().spawn(make)).unwrap();
  is_gone_soon(&waker);
  rt.block_on(rt.handle().spawn(async move { drop((timer, panics)) })).unwrap();
}

/// The reactor is in use then.
#[test]
fn a_waker_may_drop_a_timer_of_its_own_worker() {
  let rt = MultiRuntime::new(1).unwrap();
  let make = async {
    let (far, waker) = timer(HOUR, || (), || ());
    let far = Mutex::new(Some(far));
    (timer(SOON, move || drop(far.lock().unwrap().take()), || ()).0, waker)
  };
  let (_near, waker) = rt.block_on(rt.handle().spawn(make)).unwrap();
  is_gone_soon(&waker);
}
