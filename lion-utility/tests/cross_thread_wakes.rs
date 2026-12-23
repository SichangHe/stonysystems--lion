// Wakes from other threads. The proofs cover that a woken task is queued, but not that its
// executor wakes up for it: a wake pushes, then interrupts; the executor resets the interrupt,
// and sleeps only if there was none. If either side has this wrong, a wake can be missed until
// the park times out, after 100 ms, which these tests notice. For a wake that interrupts before
// it pushes, run the whole file: the tests load each other's CPUs, and caught it in each of 3
// runs. One at a time, they all missed it once.

use lion_executor::{spawn, Runtime, RuntimeBuilder};
use lion_utility::sync::oneshot;
use lion_utility::time::sleep;
use std::future::{poll_fn, Future};
use std::hint::spin_loop;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::SeqCst};
use std::sync::{Arc, Mutex};
use std::task::{Context, Poll, Wake, Waker};
use std::time::{Duration, Instant};

const ROUNDS: usize = if cfg!(miri) { 20 } else { 100_000 };

/// Two threads take turns: `sent` rounds were started, `seen` were noticed.
#[derive(Default)]
struct Turns {
  sent: AtomicUsize,
  seen: AtomicUsize,
  waker: Mutex<Option<Waker>>,
}

impl Turns {
  fn answer_all(self: Arc<Self>) -> impl Future<Output = ()> + Send {
    poll_fn(move |cx| {
      *self.waker.lock().unwrap() = Some(cx.waker().clone());
      let sent = self.sent.load(SeqCst);
      self.seen.store(sent, SeqCst);
      if sent == ROUNDS { Poll::Ready(()) } else { Poll::Pending }
    })
  }

  /// Wakes the other side again and again, at varying times after it last ran, so as to hit
  /// each moment on its way to sleep. Fails if many rounds took about as long as a park.
  fn send_all(&self) {
    let mut n_slow = 0;
    for round in 1..=ROUNDS {
      for _ in 0..round % 200 {
        spin_loop();
      }
      let start = Instant::now();
      self.sent.store(round, SeqCst);
      let waker = self.waker.lock().unwrap().clone();
      if let Some(waker) = waker {
        if round % 2 == 0 { waker.wake() } else { waker.wake_by_ref() }
      }
      while self.seen.load(SeqCst) != round {
        assert!(start.elapsed() < Duration::from_secs(60), "wake {round} was lost");
        std::thread::yield_now();
      }
      n_slow += (start.elapsed() > Duration::from_millis(50)) as usize;
    }
    // The machine may be busy, hence not 0.
    assert!(cfg!(miri) || n_slow < 5, "{n_slow} wakes did not end the park");
  }
}

#[test]
fn wakes_end_the_park_for_a_task() {
  let turns = Arc::new(Turns::default());
  let there = turns.clone();
  let sender = std::thread::spawn(move || there.send_all());
  let rt = Runtime::new().unwrap();
  let task = rt.handle().spawn(turns.answer_all());
  rt.block_on(task).unwrap();
  sender.join().unwrap();
}

/// An executor with tasks of its own to run looks for wakes from other threads only when the
/// park tells it to.
#[test]
fn wakes_reach_a_busy_executor() {
  let turns = Arc::new(Turns::default());
  let there = turns.clone();
  let sender = std::thread::spawn(move || there.send_all());
  let rt = Runtime::new().unwrap();
  let is_done = Arc::new(AtomicBool::new(false));
  let stop = is_done.clone();
  let busy = rt.handle().spawn(poll_fn(move |cx| {
    if stop.load(SeqCst) {
      return Poll::Ready(());
    }
    cx.waker().wake_by_ref();
    Poll::Pending
  }));
  let task = rt.handle().spawn(turns.answer_all());
  rt.block_on(async {
    task.await.unwrap();
    is_done.store(true, SeqCst);
    busy.await.unwrap();
  });
  sender.join().unwrap();
}

#[test]
fn wakes_end_the_park_for_block_on() {
  let turns = Arc::new(Turns::default());
  let there = turns.clone();
  let sender = std::thread::spawn(move || there.send_all());
  Runtime::new().unwrap().block_on(turns.answer_all());
  sender.join().unwrap();
}

/// The interrupt flag may still be set, from the wake that ended the last park, when the next
/// wake comes. That one then sends no event, and only the flag keeps the executor awake.
#[test]
fn a_wake_with_the_interrupt_flag_set_does_not_wait_for_the_park() {
  fn send_elsewhere(tx: oneshot::Sender<()>, delay: Duration) -> std::thread::JoinHandle<()> {
    std::thread::spawn(move || {
      std::thread::sleep(delay);
      let _ = tx.send(());
    })
  }
  // One poll per tick, so that a park comes before the woken task is found.
  let rt = RuntimeBuilder::new().event_interval(1).build().unwrap();
  let task = rt.handle().spawn(async {
    let mut times = Vec::new();
    for _ in 0..5 {
      let (go, wait_for_go) = oneshot::channel::<()>();
      let sleeper = spawn(async move { wait_for_go.await.is_ok() });
      let (tx, rx) = oneshot::channel::<()>();
      let ends_park = send_elsewhere(tx, Duration::from_millis(10));
      rx.await.ok();
      ends_park.join().unwrap();
      let start = Instant::now();
      send_elsewhere(go, Duration::ZERO).join().unwrap();
      assert!(sleeper.await.unwrap());
      times.push(start.elapsed());
    }
    times
  });
  let times = rt.block_on(task).unwrap();
  assert!(cfg!(miri) || times.iter().all(|t| *t < Duration::from_millis(50)), "{times:?}");
}

/// Many threads wake one task, whether it sleeps, waits in a queue or is being polled.
#[test]
fn no_wake_is_lost_among_many() {
  const N_THREADS: usize = 4;
  let n_wakes = ROUNDS / 2;
  let (count, waker) = (Arc::new(AtomicUsize::new(0)), Arc::new(Mutex::new(None::<Waker>)));
  let rt = Runtime::new().unwrap();
  let task = rt.handle().spawn({
    let (count, waker) = (count.clone(), waker.clone());
    poll_fn(move |cx| {
      if waker.lock().unwrap().is_none() {
        *waker.lock().unwrap() = Some(cx.waker().clone());
      }
      if count.load(SeqCst) == N_THREADS * n_wakes { Poll::Ready(()) } else { Poll::Pending }
    })
  });
  let threads: Vec<_> = (0..N_THREADS)
    .map(|_| {
      let (count, waker) = (count.clone(), waker.clone());
      std::thread::spawn(move || {
        let waker = loop {
          if let Some(waker) = waker.lock().unwrap().clone() {
            break waker;
          }
          std::thread::yield_now();
        };
        for _ in 0..n_wakes {
          count.fetch_add(1, SeqCst);
          waker.wake_by_ref();
        }
      })
    })
    .collect();
  rt.block_on(task).unwrap();
  threads.into_iter().for_each(|t| t.join().unwrap());
}

/// A waker that panics inside a park cuts that park short. A task that another thread woke
/// before must still run soon, even if the executor stays busy.
// Miri rejects how a timer reaches the reactor, `reactor/enter.rs`.
#[test]
#[cfg_attr(miri, ignore)]
fn a_panic_in_the_park_does_not_delay_a_wake() {
  struct Panics;
  impl Wake for Panics {
    fn wake(self: Arc<Self>) {
      panic!("a waker panics");
    }
  }
  // One poll per tick, so that a park comes before the woken task is found.
  let rt = RuntimeBuilder::new().event_interval(1).build().unwrap();
  let has_run = Arc::new(AtomicBool::new(false));
  let ran = has_run.clone();
  let (tx, rx) = oneshot::channel::<()>();
  drop(rt.handle().spawn(async move {
    rx.await.unwrap();
    ran.store(true, SeqCst);
  }));
  let is_done = has_run.clone();
  drop(rt.handle().spawn(poll_fn(move |cx| {
    if is_done.load(SeqCst) {
      return Poll::Ready(());
    }
    cx.waker().wake_by_ref();
    Poll::Pending
  })));
  let setup = rt.handle().spawn(async move {
    // Until the other task has been polled.
    for _ in 0..5 {
      yield_once().await;
    }
    let delay = Duration::from_millis(20);
    let mut timer = Box::pin(sleep(delay));
    assert!(timer.as_mut().poll(&mut Context::from_waker(&Arc::new(Panics).into())).is_pending());
    std::thread::spawn(move || tx.send(()).unwrap()).join().unwrap();
    std::thread::sleep(2 * delay);
    // The next park has the interrupt, and the timer that panics.
    std::future::pending::<()>().await;
  });
  let panicked = catch_unwind(AssertUnwindSafe(|| rt.block_on(setup).unwrap()));
  assert!(panicked.is_err() && !has_run.load(SeqCst), "the park did not panic in time");
  let mut n_ticks = 0;
  rt.block_on(poll_fn(|cx| {
    n_ticks += 1;
    cx.waker().wake_by_ref();
    if has_run.load(SeqCst) || n_ticks == 1000 { Poll::Ready(()) } else { Poll::Pending }
  }));
  assert!(n_ticks < 10, "the task ran after {n_ticks} ticks");
}

fn yield_once() -> impl Future<Output = ()> {
  let mut is_woken = false;
  poll_fn(move |cx| {
    if is_woken {
      return Poll::Ready(());
    }
    is_woken = true;
    cx.waker().wake_by_ref();
    Poll::Pending
  })
}
