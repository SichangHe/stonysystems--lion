// A runtime goes away while another thread wakes its tasks. A task that is queued after the
// queue was emptied would keep itself alive: queue -> task -> context -> queue.
// One test only: it counts the bytes of the whole process.

use lion_executor::Runtime;
use std::alloc::{GlobalAlloc, Layout, System};
use std::future::poll_fn;
use std::hint::spin_loop;
use std::sync::atomic::{AtomicIsize, AtomicUsize, Ordering::SeqCst};
use std::sync::{Arc, Mutex};
use std::task::{Poll, Waker};

static LIVE_BYTES: AtomicIsize = AtomicIsize::new(0);

struct Counting;

unsafe impl GlobalAlloc for Counting {
  unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
    LIVE_BYTES.fetch_add(layout.size() as isize, SeqCst);
    System.alloc(layout)
  }

  unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
    LIVE_BYTES.fetch_sub(layout.size() as isize, SeqCst);
    System.dealloc(ptr, layout)
  }
}

#[global_allocator]
static ALLOCATOR: Counting = Counting;

const N_TASKS: usize = if cfg!(miri) { 3 } else { 50 };

/// Wakes what it is sent as soon as the round starts.
#[derive(Default)]
struct Sender {
  wakers: Mutex<Vec<Waker>>,
  started: AtomicUsize,
  done: AtomicUsize,
}

fn wait_for(counter: &AtomicUsize, round: usize) {
  while counter.load(SeqCst) != round {
    if cfg!(miri) { std::thread::yield_now() } else { spin_loop() }
  }
}

fn wake_during_shutdown(round: usize, sender: &Sender) {
  let wakers = Arc::new(Mutex::new(Vec::<Waker>::new()));
  let rt = Runtime::new().unwrap();
  for _ in 0..N_TASKS {
    let wakers = wakers.clone();
    rt.handle().spawn(poll_fn::<(), _>(move |cx| {
      wakers.lock().unwrap().push(cx.waker().clone());
      Poll::Pending
    }));
  }
  while wakers.lock().unwrap().len() < N_TASKS {
    rt.block_on(lion_utility::yield_now());
  }
  *sender.wakers.lock().unwrap() = std::mem::take(&mut *wakers.lock().unwrap());
  sender.started.store(round, SeqCst);
  drop(rt);
  wait_for(&sender.done, round);
}

/// With the wake queues emptied before the idle tasks are finished, this failed in 6 of 6 runs.
#[test]
fn wakes_during_shutdown_leak_nothing() {
  let n_rounds = if cfg!(miri) { 10 } else { 10_000 };
  let sender = Arc::new(Sender::default());
  let there = sender.clone();
  let thread = std::thread::spawn(move || {
    for round in 1..=n_rounds {
      wait_for(&there.started, round);
      let wakers = std::mem::take(&mut *there.wakers.lock().unwrap());
      (0..round % 200).for_each(|_| spin_loop());
      // The last tasks are finished last.
      wakers.into_iter().rev().for_each(Waker::wake);
      there.done.store(round, SeqCst);
    }
  });
  let mut before = 0;
  for round in 1..=n_rounds {
    wake_during_shutdown(round, &sender);
    if round == n_rounds / 10 {
      before = LIVE_BYTES.load(SeqCst);
    }
  }
  let leaked = LIVE_BYTES.load(SeqCst) - before;
  thread.join().unwrap();
  assert!(leaked < 200, "{leaked} bytes leaked");
}
