// A runtime goes away while another thread wakes its tasks. A task that is queued after the
// queue was emptied would keep itself alive: queue -> task -> context -> queue.
// One test only: it counts the bytes of the whole process.

use lion_executor::Runtime;
use std::alloc::{GlobalAlloc, Layout, System};
use std::future::poll_fn;
use std::hint::spin_loop;
use std::sync::atomic::{AtomicBool, AtomicIsize, Ordering::SeqCst};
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

fn wake_during_shutdown(round: usize) {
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
  let wakers = std::mem::take(&mut *wakers.lock().unwrap());
  let go = Arc::new(AtomicBool::new(false));
  let sender = std::thread::spawn({
    let go = go.clone();
    move || {
      while !go.load(SeqCst) {
        spin_loop();
      }
      // Half of the rounds delay this side, the others the shutdown.
      (0..round / 2 % 100 * (round % 2)).for_each(|_| spin_loop());
      // The last tasks are finished last.
      wakers.into_iter().rev().for_each(Waker::wake);
    }
  });
  go.store(true, SeqCst);
  (0..round / 2 % 100 * (1 - round % 2)).for_each(|_| spin_loop());
  drop(rt);
  sender.join().unwrap();
}

#[test]
fn wakes_during_shutdown_leak_nothing() {
  let n_rounds = if cfg!(miri) { 10 } else { 2000 };
  (0..n_rounds / 10).for_each(wake_during_shutdown);
  let before = LIVE_BYTES.load(SeqCst);
  (0..n_rounds).for_each(wake_during_shutdown);
  let leaked = LIVE_BYTES.load(SeqCst) - before;
  assert!(leaked < 200, "{leaked} bytes leaked");
}
