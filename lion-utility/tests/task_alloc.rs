// The per-task allocation: when futures are dropped, when memory is freed, and wakes
// that arrive late, from other threads, or through another runtime's queues.

use lion_executor::{spawn, Runtime};
use lion_utility::sync::oneshot;
use lion_utility::yield_now;
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::future::poll_fn;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::task::{Poll, Waker};

/// Counts this thread's live bytes, so that parallel tests do not disturb each other.
struct CountingAlloc;

thread_local! {
  static LIVE_BYTES: Cell<isize> = const { Cell::new(0) };
}

unsafe impl GlobalAlloc for CountingAlloc {
  unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
    LIVE_BYTES.with(|b| b.set(b.get() + layout.size() as isize));
    unsafe { System.alloc(layout) }
  }

  unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
    LIVE_BYTES.with(|b| b.set(b.get() - layout.size() as isize));
    unsafe { System.dealloc(ptr, layout) }
  }
}

#[global_allocator]
static ALLOC: CountingAlloc = CountingAlloc;

const N: usize = if cfg!(miri) { 20 } else { 10_000 };

struct CountDrop(Arc<AtomicUsize>);
impl Drop for CountDrop {
  fn drop(&mut self) {
    self.0.fetch_add(1, Ordering::SeqCst);
  }
}

struct PanicOnDrop;
impl Drop for PanicOnDrop {
  fn drop(&mut self) {
    panic!("expected")
  }
}

/// Stores its own task's waker inside the task, then waits until `done`.
async fn hold_own_waker(_count: CountDrop, done: Arc<AtomicUsize>, out: Arc<Mutex<Vec<Waker>>>) {
  let mut own: Option<Waker> = None;
  poll_fn(|cx| {
    if done.load(Ordering::SeqCst) > 0 {
      return Poll::Ready(());
    }
    if own.is_none() {
      own = Some(cx.waker().clone());
      out.lock().unwrap().push(cx.waker().clone());
    }
    Poll::Pending
  })
  .await;
}

#[test]
fn finished_tasks_free_their_memory() {
  let rt = Runtime::new().unwrap();
  let round = || {
    rt.block_on(async {
      let handles: Vec<_> = (0..N).map(|i| spawn(async move {
        let big = [i as u8; 512];
        yield_now().await;
        big[i % 512]
      })).collect();
      for h in handles {
        h.await.unwrap();
      }
    })
  };
  round();
  round();
  let before = LIVE_BYTES.get();
  for _ in 0..5 {
    round();
  }
  let grown = LIVE_BYTES.get() - before;
  assert!(grown < 64 * N as isize, "{grown} bytes left behind by {} tasks", 5 * N);
}

#[test]
fn completion_drops_a_future_that_holds_its_own_waker() {
  let (count, done, out) = <(Arc<AtomicUsize>, Arc<AtomicUsize>, Arc<Mutex<Vec<Waker>>>)>::default();
  let rt = Runtime::new().unwrap();
  rt.block_on(async {
    let h = spawn(hold_own_waker(CountDrop(count.clone()), done.clone(), out.clone()));
    yield_now().await;
    yield_now().await;
    done.store(1, Ordering::SeqCst);
    let waker = out.lock().unwrap()[0].clone();
    waker.wake_by_ref();
    waker.wake_by_ref();
    h.await.unwrap();
    assert_eq!(count.load(Ordering::SeqCst), 1);
    // Wakes of a finished task are ignored.
    waker.wake();
    yield_now().await;
  });
}

#[test]
fn runtime_drop_drops_futures_whose_wakers_live_on() {
  let (count, done, out) = <(Arc<AtomicUsize>, Arc<AtomicUsize>, Arc<Mutex<Vec<Waker>>>)>::default();
  let rt = Runtime::new().unwrap();
  rt.block_on(async {
    for _ in 0..10 {
      drop(spawn(hold_own_waker(CountDrop(count.clone()), done.clone(), out.clone())));
    }
    yield_now().await;
    yield_now().await;
  });
  let never_polled = CountDrop(count.clone());
  drop(rt.handle().spawn(async move { drop(never_polled) }));
  assert_eq!(count.load(Ordering::SeqCst), 0);
  drop(rt);
  assert_eq!(count.load(Ordering::SeqCst), 11);
  let wakers = std::mem::take(&mut *out.lock().unwrap());
  assert_eq!(wakers.len(), 10);
  let there = wakers.clone();
  std::thread::spawn(move || there.into_iter().for_each(Waker::wake)).join().unwrap();
  wakers.into_iter().for_each(Waker::wake);
  // The next runtime on this thread finds those stale entries in its queues.
  Runtime::new().unwrap().block_on(async { spawn(async { 7 }).await.unwrap() });
}

#[test]
fn runtime_drop_frees_tasks_that_yielded() {
  let round = || {
    let (count, out) = <(Arc<AtomicUsize>, Arc<Mutex<Vec<Waker>>>)>::default();
    let rt = Runtime::new().unwrap();
    rt.block_on(async {
      for _ in 0..100 {
        let (held, out) = (CountDrop(count.clone()), out.clone());
        drop(spawn(async move {
          let _held = held;
          poll_fn(|cx| {
            out.lock().unwrap().push(cx.waker().clone());
            Poll::Ready(())
          }).await;
          loop {
            yield_now().await;
          }
        }));
      }
      // Keeps the queue busy.
      drop(spawn(poll_fn(|cx| -> Poll<()> {
        cx.waker().wake_by_ref();
        Poll::Pending
      })));
      yield_now().await;
      yield_now().await;
    });
    assert_eq!((count.load(Ordering::SeqCst), out.lock().unwrap().len()), (0, 100));
    drop(rt);
    assert_eq!(count.load(Ordering::SeqCst), 100);
    std::mem::take(&mut *out.lock().unwrap()).into_iter().for_each(Waker::wake);
  };
  round();
  let before = LIVE_BYTES.get();
  for _ in 0..5 {
    round();
  }
  let grown = LIVE_BYTES.get() - before;
  assert!(grown < 1000, "{grown} bytes left behind by 500 tasks");
}

#[test]
fn wakes_from_other_threads_arrive() {
  let rt = Runtime::new().unwrap();
  rt.block_on(async {
    for i in 0..N / 10 {
      let (tx, rx) = oneshot::channel::<usize>();
      let h = spawn(async move { rx.await.ok() });
      yield_now().await;
      let t = std::thread::spawn(move || { let _ = tx.send(i); });
      assert_eq!(h.await.unwrap(), Some(i));
      t.join().unwrap();
    }
  });
}

#[test]
fn panicking_task_is_dropped_and_not_polled_again() {
  let count = Arc::new(AtomicUsize::new(0));
  let rt = Runtime::new().unwrap();
  let held = CountDrop(count.clone());
  let waker = Arc::new(Mutex::new(None::<Waker>));
  let out = waker.clone();
  let task = rt.handle().spawn(async move {
    let _held = held;
    poll_fn(|cx| -> Poll<()> {
      *out.lock().unwrap() = Some(cx.waker().clone());
      panic!("expected")
    }).await
  });
  assert!(rt.block_on(task).unwrap_err().is_panic());
  assert_eq!(count.load(Ordering::SeqCst), 1);
  waker.lock().unwrap().take().unwrap().wake();
  assert_eq!(rt.block_on(async { spawn(async { 3 }).await.unwrap() }), 3);
}

#[test]
fn runtime_works_after_a_destructor_panics_at_completion() {
  let count = Arc::new(AtomicUsize::new(0));
  let rt = Runtime::new().unwrap();
  let p = PanicOnDrop;
  let task = rt.handle().spawn(poll_fn(move |_| { let _p = &p; Poll::Ready(()) }));
  drop(rt.handle().spawn(hold_own_waker(CountDrop(count.clone()), Arc::default(), Arc::default())));
  assert!(rt.block_on(task).unwrap_err().is_panic());
  assert_eq!(rt.block_on(async { spawn(async { 3 }).await.unwrap() }), 3);
  assert_eq!(count.load(Ordering::SeqCst), 0);
  drop(rt);
  assert_eq!(count.load(Ordering::SeqCst), 1);
}

#[test]
fn a_panicking_destructor_does_not_keep_other_futures_alive() {
  let (count, done, out) = <(Arc<AtomicUsize>, Arc<AtomicUsize>, Arc<Mutex<Vec<Waker>>>)>::default();
  let rt = Runtime::new().unwrap();
  rt.block_on(async {
    drop(spawn(hold_own_waker(CountDrop(count.clone()), done.clone(), out.clone())));
    drop(spawn(async { let _p = PanicOnDrop; std::future::pending::<()>().await }));
    drop(spawn(hold_own_waker(CountDrop(count.clone()), done.clone(), out.clone())));
    yield_now().await;
    yield_now().await;
  });
  drop(rt);
  assert_eq!(count.load(Ordering::SeqCst), 2);
}

/// The only waker goes during the poll. The worker's own reference keeps the task until the poll is over. Run this under
/// Miri, which sees a use of freed memory.
#[test]
fn a_poll_outlives_the_last_waker() {
  let runtime = Runtime::new().unwrap();
  let is_done = Arc::new(AtomicUsize::new(0));
  let is_done2 = is_done.clone();
  runtime.block_on(async move {
    let mut n_polls = 0;
    let mut kept = None;
    let mut data = Box::new(0);
    // Without its handle, nothing else has a waker.
    drop(spawn(poll_fn(move |cx| {
      n_polls += 1;
      // One that this poll cloned, and one from the last poll.
      drop(cx.waker().clone());
      drop(kept.take());
      *data += n_polls;
      if n_polls == 3 {
        is_done2.store(*data, Ordering::SeqCst);
        return Poll::Ready(());
      }
      kept = Some(cx.waker().clone());
      cx.waker().wake_by_ref();
      Poll::Pending
    })));
    while is_done.load(Ordering::SeqCst) == 0 {
      yield_now().await;
    }
    assert_eq!(is_done.load(Ordering::SeqCst), 6);
  });
}

/// Two runtimes are on one thread; neither may poll the other's tasks.
#[test]
fn runtimes_on_one_thread_do_not_poll_each_others_tasks() {
  let (a, b) = (Runtime::new().unwrap(), Runtime::new().unwrap());
  let waker = Arc::new(Mutex::new(None::<Waker>));
  let n_polls = Arc::new(AtomicUsize::new(0));
  let (out, polls) = (waker.clone(), n_polls.clone());
  drop(a.handle().spawn(poll_fn(move |cx| -> Poll<()> {
    *out.lock().unwrap() = Some(cx.waker().clone());
    polls.fetch_add(1, Ordering::SeqCst);
    Poll::Pending
  })));
  a.block_on(yield_now());
  a.block_on(yield_now());
  let polled = n_polls.load(Ordering::SeqCst);
  assert!(polled > 0);
  waker.lock().unwrap().as_ref().unwrap().wake_by_ref();
  b.block_on(async { yield_now().await; yield_now().await });
  assert_eq!(n_polls.load(Ordering::SeqCst), polled);
}

#[test]
fn late_wake_after_shutdown_releases_allocation() {
  let rt = Runtime::new().unwrap();
  let out = Arc::new(Mutex::new(Vec::<Waker>::new()));
  for _ in 0..8 {
    let out = out.clone();
    let padding = [7u8; 4096];
    drop(rt.handle().spawn(async move {
      poll_fn(|cx| {
        out.lock().unwrap().push(cx.waker().clone());
        Poll::<()>::Pending
      }).await;
      std::hint::black_box(padding);
    }));
  }
  rt.block_on(yield_now());
  drop(rt);
  let wakers = std::mem::take(&mut *out.lock().unwrap());
  assert_eq!(wakers.len(), 8);
  let before = LIVE_BYTES.get();
  wakers.into_iter().for_each(Waker::wake);
  let released = before - LIVE_BYTES.get();
  assert!(released >= 8 * 4096, "late wakes released only {released} bytes; task storage remains in TLS");
}

/// The context holds its queues, a queued task holds the context.
#[test]
fn runtime_dropped_with_queued_tasks_frees_them() {
  let round = || {
    let rt = Runtime::new().unwrap();
    let out = Arc::new(Mutex::new(Vec::<Waker>::new()));
    for _ in 0..8 {
      let out = out.clone();
      let padding = [7u8; 4096];
      drop(rt.handle().spawn(async move {
        poll_fn(|cx| {
          out.lock().unwrap().push(cx.waker().clone());
          Poll::<()>::Pending
        }).await;
        std::hint::black_box(padding);
      }));
    }
    rt.block_on(yield_now());
    let wakers = std::mem::take(&mut *out.lock().unwrap());
    assert_eq!(wakers.len(), 8);
    wakers.into_iter().for_each(Waker::wake);
  };
  round();
  let before = LIVE_BYTES.get();
  round();
  let kept = LIVE_BYTES.get() - before;
  assert!(kept <= 0, "a dropped runtime kept {kept} bytes");
}

struct SpawnOnDrop(lion_executor::ExecutorHandle, CountDrop, usize);
impl Drop for SpawnOnDrop {
  fn drop(&mut self) {
    if self.2 > 0 {
      let next = SpawnOnDrop(self.0.clone(), CountDrop(self.1.0.clone()), self.2 - 1);
      drop(self.0.spawn(async move {
        let _next = next;
        std::future::pending::<()>().await
      }));
    }
  }
}

/// New tasks that never ran wait in the local queue, and destructors spawn more meanwhile.
#[test]
fn tasks_spawned_before_and_during_shutdown_are_dropped() {
  let round = |ran: bool| {
    let n_drops = Arc::new(AtomicUsize::new(0));
    let rt = Runtime::new().unwrap();
    if !ran {
      rt.block_on(yield_now());
    }
    for _ in 0..8 {
      let guard = SpawnOnDrop(rt.handle().clone(), CountDrop(n_drops.clone()), 3);
      drop(rt.handle().spawn(async move {
        let _guard = guard;
        std::future::pending::<()>().await
      }));
    }
    if ran {
      rt.block_on(yield_now());
    }
    drop(rt);
    assert_eq!(n_drops.load(Ordering::SeqCst), 8 * 4);
  };
  for ran in [false, true] {
    round(ran);
    let before = LIVE_BYTES.get();
    round(ran);
    let kept = LIVE_BYTES.get() - before;
    assert!(kept <= 0, "a dropped runtime kept {kept} bytes");
  }
}
