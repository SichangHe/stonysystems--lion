// A runtime or a waker kept in a thread-local is dropped while the thread's other
// thread-locals are going away. A panic there would abort the process.

use lion_executor::{spawn, Runtime};
use lion_utility::time::{sleep, Duration};
use lion_utility::yield_now;
use std::cell::RefCell;
use std::future::poll_fn;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use std::task::{Poll, Waker};

#[test]
fn runtime_in_tls_drops_without_panicking() {
  struct AtExit {
    runtime: Option<Runtime>,
    panicked: Arc<AtomicBool>,
  }
  impl Drop for AtExit {
    fn drop(&mut self) {
      let result = catch_unwind(AssertUnwindSafe(|| drop(self.runtime.take())));
      self.panicked.store(result.is_err(), Ordering::SeqCst);
    }
  }
  thread_local! {
    static AT_EXIT: RefCell<Option<AtExit>> = const { RefCell::new(None) };
  }
  let panicked = Arc::new(AtomicBool::new(false));
  let observed = panicked.clone();
  std::thread::spawn(move || {
    AT_EXIT.with(|slot| {
      *slot.borrow_mut() = Some(AtExit {
        runtime: Some(Runtime::new().unwrap()), panicked: observed,
      });
    });
  }).join().unwrap();
  assert!(!panicked.load(Ordering::SeqCst), "Runtime::drop panicked during TLS teardown");
}

#[test]
fn late_tls_wake_does_not_panic() {
  struct LateWake {
    waker: Option<Waker>,
    panicked: Arc<AtomicBool>,
  }
  impl Drop for LateWake {
    fn drop(&mut self) {
      let result = catch_unwind(AssertUnwindSafe(|| self.waker.take().unwrap().wake()));
      self.panicked.store(result.is_err(), Ordering::SeqCst);
    }
  }
  thread_local! {
    static LATE: RefCell<Option<LateWake>> = const { RefCell::new(None) };
  }
  let panicked = Arc::new(AtomicBool::new(false));
  let observed = panicked.clone();
  std::thread::spawn(move || {
    LATE.with(|slot| {
      let rt = Runtime::new().unwrap();
      let saved = Arc::new(Mutex::new(None));
      let out = saved.clone();
      drop(rt.handle().spawn(poll_fn(move |cx| {
        *out.lock().unwrap() = Some(cx.waker().clone());
        Poll::<()>::Pending
      })));
      rt.block_on(yield_now());
      *slot.borrow_mut() = Some(LateWake {
        waker: saved.lock().unwrap().take(), panicked: observed,
      });
      drop(rt);
    });
  }).join().unwrap();
  assert!(!panicked.load(Ordering::SeqCst), "waking a cancelled task accessed destroyed TLS");
}

/// In a thread-local's destructor, when Lion's own thread-locals may be gone. Aborts where it fails.
#[test]
fn a_runtime_works_while_its_thread_exits() {
  fn use_runtime() {
    Runtime::new().unwrap().block_on(async { spawn(sleep(Duration::from_millis(1))).await.unwrap() });
  }
  struct AtExit;
  impl Drop for AtExit {
    fn drop(&mut self) {
      use_runtime();
    }
  }
  thread_local!(static AT_EXIT: AtExit = const { AtExit });
  std::thread::spawn(|| {
    AT_EXIT.with(|_| {});
    use_runtime();
  }).join().unwrap();
}
