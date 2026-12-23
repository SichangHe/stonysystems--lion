//! Findings of a review of f0deb1d: each `lion_*` test FAILS there. Each `tokio_*` test does the
//! same with Tokio and passes.

use lion_executor::{coop, Runtime};
use std::future::Future;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::pin::{pin, Pin};
use std::sync::{mpsc, Arc, Mutex};
use std::task::{Context, Poll, Wake, Waker};
use std::time::Duration;

const BOUND: Duration = Duration::from_secs(5);

/// Runs `f` on a thread, which stays if it hangs.
fn ends<T: Send + 'static>(bound: Duration, f: impl FnOnce() -> T + Send + 'static) -> T {
  let (tx, rx) = mpsc::channel();
  std::thread::spawn(move || tx.send(f()));
  match rx.recv_timeout(bound) {
    Ok(output) => output,
    Err(mpsc::RecvTimeoutError::Timeout) => panic!("hangs"),
    Err(_) => panic!("panicked"),
  }
}

fn on_lion<T>(future: impl Future<Output = T>) -> T {
  Runtime::new().unwrap().block_on(future)
}

fn on_tokio<T>(future: impl Future<Output = T>) -> T {
  tokio::runtime::Builder::new_current_thread().enable_all().build().unwrap().block_on(future)
}

fn poll_once<F: Future>(future: Pin<&mut F>, waker: &Waker) -> Poll<F::Output> {
  future.poll(&mut Context::from_waker(waker))
}

/// 1. A thread that polls no Lion task never gets new budget. After 2^32 units, each operation
/// says `Pending` for ever and wakes itself: the thread spins. `consume_budget` only makes that
/// quick; 2^32 messages through `blocking_recv` do the same.
#[test]
fn lion_budget_outside_a_runtime_does_not_run_out() {
  let (at_recv, spent) = mpsc::channel();
  let (done, received) = mpsc::channel();
  std::thread::spawn(move || {
    for _ in 0..(1u64 << 32) / u64::from(coop::SYSTEM_CALL) {
      let _ = poll_once(pin!(coop::consume_budget()), Waker::noop());
    }
    let (tx, mut rx) = lion_utility::sync::mpsc::channel(1);
    tx.try_send(7).unwrap();
    at_recv.send(()).unwrap();
    done.send(rx.blocking_recv()).unwrap();
  });
  spent.recv_timeout(Duration::from_secs(100)).expect("too slow to spend the budget");
  assert_eq!(received.recv_timeout(BOUND).expect("`blocking_recv` hangs, but there is a message"), Some(7));
}

macro_rules! status_closes_pipes {
  ($name:ident, $run:ident, $Command:path) => {
    /// 2. Tokio's `status` closes its ends of all pipes. Lion's keeps `stdout` and `stderr` and
    /// reads neither, so a child that writes more than a pipe holds never ends.
    #[test]
    fn $name() {
      ends(BOUND, || {
        $run(async {
          let mut command = <$Command>::new("head");
          command.args(["-c", "1000000", "/dev/zero"]).stdout(std::process::Stdio::piped());
          command.stderr(std::process::Stdio::null()).kill_on_drop(true);
          let _ = command.status().await.unwrap();
        })
      });
    }
  };
}
status_closes_pipes!(lion_status_closes_pipes, on_lion, lion_utility::process::Command);
status_closes_pipes!(tokio_status_closes_pipes, on_tokio, tokio::process::Command);

macro_rules! priority {
  ($name:ident, $run:ident, $AsyncFd:ty) => {
    /// 3. `Interest::PRIORITY` is accepted, but no waker is kept for it: this waits for ever.
    #[test]
    fn $name() {
      ends(BOUND, || {
        $run(async {
          let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
          let sender = std::net::TcpStream::connect(listener.local_addr().unwrap()).unwrap();
          let receiver = listener.accept().unwrap().0;
          receiver.set_nonblocking(true).unwrap();
          let fd = std::os::fd::AsRawFd::as_raw_fd(&sender);
          assert_eq!(unsafe { libc::send(fd, [1u8].as_ptr().cast(), 1, libc::MSG_OOB) }, 1);
          let interest = tokio::io::Interest::PRIORITY;
          let fd = <$AsyncFd>::with_interest(receiver, interest).unwrap();
          let ready = fd.ready(interest).await.unwrap().ready();
          assert!(ready.is_priority());
        })
      });
    }
  };
}
priority!(lion_priority_wakes, on_lion, lion_utility::net::AsyncFd::<std::net::TcpStream>);
priority!(tokio_priority_wakes, on_tokio, tokio::io::unix::AsyncFd::<std::net::TcpStream>);

/// Owns something that is dropped with the last clone, as a waker does that is an `Arc` of a task.
struct Owner<T>(#[allow(dead_code)] Mutex<T>);

impl<T: Send> Wake for Owner<T> {
  fn wake(self: Arc<Self>) {}
}

fn owner<T: Send + 'static>(value: T) -> Waker {
  Arc::new(Owner(Mutex::new(value))).into()
}

macro_rules! waker_drops_permit {
  ($poll:ident, $leave:ident, $Semaphore:path) => {
    /// 4a. A new waker replaces, under the semaphore's lock, one that owns a permit.
    #[test]
    fn $poll() {
      ends(BOUND, || {
        let semaphore = Arc::new(<$Semaphore>::new(1));
        let waker = owner(semaphore.clone().try_acquire_owned().unwrap());
        let mut acquire = pin!(semaphore.acquire());
        assert!(poll_once(acquire.as_mut(), &waker).is_pending());
        drop(waker);
        // This drops the permit, and the next poll takes it.
        assert!(poll_once(acquire.as_mut(), Waker::noop()).is_pending());
        assert!(poll_once(acquire.as_mut(), Waker::noop()).is_ready());
      });
    }

    /// 4b. The same when the future is dropped.
    #[test]
    fn $leave() {
      ends(BOUND, || {
        let semaphore = Arc::new(<$Semaphore>::new(1));
        let waker = owner(semaphore.clone().try_acquire_owned().unwrap());
        let mut acquire = Box::pin(semaphore.acquire());
        assert!(poll_once(acquire.as_mut(), &waker).is_pending());
        drop(waker);
        drop(acquire);
        assert_eq!(semaphore.available_permits(), 1);
      });
    }
  };
}
waker_drops_permit!(lion_replaced_waker_owns_a_permit, lion_left_waker_owns_a_permit, lion_utility::sync::Semaphore);
waker_drops_permit!(tokio_replaced_waker_owns_a_permit, tokio_left_waker_owns_a_permit, tokio::sync::Semaphore);

/// 5a. The error of a task that ends before `spawn` has stored its ID has another ID.
#[test]
fn lion_join_error_has_the_id_of_its_handle() {
  let (tx, rx) = mpsc::channel();
  let (stop, stopped) = lion_utility::sync::oneshot::channel::<()>();
  let runtime = std::thread::spawn(move || {
    on_lion(async move {
      tx.send(lion_executor::ExecutorHandle::current()).unwrap();
      let _ = stopped.await;
    })
  });
  let handle = rx.recv().unwrap();
  let n = 300_000;
  let mut n_wrong = 0;
  for _ in 0..n {
    // Without the panic hook, which would print.
    let task = handle.spawn(async { std::panic::resume_unwind(Box::new(())) });
    let id = task.id();
    while !task.is_finished() {
      std::hint::spin_loop();
    }
    let result: Poll<Result<(), _>> = poll_once(pin!(task), Waker::noop());
    let Poll::Ready(Err(e)) = result else { panic!() };
    n_wrong += u32::from(e.id() != id);
  }
  let _ = stop.send(());
  runtime.join().unwrap();
  assert_eq!(n_wrong, 0, "of {n}");
}

/// 5b. Always so for a task that a `LocalSet` got before the runtime ran.
#[test]
fn lion_local_task_has_the_id_of_its_handle() {
  let set = lion_utility::task::LocalSet::new();
  let task = set.spawn_local(async { lion_executor::try_id().unwrap() });
  let id = task.id();
  assert_eq!(set.block_on(&Runtime::new().unwrap(), task).unwrap(), id);
}

#[test]
fn tokio_local_task_has_the_id_of_its_handle() {
  let set = tokio::task::LocalSet::new();
  let task = set.spawn_local(async { tokio::task::id() });
  let id = task.id();
  let rt = tokio::runtime::Builder::new_current_thread().build().unwrap();
  assert_eq!(set.block_on(&rt, task).unwrap(), id);
}

macro_rules! notify_last {
  ($name:ident, $Notify:path) => {
    /// 6. What `notify_last` gave to a future that is then dropped goes to the last of the others.
    #[test]
    fn $name() {
      let notify = <$Notify>::new();
      let (mut a, mut b) = (pin!(notify.notified()), pin!(notify.notified()));
      let mut c = Box::pin(notify.notified());
      assert!(poll_once(a.as_mut(), Waker::noop()).is_pending());
      assert!(poll_once(b.as_mut(), Waker::noop()).is_pending());
      assert!(poll_once(c.as_mut(), Waker::noop()).is_pending());
      notify.notify_last();
      drop(c);
      assert!(poll_once(b, Waker::noop()).is_ready());
      assert!(poll_once(a, Waker::noop()).is_pending());
    }
  };
}
notify_last!(lion_notify_last_is_passed_to_the_last, lion_utility::sync::Notify);
notify_last!(tokio_notify_last_is_passed_to_the_last, tokio::sync::Notify);

/// 7. A runtime that is gone drops the future inside `spawn`, while the current handle is
/// borrowed. A destructor that enters a runtime then panics.
#[test]
fn lion_a_future_refused_by_spawn_may_enter_a_runtime() {
  struct Enters(lion_executor::ExecutorHandle, mpsc::Sender<bool>);
  impl Drop for Enters {
    fn drop(&mut self) {
      let result = catch_unwind(AssertUnwindSafe(|| drop(self.0.enter())));
      self.1.send(result.is_ok()).unwrap();
    }
  }
  let handle = on_lion(async { lion_executor::ExecutorHandle::current() });
  let _guard = handle.enter();
  let (tx, rx) = mpsc::channel();
  let enters = Enters(handle.clone(), tx);
  let _task = lion_executor::spawn(async move { drop(enters) });
  assert!(rx.recv_timeout(BOUND).unwrap());
}
