//! A task whose operations are always ready lets the others run now and then.

use futures_util::stream::{FuturesUnordered, StreamExt};
use lion::io::{AsyncReadExt, AsyncWriteExt};
use lion::net::{TcpListener, TcpStream, UdpSocket};
use lion::runtime::Runtime;
use lion::spawn;
use lion::sync::{broadcast, mpsc, oneshot, watch, Mutex, Notify, Semaphore};
use lion::time::{sleep_until, timeout, Instant};
use std::cell::RefCell;
use std::future::Future;
use std::rc::Rc;
use std::sync::atomic::{AtomicBool, Ordering::Relaxed};
use std::sync::Arc;
use std::time::Duration;

/// Far more than a turn may have.
const MANY: usize = 20_000;

/// Repeats `operation`, which is ready each time, until another task had a turn. In a task, and in `block_on` itself.
fn gives_way<F: AsyncFnMut() + 'static>(name: &str, make: impl AsyncFn() -> F) {
  async fn repeat(name: &str, mut operation: impl AsyncFnMut()) {
    let had_turn = Arc::new(AtomicBool::new(false));
    let other = had_turn.clone();
    spawn(async move { other.store(true, Relaxed) });
    let n = {
      let mut n = 0;
      while !had_turn.load(Relaxed) && n < MANY {
        operation().await;
        n += 1;
      }
      n
    };
    // A UDP step below costs the most: 16 of the 1024.
    assert!((60..MANY).contains(&n), "{name}: the other task had its turn after {n} operations");
  }
  Runtime::new().unwrap().block_on(async {
    repeat(name, make().await).await;
    let operation = make().await;
    // Its operations need not be `Send`, and all stay on this thread.
    let task = Unsent(Box::pin(repeat("in a task", operation)));
    spawn(task).await.unwrap_or_else(|e| panic!("{name}: {e}"));
  });
}

struct Unsent<F>(std::pin::Pin<Box<F>>);

/// SAFETY: `lion::spawn` in `block_on` of a `Runtime` keeps a task on the thread, and that is all that is used here.
unsafe impl<F> Send for Unsent<F> {}

impl<F: Future> Future for Unsent<F> {
  type Output = F::Output;

  fn poll(mut self: std::pin::Pin<&mut Self>, cx: &mut std::task::Context<'_>) -> std::task::Poll<F::Output> {
    self.0.as_mut().poll(cx)
  }
}

#[test]
fn a_channel_that_is_never_empty() {
  gives_way("mpsc", async || {
    let (tx, mut rx) = mpsc::channel(4);
    async move || {
      tx.send(1).await.unwrap();
      rx.recv().await.unwrap();
    }
  });
  gives_way("unbounded", async || {
    let (tx, mut rx) = mpsc::unbounded_channel();
    async move || {
      tx.send(1).unwrap();
      rx.recv().await.unwrap();
    }
  });
  gives_way("broadcast", async || {
    let (tx, mut rx) = broadcast::channel(4);
    async move || {
      tx.send(1).unwrap();
      rx.recv().await.unwrap();
    }
  });
  gives_way("watch", async || {
    let (tx, mut rx) = watch::channel(0);
    async move || {
      tx.send(1).unwrap();
      rx.changed().await.unwrap();
    }
  });
  gives_way("watch, value there", async || {
    let (tx, mut rx) = watch::channel(true);
    async move || {
      let _ = &tx;
      assert!(*rx.wait_for(|is_open| *is_open).await.unwrap());
    }
  });
  gives_way("oneshot", async || async || {
    let (tx, rx) = oneshot::channel();
    tx.send(1).unwrap();
    rx.await.unwrap();
  });
}

#[test]
fn a_lock_that_is_always_free() {
  gives_way("mutex", async || {
    let mutex = Mutex::new(0);
    async move || *mutex.lock().await += 1
  });
  gives_way("semaphore", async || {
    let semaphore = Semaphore::new(1);
    async move || drop(semaphore.acquire().await.unwrap())
  });
  gives_way("notify", async || {
    let notify = Notify::new();
    async move || {
      notify.notify_one();
      notify.notified().await;
    }
  });
}

#[test]
fn a_timer_that_is_always_due() {
  gives_way("sleep", async || {
    let past = Instant::now() - Duration::from_secs(1);
    async move || sleep_until(past).await
  });
}

async fn connected() -> (TcpStream, TcpStream) {
  let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
  let ours = TcpStream::connect(listener.local_addr().unwrap()).await.unwrap();
  (ours, listener.accept().await.unwrap().0)
}

#[test]
fn a_socket_that_always_has_data() {
  gives_way("read", async || {
    let (mut ours, mut theirs) = connected().await;
    // Enough for all reads. The kernel takes it at once.
    theirs.write_all(&[1; MANY]).await.unwrap();
    async move || {
      let _ = &theirs;
      ours.read_exact(&mut [0]).await.unwrap();
    }
  });
  gives_way("write", async || {
    let (mut ours, theirs) = connected().await;
    async move || {
      let _ = &theirs;
      ours.write_all(&[1]).await.unwrap();
    }
  });
}

#[test]
#[cfg_attr(miri, ignore = "Miri has no UDP")]
fn a_udp_socket_that_always_has_data() {
  gives_way("udp", async || {
    let socket = UdpSocket::bind("127.0.0.1:0").await.unwrap();
    let address = socket.local_addr().unwrap();
    async move || {
      socket.send_to(&[1], address).await.unwrap();
      socket.recv_from(&mut [0]).await.unwrap();
    }
  });
}

/// It goes on after all that were in the queue, as after `yield_now`.
#[test]
fn a_task_that_pauses_goes_to_the_back() {
  let log = Arc::new(std::sync::Mutex::new(Vec::new()));
  Runtime::new().unwrap().block_on(async {
    let (tx, mut rx) = mpsc::unbounded_channel();
    let log1 = log.clone();
    let busy = spawn(async move {
      log1.lock().unwrap().push("busy");
      // More than one turn, less than two.
      for _ in 0..1500 {
        tx.send(1).unwrap();
        rx.recv().await.unwrap();
      }
      log1.lock().unwrap().push("busy again");
    });
    for name in ["first", "second", "third"] {
      let log = log.clone();
      spawn(async move { log.lock().unwrap().push(name) });
    }
    busy.await.unwrap();
  });
  assert_eq!(*log.lock().unwrap(), ["busy", "first", "second", "third", "busy again"]);
}

/// The channel is always ready, so only the timeout can end this.
#[test]
fn a_timeout_ends_a_busy_loop() {
  Runtime::new().unwrap().block_on(async {
    let (tx, mut rx) = mpsc::unbounded_channel();
    let start = std::time::Instant::now();
    let busy = async {
      while start.elapsed() < Duration::from_secs(5) {
        tx.send(1).unwrap();
        rx.recv().await.unwrap();
      }
    };
    assert!(timeout(Duration::from_millis(20), busy).await.is_err());
  });
}

/// A part of a task that pauses is polled again: `FuturesUnordered` polls only what was woken through its own waker.
#[test]
fn a_part_of_a_task_goes_on_after_a_pause() {
  Runtime::new().unwrap().block_on(async {
    let n_done = Rc::new(RefCell::new(0));
    let mut parts: FuturesUnordered<_> = (0..3).map(|_| {
      let n_done = n_done.clone();
      async move {
        let mutex = Mutex::new(());
        for _ in 0..3000 {
          drop(mutex.lock().await);
        }
        *n_done.borrow_mut() += 1;
      }
    }).collect();
    let all = async { while parts.next().await.is_some() {} };
    timeout(Duration::from_secs(if cfg!(miri) { 100 } else { 10 }), all).await.expect("a part was forgotten");
    assert_eq!(*n_done.borrow(), 3);
  });
}
