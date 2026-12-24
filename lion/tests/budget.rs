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
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::Relaxed};
use std::sync::Arc;
use std::task::{Context, Poll, Wake, Waker};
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
    // A UDP step below costs the most: 16 of the 1024. But on a busy machine its datagram may come late, and then it waits.
    let at_least = if name == "udp" { 1 } else { 60 };
    assert!((at_least..MANY).contains(&n), "{name}: the other task had its turn after {n} operations");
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

  fn poll(mut self: std::pin::Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<F::Output> {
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

/// As `futures::executor::block_on`: polls again as soon as it is woken, in the same turn of the task around it.
fn other_executor<T>(future: impl Future<Output = T>) -> T {
  struct Woken(AtomicBool);
  impl Wake for Woken {
    fn wake(self: Arc<Self>) {
      self.0.store(true, Relaxed);
    }
  }
  let woken = Arc::new(Woken(AtomicBool::new(true)));
  let waker = Waker::from(woken.clone());
  let mut future = std::pin::pin!(future);
  loop {
    // Else it would wait for ever: nothing else can wake it here.
    assert!(woken.0.swap(false, Relaxed), "refused, but not woken");
    if let Poll::Ready(output) = future.as_mut().poll(&mut Context::from_waker(&waker)) {
      return output;
    }
  }
}

/// Many more operations than a turn has: in one executor, and in many short ones in the same turn.
#[test]
fn another_executor_inside_a_task_ends() {
  async fn receive(n: usize) {
    let (tx, mut rx) = mpsc::unbounded_channel();
    for _ in 0..n {
      tx.send(1).unwrap();
      rx.recv().await.unwrap();
    }
  }
  Runtime::new().unwrap().block_on(async {
    spawn(async { other_executor(receive(5000)) }).await.unwrap();
    spawn(async { (0..5000).for_each(|_| other_executor(receive(1))) }).await.unwrap();
    other_executor(receive(5000));
  });
}

/// Beside a branch that is always ready, as in `select!`. What is refused does not end the loop.
#[test]
fn a_loop_that_never_gives_pending_back_ends() {
  Runtime::new().unwrap().block_on(async {
    let n = spawn(async {
      let (tx, mut rx) = mpsc::unbounded_channel();
      (0..5000).for_each(|_| tx.send(1).unwrap());
      drop(tx);
      let mut n = 0;
      std::future::poll_fn(|cx| loop {
        let mut recv = std::pin::pin!(rx.recv());
        match recv.as_mut().poll(cx) {
          Poll::Ready(Some(_)) => n += 1,
          Poll::Ready(None) => return Poll::Ready(n),
          // The other branch wins.
          Poll::Pending => {}
        }
      })
      .await
    });
    assert_eq!(n.await.unwrap(), 5000);
  });
}

/// Polls all parts each time, also those that nobody woke.
struct PollsAll<F>(Vec<std::pin::Pin<Box<F>>>);

impl<F: Future<Output = ()>> Future for PollsAll<F> {
  type Output = ();

  fn poll(mut self: std::pin::Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<()> {
    self.0.retain_mut(|part| part.as_mut().poll(cx).is_pending());
    if self.0.is_empty() { Poll::Ready(()) } else { Poll::Pending }
  }
}

/// Of parts that are always ready. Gives the most operations between two turns of another task.
fn most_operations_in_a_turn(n_parts: usize, join: Join) -> usize {
  const N_TURNS: usize = 5;
  let (n_operations, n_turns) = (Arc::new(AtomicUsize::new(0)), Arc::new(AtomicUsize::new(0)));
  Runtime::new().unwrap().block_on(async {
    let parts = (0..n_parts).map(|_| {
      let (n_operations, n_turns) = (n_operations.clone(), n_turns.clone());
      async move {
        let mutex = Mutex::new(());
        while n_turns.load(Relaxed) < N_TURNS {
          drop(mutex.lock().await);
          // If the other task never came, this would not end.
          assert!(n_operations.fetch_add(1, Relaxed) < 1_000_000, "the other task had no turn");
        }
      }
    });
    let busy = async {
      match join {
        Join::PollsAll => PollsAll(parts.map(Box::pin).collect()).await,
        Join::PollsWoken => parts.collect::<FuturesUnordered<_>>().collect().await,
        Join::Pairs => {
          let parts: Vec<_> = parts.map(Box::pin).collect();
          let mut parts = parts.into_iter();
          let pairs = std::iter::from_fn(|| parts.next().map(|first| std::iter::once(first).chain(parts.next())));
          let sets = pairs.map(|pair| pair.collect::<FuturesUnordered<_>>().collect::<()>());
          PollsAll(sets.map(Box::pin).collect()).await
        }
      }
    };
    // `block_on` polls the busy one, and the other is a task.
    let other = spawn({
      let (n_operations, n_turns) = (n_operations.clone(), n_turns.clone());
      async move {
        let (mut most, mut before) = (0, 0);
        while n_turns.fetch_add(1, Relaxed) < N_TURNS {
          lion::task::yield_now().await;
          let now = n_operations.load(Relaxed);
          most = most.max(now - before);
          before = now;
        }
        most
      }
    });
    busy.await;
    other.await.unwrap()
  })
}

#[derive(Clone, Copy, Debug)]
enum Join {
  /// All parts each time, with the task's waker.
  PollsAll,
  /// `FuturesUnordered`: only those that were woken, each with a waker of its own.
  PollsWoken,
  /// Of many `FuturesUnordered`, each with two parts.
  Pairs,
}

#[test]
fn a_task_of_many_parts_still_gives_way() {
  for (n_parts, join, n_budgets) in [
    (1000, Join::PollsAll, 1),
    // Of its 3000 parts that are refused in one turn, each 1024 bring one more budget. So it is longer, but it ends.
    (3000, Join::PollsAll, 3),
    (1000, Join::PollsWoken, 1),
    (3000, Join::PollsWoken, 1),
    // Two of each pair are refused.
    (3000, Join::Pairs, 3),
  ] {
    let most = most_operations_in_a_turn(n_parts, join);
    assert_eq!(most, n_budgets * 1024, "{n_parts} parts, {join:?}");
  }
}

/// Each round has as many operations as the units and the refusals together. So if those of `now_or_never` were counted together with
/// those of the task's own waker, `lock().await` would be ready each time.
#[test]
fn a_task_that_also_tries_still_gives_way() {
  let had_turn = Arc::new(AtomicBool::new(false));
  let other = had_turn.clone();
  Runtime::new().unwrap().block_on(async {
    let busy = spawn(async move {
      let mutex = Mutex::new(());
      for n in 0..1000 {
        if had_turn.load(Relaxed) {
          return n;
        }
        drop(mutex.lock().await);
        for _ in 0..2047 {
          let mut lock = std::pin::pin!(mutex.lock());
          let _ = lock.as_mut().poll(&mut Context::from_waker(Waker::noop()));
        }
      }
      panic!("the other task had no turn");
    });
    spawn(async move { other.store(true, Relaxed) });
    assert_eq!(busy.await.unwrap(), 2);
  });
}
