//! A socket whose task runs on another thread than its reactor. An event may then come at any
//! moment of a poll, and there is no second one: if it is missed, the task waits for ever.

use lion_executor::{spawn, Runtime};
use lion_utility::net::{AsyncFd, TcpListener, TcpStream, UdpSocket};
use lion_utility::time::{timeout, Duration};
use std::future::Future;
use std::io::{ErrorKind, Read, Result, Write};
use std::os::unix::net::UnixStream;
use std::pin::{pin, Pin};
use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};
use std::sync::{mpsc, Arc, Mutex};
use std::task::{Context, RawWaker, RawWakerVTable, Wake, Waker};
use std::thread;
use tokio::io::{AsyncReadExt, AsyncWriteExt, Interest, ReadBuf};

const BOUND: Duration = Duration::from_secs(if cfg!(miri) { 1000 } else { 5 });

/// A stream, and its other side, which blocks.
async fn pair() -> (TcpStream, std::net::TcpStream) {
  let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
  let stream = TcpStream::connect(listener.local_addr().unwrap()).await.unwrap();
  (stream, listener.accept().unwrap().0)
}

/// Runs `test` on another runtime and thread than that of the socket which `make` returns.
/// `test` can call its last argument to wait until the socket's reactor has noted all events.
fn elsewhere<S: Send + 'static, T: Future<Output = ()>>(
  make: impl AsyncFnOnce() -> S,
  test: impl FnOnce(S, Arc<dyn Fn() + Send + Sync>) -> T + Send + 'static,
) {
  Runtime::new().unwrap().block_on(async {
    let (socket, (mut marker, marker_peer)) = (make().await, pair().await);
    let (noted, wait) = mpsc::channel();
    let wait = Mutex::new((marker_peer, wait));
    // The events come in the order of the writes.
    let wait_noted = move || {
      let mut wait = wait.lock().unwrap();
      wait.0.write_all(b"x").unwrap();
      wait.1.recv().unwrap();
    };
    let tester = thread::spawn(move || {
      // Dropped last: then this reactor is polled no more.
      let wait_noted = Arc::new(wait_noted);
      Runtime::new().unwrap().block_on(async {
        timeout(BOUND, test(socket, wait_noted.clone())).await.expect("the event was lost")
      })
    });
    while marker.read_u8().await.is_ok() {
      noted.send(()).unwrap();
    }
    tester.join().unwrap();
  });
}

#[test]
fn try_io_keeps_an_event_that_came_since() {
  elsewhere(pair, |(stream, mut peer), wait_noted| async move {
    let result: Result<()> = stream.try_io(Interest::READABLE, || {
      // As if this had read before the write.
      peer.write_all(b"x").unwrap();
      wait_noted();
      Err(ErrorKind::WouldBlock.into())
    });
    assert_eq!(result.unwrap_err().kind(), ErrorKind::WouldBlock);
    stream.readable().await.unwrap();
    assert_eq!(stream.try_read(&mut [0; 8]).unwrap(), 1);
  });
}

#[test]
fn async_io_keeps_an_event_that_came_since() {
  elsewhere(pair, |(stream, mut peer), wait_noted| async move {
    let mut n_calls = 0;
    let read = stream.async_io(Interest::READABLE, || {
      n_calls += 1;
      if n_calls == 2 {
        return Ok(());
      }
      peer.write_all(b"x").unwrap();
      wait_noted();
      Err(ErrorKind::WouldBlock.into())
    });
    read.await.unwrap();
  });
}

#[test]
fn async_fd_guard_keeps_an_event_that_came_since() {
  let make = async || {
    let (socket, peer) = UnixStream::pair().unwrap();
    socket.set_nonblocking(true).unwrap();
    (AsyncFd::new(socket).unwrap(), peer)
  };
  elsewhere(make, |(fd, mut peer), wait_noted| async move {
    let mut guard = fd.readable().await.unwrap();
    let error = guard.get_inner().read(&mut [0; 8]).unwrap_err();
    assert_eq!(error.kind(), ErrorKind::WouldBlock);
    peer.write_all(b"x").unwrap();
    wait_noted();
    guard.clear_ready();
    fd.readable().await.unwrap();
    // With nothing new, the guard clears.
    let mut guard = fd.readable().await.unwrap();
    assert_eq!(guard.get_inner().read(&mut [0; 8]).unwrap(), 1);
    guard.clear_ready();
    assert!(timeout(Duration::from_millis(20), fd.readable()).await.is_err());
  });
}

/// Whose first clone runs `on_clone`.
struct CloneHook {
  on_clone: Mutex<Option<Box<dyn FnOnce() + Send>>>,
  n_wakes: AtomicUsize,
}

impl Wake for CloneHook {
  fn wake(self: Arc<Self>) {
    self.n_wakes.fetch_add(1, SeqCst);
  }
}

static HOOKED: RawWakerVTable = RawWakerVTable::new(
  |data| {
    // SAFETY: `poll_with_hook`'s reference.
    let hook = unsafe { &*(data as *const Arc<CloneHook>) };
    let on_clone = hook.on_clone.lock().unwrap().take();
    if let Some(on_clone) = on_clone {
      on_clone();
    }
    let waker = std::mem::ManuallyDrop::new(Waker::from(hook.clone()));
    RawWaker::new(waker.data(), waker.vtable())
  },
  |_| unreachable!(),
  |_| unreachable!(),
  |_| {},
);

/// The socket clones the waker after it found nothing to read, and before anyone can wake it.
#[test]
fn an_event_before_the_waker_is_stored_wakes() {
  elsewhere(pair, |(mut stream, mut peer), wait_noted| async move {
    let on_clone = Box::new(move || {
      peer.write_all(b"x").unwrap();
      wait_noted();
      // Else the stream ends, which would be another event.
      std::mem::forget(peer);
    });
    let hook = Arc::new(CloneHook { on_clone: Mutex::new(Some(on_clone)), n_wakes: AtomicUsize::new(0) });
    // SAFETY: `hook` outlives this waker.
    let waker = unsafe { Waker::from_raw(RawWaker::new(&hook as *const _ as *const (), &HOOKED)) };
    let (mut cx, mut data) = (Context::from_waker(&waker), [0; 8]);
    let mut buf = ReadBuf::new(&mut data);
    let mut poll = || tokio::io::AsyncRead::poll_read(Pin::new(&mut stream), &mut cx, &mut buf);
    assert!(poll().is_pending());
    assert!(hook.on_clone.lock().unwrap().is_none());
    assert_eq!(hook.n_wakes.load(SeqCst), 1, "the event was lost");
    assert!(poll().is_ready());
  });
}

/// The other sides write and read on this thread, at varying times after the last answer.
fn exchange(mut peer: std::net::TcpStream, rounds: usize) {
  peer.set_nodelay(true).unwrap();
  peer.set_read_timeout(Some(BOUND)).unwrap();
  for round in 0..rounds {
    for _ in 0..round * 7 % 300 {
      std::hint::spin_loop();
    }
    let byte = [round as u8; 64];
    peer.write_all(&byte).unwrap();
    let mut answer = [0; 64];
    peer.read_exact(&mut answer).expect("an event was lost");
    assert_eq!(answer, byte);
  }
}

const ROUNDS: usize = if cfg!(miri) { 10 } else { 20_000 };

/// The reactor's thread has nothing else to do, so it notes each event at once.
#[test]
fn echo_on_other_threads() {
  Runtime::new().unwrap().block_on(async {
    let mut threads = Vec::new();
    let (all_done, mut done) = lion_utility::sync::mpsc::channel::<()>(1);
    for is_split in [false, true] {
      let (stream, peer) = pair().await;
      stream.set_nodelay(true).unwrap();
      let done = all_done.clone();
      threads.push(thread::spawn(move || {
        exchange(peer, ROUNDS);
        drop(done);
      }));
      let (mut reader, mut writer) = stream.into_split();
      if !is_split {
        threads.push(thread::spawn(move || {
          Runtime::new().unwrap().block_on(async {
            let mut data = [0; 64];
            while reader.read_exact(&mut data).await.is_ok() {
              writer.write_all(&data).await.unwrap();
            }
          })
        }));
        continue;
      }
      // The halves wait on two threads.
      let (send, receive) = mpsc::channel::<[u8; 64]>();
      threads.push(thread::spawn(move || {
        Runtime::new().unwrap().block_on(async {
          let mut data = [0; 64];
          while reader.read_exact(&mut data).await.is_ok() {
            send.send(data).unwrap();
          }
        })
      }));
      threads.push(thread::spawn(move || {
        Runtime::new().unwrap().block_on(async {
          for data in receive {
            writer.write_all(&data).await.unwrap();
          }
        })
      }));
    }
    drop(all_done);
    assert!(done.recv().await.is_none());
    // The other ends are closed, and only this reactor hears of it.
    let joining = lion_executor::spawn_blocking(move || threads.into_iter().for_each(|t| t.join().unwrap()));
    joining.await.unwrap();
  });
}

/// Writers wait too: one side sends more than the buffers hold.
#[test]
fn a_full_buffer_wakes_a_writer_on_another_thread() {
  const LEN: usize = if cfg!(miri) { 100_000 } else { 100_000_000 };
  elsewhere(pair, |(mut stream, mut peer), _| async move {
    let reader = thread::spawn(move || {
      let (mut data, mut n) = (vec![0; 50_000], 0);
      while n < LEN {
        n += peer.read(&mut data).unwrap();
      }
      n
    });
    let chunk = vec![7; 10_000];
    for _ in 0..LEN / chunk.len() {
      stream.write_all(&chunk).await.unwrap();
    }
    assert_eq!(reader.join().unwrap(), LEN);
  });
}

/// Tasks on several threads wait for one listener.
#[test]
fn accept_on_several_threads() {
  let n_each = if cfg!(miri) { 3 } else { 1000 };
  Runtime::new().unwrap().block_on(async {
    let listener = Arc::new(TcpListener::bind("127.0.0.1:0").await.unwrap());
    let address = listener.local_addr().unwrap();
    let mut n_accepted = Vec::new();
    for _ in 0..3 {
      let listener = listener.clone();
      n_accepted.push(lion_executor::spawn_blocking(move || {
        Runtime::new().unwrap().block_on(async {
          loop {
            let (mut stream, _) = listener.accept().await.unwrap();
            let is_last = stream.read_u8().await.unwrap() == 1;
            stream.write_all(b"x").await.unwrap();
            if is_last {
              return;
            }
          }
        })
      }));
    }
    let client = lion_executor::spawn_blocking(move || {
      for round in 0..n_each + 3 {
        let mut stream = std::net::TcpStream::connect(address).unwrap();
        stream.set_read_timeout(Some(BOUND)).unwrap();
        stream.write_all(&[(round >= n_each) as u8]).unwrap();
        stream.read_exact(&mut [0]).expect("a connection was not accepted");
      }
    });
    client.await.unwrap();
    for thread in n_accepted {
      thread.await.unwrap();
    }
  });
}

/// Two threads take messages from one `UdpSocket` and send the answers with it, and neither is its reactor's.
#[test]
#[cfg_attr(miri, ignore = "Miri knows no datagram sockets")]
fn two_threads_use_one_udp_socket() {
  const N: u32 = 3000;
  Runtime::new().unwrap().block_on(async {
    let socket = Arc::new(UdpSocket::bind("127.0.0.1:0").await.unwrap());
    let address = socket.local_addr().unwrap();
    let start = Arc::new(std::sync::Barrier::new(2));
    let answering: Vec<_> = (0..2).map(|_| (socket.clone(), start.clone())).map(|(socket, start)| {
      lion_executor::spawn_blocking(move || {
        start.wait();
        Runtime::new().unwrap().block_on(async {
          let mut n_answers = 0;
          loop {
            let mut message = [0; 5];
            let (n, from) = timeout(BOUND, socket.recv_from(&mut message)).await.expect("an event was lost").unwrap();
            assert_eq!(n, 4);
            assert_eq!(socket.send_to(&message[..n], from).await.unwrap(), n);
            n_answers += 1;
            if message[..n] == u32::MAX.to_le_bytes() {
              return n_answers;
            }
          }
        })
      })
    }).collect();
    let asking = lion_executor::spawn_blocking(move || {
      // One message at a time from each, so that no buffer is ever full and the OS drops none.
      let ask = move || {
        let socket = std::net::UdpSocket::bind("127.0.0.1:0").unwrap();
        socket.connect(address).unwrap();
        socket.set_read_timeout(Some(BOUND)).unwrap();
        for n in (0..N).chain([u32::MAX]) {
          socket.send(&n.to_le_bytes()).unwrap();
          let mut answer = [0; 5];
          assert_eq!(socket.recv(&mut answer).expect("a message or its answer was lost"), 4);
          assert_eq!(answer[..4], n.to_le_bytes());
        }
      };
      let other = thread::spawn(ask);
      ask();
      other.join().unwrap();
    });
    asking.await.unwrap();
    let mut n_answers = 0;
    for thread in answering {
      n_answers += thread.await.unwrap();
    }
    assert_eq!(n_answers, 2 * (N + 1));
  });
}

/// A socket goes away on another thread while its reactor waits for its events.
#[test]
fn sockets_dropped_on_another_thread_while_events_come() {
  let rounds = if cfg!(miri) { 3 } else { 300 };
  Runtime::new().unwrap().block_on(async {
    for _ in 0..rounds {
      let (mut stream, mut peer) = pair().await;
      let writer = thread::spawn(move || {
        for _ in 0..20 {
          if peer.write_all(b"x").is_err() {
            return;
          }
        }
      });
      let reader = lion_executor::spawn_blocking(move || {
        Runtime::new().unwrap().block_on(async {
          let mut data = [0; 1];
          stream.read_exact(&mut data).await.unwrap();
          // Its waker is with the reactor when it is dropped.
          let mut buf = [0; 100];
          let _ = timeout(Duration::from_micros(50), pin!(async { while stream.read(&mut buf).await.is_ok_and(|n| n > 0) {} })).await;
        })
      });
      spawn(async move { reader.await.unwrap() }).await.unwrap();
      writer.join().unwrap();
    }
  });
}
