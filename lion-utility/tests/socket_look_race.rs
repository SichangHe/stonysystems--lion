//! A look at a socket at every moment while its reactor, on another thread, notes an event. Two seconds
//! find a rare fault only sometimes: raise `end` for a real search.
#![cfg(not(miri))]

use lion_executor::{coop, Runtime};
use lion_utility::net::UnixStream;
use lion_utility::yield_now;
use std::io::Write;
use std::os::unix::net::UnixStream as Peer;
use std::pin::Pin;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::SeqCst};
use std::sync::Arc;
use std::task::{Context, Poll, Wake, Waker};
use std::time::{Duration, Instant};
use tokio::io::{AsyncRead, ReadBuf};

#[derive(Default)]
struct Count(AtomicUsize);

impl Wake for Count {
  fn wake(self: Arc<Self>) {
    self.0.fetch_add(1, SeqCst);
  }
}

/// One poll per event. If it finds nothing, the event must wake it.
#[test]
fn a_look_while_the_reactor_notes_an_event() {
  let is_over = Arc::new(AtomicBool::new(false));
  let (send, receive) = std::sync::mpsc::channel();
  let over = is_over.clone();
  let home = std::thread::spawn(move || {
    Runtime::new().unwrap().block_on(async {
      let (stream, peer) = Peer::pair().unwrap();
      send.send((UnixStream::from_std(stream).unwrap(), peer)).unwrap();
      // Looks for events all the time.
      while !over.load(SeqCst) {
        yield_now().await;
      }
    })
  });
  let (mut stream, mut peer): (UnixStream, Peer) = receive.recv().unwrap();
  let end = Instant::now() + Duration::from_secs(2);
  let (mut n_rounds, mut n_waits, mut lost) = (0u64, 0u64, None);
  let mut delay = 100u64;
  Runtime::new().unwrap().block_on(async {
    let count = Arc::new(Count::default());
    let waker = Waker::from(count.clone());
    let mut poll = || {
      let mut data = [0; 8];
      let mut buf = ReadBuf::new(&mut data);
      let mut cx = Context::from_waker(&waker);
      let poll = coop::without_limit(|| Pin::new(&mut stream).poll_read(&mut cx, &mut buf));
      matches!(poll, Poll::Ready(Ok(())))
    };
    while poll() {}
    'rounds: while Instant::now() < end {
      n_rounds += 1;
      let before = count.0.load(SeqCst);
      peer.write_all(b"x").unwrap();
      // Around the moment when the reactor notes it: later if the last look was too early.
      for _ in 0..delay + n_rounds % 8 {
        std::hint::spin_loop();
      }
      if !poll() {
        n_waits += 1;
        delay += 2;
        let start = Instant::now();
        while count.0.load(SeqCst) == before {
          if start.elapsed() > Duration::from_secs(2) {
            lost = Some(n_rounds);
            break 'rounds;
          }
          std::hint::spin_loop();
        }
        while !poll() {}
      } else {
        delay = delay.saturating_sub(2);
      }
      // Until it is not ready, and its waker is of no use any more.
      while poll() {}
    }
  });
  is_over.store(true, SeqCst);
  home.join().unwrap();
  println!("{n_rounds} rounds, {n_waits} waits");
  assert_eq!(lost, None, "the event of this round was lost");
}
