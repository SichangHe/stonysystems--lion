//! A short read says that the OS has no more. Not so if TCP urgent data or the size of a call ended it.

use lion_executor::Runtime;
use lion_utility::net::TcpStream;
use lion_utility::time::{sleep, timeout};
use std::io::Write;
use std::net::TcpListener;
use std::os::fd::AsRawFd;
use std::time::Duration;
use tokio::io::{AsyncReadExt, AsyncWriteExt};

fn pair() -> (std::net::TcpStream, std::net::TcpStream) {
  let listener = TcpListener::bind("127.0.0.1:0").unwrap();
  let here = std::net::TcpStream::connect(listener.local_addr().unwrap()).unwrap();
  here.set_nonblocking(true).unwrap();
  (here, listener.accept().unwrap().0)
}

extern "C" {
  fn send(socket: i32, data: *const u8, len: usize, flags: i32) -> isize;
}

fn send_urgent(there: &std::net::TcpStream) {
  const MSG_OOB: i32 = 1;
  assert_eq!(unsafe { send(there.as_raw_fd(), b"!".as_ptr(), 1, MSG_OOB) }, 1);
}

/// Reads until it has as many bytes, or fails if nothing comes for a second.
async fn read_all(stream: &mut TcpStream, n: usize) -> Vec<u8> {
  let mut all = Vec::new();
  let mut buf = [0; 100];
  while all.len() < n {
    let read = timeout(Duration::from_secs(1), stream.read(&mut buf)).await;
    all.extend_from_slice(&buf[..read.unwrap_or_else(|_| panic!("stalls after {all:?}")).unwrap()]);
  }
  all
}

/// All has come before the reactor looks for the first time, or after it did.
#[test]
#[cfg_attr(miri, ignore = "Miri has no urgent data")]
fn urgent_data_does_not_stall_a_read() {
  for is_seen_before in [false, true] {
    let (here, mut there) = pair();
    Runtime::new().unwrap().block_on(async move {
      let mut stream = TcpStream::from_std(here).unwrap();
      if is_seen_before {
        there.write_all(b"0").unwrap();
        assert_eq!(read_all(&mut stream, 1).await, b"0");
        assert!(timeout(Duration::from_millis(20), stream.read(&mut [0; 1])).await.is_err());
      }
      for _ in 0..3 {
        there.write_all(b"abc").unwrap();
        send_urgent(&there);
        there.write_all(b"def").unwrap();
        // The event for all of it is over before the read.
        sleep(Duration::from_millis(100)).await;
        assert_eq!(read_all(&mut stream, 6).await, b"abcdef");
      }
    });
  }
}

/// It wakes the reader in vain, which must then wait on, and get what comes next.
#[test]
#[cfg_attr(miri, ignore = "Miri has no urgent data")]
fn urgent_data_alone_is_no_data() {
  let (here, mut there) = pair();
  Runtime::new().unwrap().block_on(async move {
    let mut stream = TcpStream::from_std(here).unwrap();
    for _ in 0..3 {
      send_urgent(&there);
      assert!(timeout(Duration::from_millis(50), stream.read(&mut [0; 9])).await.is_err());
      there.write_all(b"abc").unwrap();
      assert_eq!(read_all(&mut stream, 3).await, b"abc");
    }
  });
}

/// The two sides on two threads, so that the urgent data comes at any point of a read.
#[test]
#[cfg_attr(miri, ignore = "Miri has no urgent data")]
fn urgent_data_does_not_stall_an_exchange() {
  let (here, mut there) = pair();
  there.set_read_timeout(Some(Duration::from_secs(5))).unwrap();
  let other = std::thread::spawn(move || {
    for _ in 0..2000 {
      there.write_all(b"abc").unwrap();
      send_urgent(&there);
      there.write_all(b"def").unwrap();
      let mut answer = [0];
      std::io::Read::read_exact(&mut there, &mut answer).expect("no answer");
    }
  });
  Runtime::new().unwrap().block_on(async move {
    let mut stream = TcpStream::from_std(here).unwrap();
    for _ in 0..2000 {
      assert_eq!(read_all(&mut stream, 6).await, b"abcdef");
      stream.write_all(b"k").await.unwrap();
    }
  });
  other.join().unwrap();
}
