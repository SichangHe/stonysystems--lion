//! Where tasks and sockets of a runtime of several threads go. Asks Linux which `epoll` has which socket.
#![cfg(target_os = "linux")]

use lion::io::{AsyncReadExt, AsyncWriteExt};
use lion::net::{TcpListener, TcpStream};
use lion::runtime::MultiRuntime;
use std::io::{Read, Write};
use std::os::fd::AsRawFd;
use std::sync::Mutex;
use std::time::Duration;

/// The tests count what the whole process has.
static ALONE: Mutex<()> = Mutex::new(());
const BOUND: Duration = Duration::from_secs(5);

/// How many of the sockets each `epoll` of this process has, without those that have none.
fn n_per_epoll(sockets: &[i32]) -> Vec<usize> {
  let mut counts = Vec::new();
  for fd in std::fs::read_dir("/proc/self/fdinfo").unwrap() {
    let Ok(info) = std::fs::read_to_string(fd.unwrap().path()) else { continue };
    let known = info.lines().filter_map(|line| line.strip_prefix("tfd:")?.split_whitespace().next()?.parse().ok());
    counts.push(known.filter(|fd: &i32| sockets.contains(fd)).count());
  }
  counts.retain(|n| *n > 0);
  counts.sort_unstable();
  // The driver has a second descriptor of each.
  counts.into_iter().step_by(2).collect()
}

/// The usual server: `block_on` accepts.
#[test]
fn each_connection_belongs_to_the_worker_that_serves_it() {
  let _alone = ALONE.lock().unwrap_or_else(|e| e.into_inner());
  const N: usize = 12;
  let rt = MultiRuntime::new(3).unwrap();
  rt.block_on(async {
    let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let addr = listener.local_addr().unwrap();
    let (done_tx, done_rx) = lion::sync::oneshot::channel();
    let client = std::thread::spawn(move || {
      let mut all: Vec<_> = (0..N).map(|_| std::net::TcpStream::connect(addr).unwrap()).collect();
      for _ in 0..200 {
        for socket in &mut all {
          socket.write_all(b"ping").unwrap();
          let mut buf = [0; 4];
          socket.set_read_timeout(Some(BOUND)).unwrap();
          socket.read_exact(&mut buf).unwrap();
        }
      }
      let _ = done_tx.send(());
      all
    });
    let mut sockets = Vec::new();
    for _ in 0..N {
      let (mut stream, _) = listener.accept().await.unwrap();
      sockets.push(stream.as_raw_fd());
      drop(rt.handle().spawn(async move {
        let mut buf = [0; 100];
        while let Ok(n @ 1..) = stream.read(&mut buf).await { stream.write_all(&buf[..n]).await.unwrap(); }
      }));
    }
    done_rx.await.unwrap();
    assert_eq!(n_per_epoll(&sockets), [N / 3; 3]);
    drop(client.join().unwrap());
  });
}

/// Two tasks on two workers want the same new connection at once.
#[test]
fn two_workers_wait_first_at_the_same_time() {
  let _alone = ALONE.lock().unwrap_or_else(|e| e.into_inner());
  let rt = MultiRuntime::new(3).unwrap();
  for i in 0..1000 {
    let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let ours = std::net::TcpStream::connect(listener.local_addr().unwrap()).unwrap();
    let mut theirs = listener.accept().unwrap().0;
    let ours = std::sync::Arc::new(rt.block_on(async { TcpStream::from_std(ours).unwrap() }));
    let tasks = [(); 2].map(|_| {
      let ours = ours.clone();
      rt.handle().spawn(async move {
        loop {
          ours.readable().await.unwrap();
          if let Ok(1) = ours.try_read(&mut [0; 1]) { break; }
        }
      })
    });
    theirs.write_all(b"x").unwrap();
    std::thread::sleep(Duration::from_micros(i % 100));
    theirs.write_all(b"x").unwrap();
    rt.block_on(async { for task in tasks { lion::time::timeout(BOUND, task).await.expect("a task sleeps on").unwrap(); } });
  }
}
