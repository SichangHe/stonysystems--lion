//! Connections that were made in the runtime of one thread and are used in that of another. Before sockets
//! counted their events, 28 of 64 stopped within 5000 round trips.

use lion_executor::{spawn, Runtime};
use lion_utility::net::TcpStream;
use std::io::{Read, Write};
use std::sync::mpsc;
use std::thread;
use std::time::Duration;
use tokio::io::{AsyncReadExt, AsyncWriteExt};

#[test]
fn connections_go_on_in_the_runtime_of_another_thread() {
  const N: usize = if cfg!(miri) { 2 } else { 64 };
  const ROUNDS: usize = if cfg!(miri) { 20 } else { 5000 };
  let (tx, rx) = mpsc::channel::<TcpStream>();
  let mut theirs = vec![];
  let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
  let mut ours = vec![];
  for _ in 0..N {
    let t = std::net::TcpStream::connect(listener.local_addr().unwrap()).unwrap();
    t.set_nodelay(true).unwrap();
    t.set_read_timeout(Some(Duration::from_secs(20))).unwrap();
    theirs.push(t);
    let o = listener.accept().unwrap().0;
    o.set_nonblocking(true).unwrap();
    o.set_nodelay(true).unwrap();
    ours.push(o);
  }
  thread::spawn(move || Runtime::new().unwrap().block_on(async move {
    for o in ours { tx.send(TcpStream::from_std(o).unwrap()).unwrap(); }
    std::future::pending::<()>().await
  }));
  let streams: Vec<_> = rx.iter().take(N).collect();
  thread::spawn(move || Runtime::new().unwrap().block_on(async move {
    for mut s in streams {
      drop(spawn(async move {
        let mut b = [0; 1];
        loop {
          if s.read(&mut b).await.unwrap() == 0 { break }
          s.write_all(&b).await.unwrap();
        }
      }));
    }
    std::future::pending::<()>().await
  }));
  let clients: Vec<_> = theirs.into_iter().map(|mut t| thread::spawn(move || {
    for i in 0..ROUNDS {
      if t.write_all(b"x").is_err() || t.read_exact(&mut [0]).is_err() { return i }
    }
    ROUNDS
  })).collect();
  for client in clients {
    assert_eq!(client.join().unwrap(), ROUNDS);
  }
}
