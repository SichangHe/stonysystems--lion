//! A socket that was made in `block_on`, and is used by a task on a worker when `block_on` is over.

use lion::io::{AsyncReadExt, AsyncWriteExt};
use lion::net::{TcpListener, TcpStream};
use lion::runtime::Builder;
use std::io::{Read, Write};
use std::time::Duration;

async fn echo(mut stream: TcpStream) {
  let mut byte = [0; 1];
  while stream.read_exact(&mut byte).await.is_ok() {
    stream.write_all(&byte).await.unwrap();
  }
}

#[test]
#[ignore = "known problem: only the thread that made a socket polls for it, and it waits for ever \
            once `block_on` is over (TCB_and_limitations.md, known problems)"]
fn a_worker_goes_on_with_a_socket_after_block_on() {
  let runtime = Builder::new_multi_thread().worker_threads(2).enable_all().build().unwrap();
  let listener = runtime.block_on(TcpListener::bind("127.0.0.1:0")).unwrap();
  let mut client = std::net::TcpStream::connect(listener.local_addr().unwrap()).unwrap();
  let (stream, _) = runtime.block_on(listener.accept()).unwrap();
  drop(runtime.spawn(echo(stream)));
  client.set_read_timeout(Some(Duration::from_secs(5))).unwrap();
  for _ in 0..20 {
    // Until the task waits.
    std::thread::sleep(Duration::from_millis(2));
    client.write_all(b"x").unwrap();
    client.read_exact(&mut [0]).expect("the task was not woken");
  }
}
