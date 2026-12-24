//! The usual server: one task accepts in `block_on`, and spawns one for each connection.

use lion::io::{AsyncReadExt, AsyncWriteExt};
use lion::net::{TcpListener, TcpStream};
use lion::runtime::{Builder, MultiRuntime};
use lion::{spawn, JoinHandle};
use std::collections::HashSet;
use std::future::Future;
use std::io::{Read, Write};
use std::net::SocketAddr;
use std::pin::Pin;
use std::thread::{self, ThreadId};
use std::time::Duration;

const N_CONNECTIONS: usize = 12;
const N_ROUNDS: usize = if cfg!(miri) { 3 } else { 50 };

type Serve = Pin<Box<dyn Future<Output = ThreadId> + Send>>;

async fn echo(mut stream: TcpStream) -> ThreadId {
  let mut buffer = [0];
  while stream.read(&mut buffer).await.unwrap() > 0 {
    stream.write_all(&buffer).await.unwrap();
  }
  thread::current().id()
}

/// Pauses before each request, so that the server mostly has to wait for it.
fn client(address: SocketAddr) {
  let mut stream = std::net::TcpStream::connect(address).unwrap();
  stream.set_read_timeout(Some(Duration::from_secs(5))).unwrap();
  for round in 0..N_ROUNDS {
    thread::sleep(Duration::from_micros(200));
    stream.write_all(&[round as u8]).unwrap();
    let mut answer = [0];
    stream.read_exact(&mut answer).expect("the server does not answer");
    assert_eq!(answer, [round as u8]);
  }
}

/// Returns on which threads the connections ended.
async fn serve(spawn: impl Fn(Serve) -> JoinHandle<ThreadId>) -> HashSet<ThreadId> {
  let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
  let address = listener.local_addr().unwrap();
  let clients: Vec<_> = (0..N_CONNECTIONS).map(|_| thread::spawn(move || client(address))).collect();
  let mut connections = Vec::new();
  for _ in 0..N_CONNECTIONS {
    connections.push(spawn(Box::pin(echo(listener.accept().await.unwrap().0))));
  }
  let mut threads = HashSet::new();
  for connection in connections {
    threads.insert(connection.await.unwrap());
  }
  clients.into_iter().for_each(|client| client.join().unwrap());
  threads
}

/// `lion::spawn` in `block_on` gives tasks to the workers.
#[test]
fn tasks_of_spawn_serve_connections() {
  #[lion::main(flavor = "multi_thread", worker_threads = 3)]
  async fn run() -> HashSet<ThreadId> {
    serve(|task| spawn(task)).await
  }
  let threads = run();
  assert!(!threads.contains(&thread::current().id()));
}

#[test]
fn workers_serve_connections() {
  let runtime = MultiRuntime::with_workers(3, lion::RuntimeBuilder::new().never_steal()).unwrap();
  let handle = runtime.handle().clone();
  assert_eq!(runtime.block_on(serve(move |task| handle.spawn(task))).len(), 3);
}

#[test]
fn the_handle_of_the_builders_runtime_serves_connections() {
  let runtime = Builder::new_multi_thread().worker_threads(3).build().unwrap();
  let threads = runtime.block_on(serve(|task| runtime.handle().spawn(task)));
  assert!(!threads.contains(&thread::current().id()));
}
