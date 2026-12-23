//! Programs that wait for ever in Lion, but not in Tokio's runtime with several threads. Each ignored test
//! is one of them and fails; `TOKIO_GAPS.md` names them. (authored by agents)

use lion::net::TcpListener;
use lion::runtime::{Builder, Handle, Runtime};
use lion::task::block_in_place;
use std::io::Result;
use std::sync::mpsc;
use std::thread;
use std::time::Duration;

const BOUND: Duration = Duration::from_secs(if cfg!(miri) { 60 } else { 2 });

/// With one worker. Without and with work stealing.
fn both(program: fn(Runtime)) {
  let mut hang = Vec::new();
  for steals in [false, true] {
    let (send, done) = mpsc::channel();
    thread::spawn(move || {
      program(Builder::new_multi_thread().worker_threads(1).work_stealing(steals).enable_all().build().unwrap());
      send.send(()).unwrap();
    });
    match done.recv_timeout(BOUND) {
      Err(mpsc::RecvTimeoutError::Timeout) => hang.push(steals),
      result => result.unwrap(),
    }
  }
  assert!(hang.is_empty(), "hangs with work stealing = {hang:?}");
}

async fn bind() -> TcpListener {
  TcpListener::bind("127.0.0.1:0").await.unwrap()
}

/// Its client comes only later, so `accept` has to wait.
async fn accept(listener: &TcpListener) -> Result<()> {
  let addr = listener.local_addr()?;
  let client = thread::spawn(move || {
    thread::sleep(Duration::from_millis(50));
    std::net::TcpStream::connect(addr)
  });
  let result = listener.accept().await.map(|_| ());
  if result.is_ok() {
    client.join().unwrap()?;
  }
  result
}

fn elsewhere<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> T {
  thread::spawn(f).join().unwrap()
}

/// The reactor of the first call is gone. Tokio's goes on; here it is at least an error.
#[test]
#[cfg_attr(miri, ignore = "Miri knows no listeners of mio")]
fn a_socket_of_an_earlier_handle_block_on_gives_an_error() {
  both(|runtime| {
    let handle = runtime.handle().clone();
    let listener = elsewhere(move || handle.block_on(bind()));
    let error = runtime.block_on(accept(&listener)).unwrap_err();
    assert!(error.to_string().contains("Handle::block_on"), "{error}");
    let handle = runtime.handle().clone();
    elsewhere(move || handle.block_on(accept(&listener))).unwrap_err();
  });
}

#[test]
#[ignore = "hangs without work stealing: nobody polls the reactor of `block_on`"]
fn a_socket_of_block_on_used_elsewhere_after_it() {
  both(|runtime| {
    let listener = runtime.block_on(bind());
    let handle = runtime.handle().clone();
    elsewhere(move || handle.block_on(accept(&listener))).unwrap();
  });
}

#[test]
#[ignore = "hangs: the thread that is joined waits for a socket whose reactor is on the joining thread"]
fn block_on_joins_a_thread_that_uses_its_socket() {
  both(|runtime| {
    let handle = runtime.handle().clone();
    runtime.block_on(async {
      let listener = bind().await;
      elsewhere(move || handle.block_on(accept(&listener))).unwrap();
    });
  });
}

#[test]
#[ignore = "hangs, as in `block_on`: here the reactor is the only worker's"]
fn a_task_joins_a_thread_that_uses_its_socket() {
  both(|runtime| {
    let handle = runtime.handle().clone();
    let task = runtime.spawn(async {
      let listener = bind().await;
      block_in_place(|| elsewhere(move || handle.block_on(accept(&listener)))).unwrap();
    });
    runtime.block_on(task).unwrap();
  });
}

#[test]
#[ignore = "hangs: all workers block, and no thread takes their place"]
fn the_only_worker_blocks_for_another_task() {
  both(|runtime| {
    let task = runtime.spawn(async {
      let other = lion::spawn(async {});
      block_in_place(|| Handle::current().block_on(other)).unwrap();
    });
    runtime.block_on(task).unwrap();
  });
}
