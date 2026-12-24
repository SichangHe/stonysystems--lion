//! `block_in_place`, and sockets in an inner `block_on` while the worker waits for it.

use lion::io::{AsyncReadExt, ErrorKind};
use lion::net::TcpStream;
use lion::runtime::{Handle, MultiRuntime};
use lion::task::block_in_place;
use lion::time::{timeout, Duration};
use std::future::Future;
use std::io::Write;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::thread;

const BOUND: Duration = Duration::from_secs(5);

fn pair() -> (std::net::TcpStream, std::net::TcpStream) {
  let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
  let ours = std::net::TcpStream::connect(listener.local_addr().unwrap()).unwrap();
  (ours, listener.accept().unwrap().0)
}

/// In a task on the only worker of a runtime.
fn on_worker<T: Send + 'static>(future: impl Future<Output = T> + Send + 'static) -> T {
  let rt = MultiRuntime::new(1).unwrap();
  rt.block_on(rt.handle().spawn(future)).unwrap()
}

/// Nothing could wake it: a wait here would never end.
#[test]
fn a_wait_for_the_outer_runtimes_socket_is_an_error() {
  on_worker(async {
    let (ours, mut theirs) = pair();
    let mut ours = TcpStream::from_std(ours).unwrap();
    // Has the worker register it.
    assert!(timeout(Duration::from_millis(20), ours.read_u8()).await.is_err());
    for _ in 0..2 {
      let read = || Handle::current().block_on(timeout(BOUND, ours.read_u8()));
      assert_eq!(block_in_place(read).unwrap().unwrap_err().kind(), ErrorKind::Unsupported);
    }
    theirs.write_all(b"x").unwrap();
    assert_eq!(timeout(BOUND, ours.read_u8()).await.unwrap().unwrap(), b'x');
  });
}

#[test]
fn the_inner_runtimes_socket_works() {
  on_worker(async {
    let (ours, mut theirs) = pair();
    let read = || Handle::current().block_on(async {
      let mut ours = TcpStream::from_std(ours).unwrap();
      assert!(timeout(Duration::from_millis(20), ours.read_u8()).await.is_err());
      theirs.write_all(b"x").unwrap();
      timeout(BOUND, ours.read_u8()).await.unwrap().unwrap()
    });
    assert_eq!(block_in_place(read), b'x');
  });
}

#[test]
fn a_panic_of_the_closure_goes_on_in_the_caller() {
  let rt = MultiRuntime::new(1).unwrap();
  let run = || rt.block_on(async { block_in_place(|| panic!("mine")) });
  let panic = catch_unwind(AssertUnwindSafe(run)).unwrap_err();
  assert_eq!(panic.downcast_ref::<&str>(), Some(&"mine"));
  assert_eq!(rt.block_on(async { block_in_place(|| 5) }), 5);
  let on_worker = async { catch_unwind(|| block_in_place(|| panic!("mine"))).unwrap_err().downcast_ref::<&str>() == Some(&"mine") };
  assert!(rt.block_on(rt.handle().spawn(on_worker)).unwrap());
}

#[test]
fn a_runtime_of_one_thread_refuses_it() {
  let rt = lion::Runtime::new().unwrap();
  for in_task in [false, true] {
    let tries = async { *catch_unwind(|| block_in_place(|| ())).unwrap_err().downcast::<&str>().unwrap() };
    let message = rt.block_on(async { if in_task { lion::spawn(tries).await.unwrap() } else { tries.await } });
    assert!(message.contains("in a runtime of one thread"), "{message}");
  }
}

#[test]
fn outside_of_a_runtime_it_only_calls_the_closure() {
  let here = thread::current().id();
  assert_eq!(block_in_place(|| thread::current().id()), here);
  let _built = lion::Runtime::new().unwrap();
  assert_eq!(block_in_place(|| thread::current().id()), here);
}
