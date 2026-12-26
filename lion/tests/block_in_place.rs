//! Sockets in an inner `block_on` while the worker waits for it.

use lion::io::{AsyncReadExt, ErrorKind};
use lion::net::TcpStream;
use lion::runtime::Handle;
use lion::task::block_in_place;
use lion::time::{timeout, Duration};
use std::io::Write;

const BOUND: Duration = Duration::from_secs(5);

fn pair() -> (std::net::TcpStream, std::net::TcpStream) {
  let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
  let ours = std::net::TcpStream::connect(listener.local_addr().unwrap()).unwrap();
  (ours, listener.accept().unwrap().0)
}

/// Nothing could wake it: a wait here would never end.
#[test]
fn a_wait_for_the_outer_runtimes_socket_is_an_error() {
  lion::Runtime::new().unwrap().block_on(async {
    let (ours, mut theirs) = pair();
    let mut ours = TcpStream::from_std(ours).unwrap();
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
  lion::Runtime::new().unwrap().block_on(async {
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
  let rt = lion::Runtime::new().unwrap();
  let run = || rt.block_on(async { block_in_place(|| panic!("mine")) });
  let panic = std::panic::catch_unwind(std::panic::AssertUnwindSafe(run)).unwrap_err();
  assert_eq!(panic.downcast_ref::<&str>(), Some(&"mine"));
  assert_eq!(rt.block_on(async { block_in_place(|| 5) }), 5);
}
