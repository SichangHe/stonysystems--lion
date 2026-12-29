//! The last bytes and the end of a stream may come together, so that one event tells of both. A reader must get both.

use lion::io::AsyncReadExt;
use lion::net::TcpStream;
use std::io::Write;
use std::sync::mpsc;
use std::time::Duration;

#[test]
fn last_bytes_and_end_in_one_event() {
  let (tell, told) = mpsc::channel();
  // On a thread of its own, so that a reader that waits for ever fails the test.
  std::thread::spawn(move || {
    let runtime = lion::Runtime::new().unwrap();
    let read = runtime.block_on(async {
      let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
      let mut stream = TcpStream::connect(listener.local_addr().unwrap()).await.unwrap();
      let (mut peer, _) = listener.accept().unwrap();
      let reader = lion::spawn(async move {
        let mut all = Vec::new();
        stream.read_to_end(&mut all).await.unwrap();
        all
      });
      // The reader waits by now.
      lion::time::sleep(Duration::from_millis(50)).await;
      // This thread also polls the OS, so it sees neither of these before the other.
      peer.write_all(b"last").unwrap();
      drop(peer);
      reader.await.unwrap()
    });
    tell.send(read).unwrap();
  });
  let read = told.recv_timeout(Duration::from_secs(10)).expect("the reader never saw the end");
  assert_eq!(read, b"last");
}
