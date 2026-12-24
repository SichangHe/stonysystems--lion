//! Lion used in a destructor. A second panic there would end the whole process.

use lion::sync::mpsc;
use lion::task::block_in_place;
use lion::{spawn, Runtime};
use std::panic::{catch_unwind, AssertUnwindSafe};

#[test]
fn a_refused_future_may_make_a_runtime() {
  struct MakesRuntime(std::sync::mpsc::Sender<u8>);
  impl Drop for MakesRuntime {
    fn drop(&mut self) {
      let n = Runtime::new().unwrap().block_on(async { spawn(async { 7 }).await.unwrap() });
      self.0.send(n).unwrap();
    }
  }
  let (dropped, is_dropped) = std::sync::mpsc::channel();
  let guard = MakesRuntime(dropped);
  let panic = catch_unwind(AssertUnwindSafe(|| spawn(async move { drop(guard) }))).err().unwrap();
  assert_eq!(panic.downcast_ref(), Some(&"lion::spawn() called outside Lion runtime context"));
  assert_eq!(is_dropped.try_recv(), Ok(7));
}

/// So does the refused one, and the panic of that comes first.
#[test]
fn a_refused_future_may_spawn() {
  struct Spawns;
  impl Drop for Spawns {
    fn drop(&mut self) {
      spawn(async {});
    }
  }
  let guard = Spawns;
  assert!(catch_unwind(AssertUnwindSafe(|| spawn(async move { drop(guard) }))).is_err());
}

#[test]
fn values_that_panic_when_the_receiver_goes() {
  struct Panics;
  impl Drop for Panics {
    fn drop(&mut self) {
      panic!("a value");
    }
  }
  let (tx, rx) = mpsc::unbounded_channel();
  for _ in 0..2 {
    assert!(tx.send(Panics).is_ok());
  }
  let panic = catch_unwind(AssertUnwindSafe(|| drop(rx))).unwrap_err();
  assert_eq!(panic.downcast_ref(), Some(&"a value"));
}

#[test]
fn block_in_place_while_the_thread_ends() {
  struct Blocks;
  impl Drop for Blocks {
    fn drop(&mut self) {
      assert_eq!(block_in_place(|| 7), 7);
    }
  }
  thread_local!(static BLOCKS: Blocks = const { Blocks });
  let thread = std::thread::spawn(|| {
    BLOCKS.with(|_| ());
    // What this keeps in thread-local memory is destroyed before `BLOCKS`, or after it: that depends on the system.
    block_in_place(|| ());
  });
  thread.join().unwrap();
}
