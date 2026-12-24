//! Lion used in a destructor. A second panic there would end the whole process.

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
