//! Which threads `runtime::Builder` starts, and where the tasks of `handle` run.

use lion::runtime::{Builder, RuntimeInstance};
use std::sync::mpsc;
use std::thread;
use std::time::Duration;

#[test]
fn worker_threads_does_not_make_one_thread_several() {
  let rt = Builder::new_current_thread().worker_threads(3).build().unwrap();
  assert!(matches!(rt, RuntimeInstance::Single(_)));
  let here = thread::current().id();
  assert_eq!(rt.block_on(async { rt.handle().spawn(async { thread::current().id() }).await.unwrap() }), here);
}

#[test]
fn a_handle_of_several_threads_needs_no_block_on() {
  let rt = Builder::new_multi_thread().worker_threads(1).build().unwrap();
  let (tx, rx) = mpsc::channel();
  drop(rt.handle().spawn(async move { tx.send(thread::current().id()).unwrap() }));
  let worker = rx.recv_timeout(Duration::from_secs(5)).unwrap();
  assert_ne!(worker, thread::current().id());
}
