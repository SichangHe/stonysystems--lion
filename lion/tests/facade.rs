//! What only the `lion` crate has, used as programs written for Tokio use it.

use lion::runtime::{Builder, Handle, Runtime};
use lion::task::{block_in_place, JoinSet};
use std::rc::Rc;
use std::time::Duration;

const SHORT: Duration = Duration::from_millis(5);

fn runtimes() -> [Runtime; 2] {
  [
    Builder::new_current_thread().enable_all().build().unwrap(),
    Builder::new_multi_thread().worker_threads(3).enable_all().build().unwrap(),
  ]
}

#[test]
fn a_runtime_spawns_and_enters() {
  for rt in runtimes() {
    let task = rt.spawn(async { lion::time::sleep(SHORT).await; lion::task::id() });
    let id = task.id();
    assert_eq!(rt.block_on(task).unwrap(), id);
    let _guard = rt.enter();
    let blocking = lion::task::spawn_blocking(|| Handle::current().spawn(async { 3 }));
    assert_eq!(rt.block_on(async { blocking.await.unwrap().await.unwrap() }), 3);
  }
}

/// Closures need not be `Send`, and the runtime goes on afterwards.
#[test]
fn block_in_place_can_block_on() {
  for rt in runtimes() {
    rt.block_on(async {
      let mut set = JoinSet::new();
      for i in 0..4 {
        set.spawn(async move {
          let n = {
            let n = Rc::new(i);
            block_in_place(|| Handle::current().block_on(async { lion::time::sleep(SHORT).await; *n }))
          };
          lion::time::sleep(SHORT).await;
          n
        });
      }
      assert_eq!(set.join_all().await.into_iter().sum::<i32>(), 6);
    });
  }
}

async fn spawn_and_sleep() {
  let task = lion::spawn(async { lion::time::sleep(SHORT).await; 1 });
  assert_eq!(task.await.unwrap(), 1);
}

#[lion::test]
async fn a_test_runs_on_one_thread() {
  spawn_and_sleep().await;
}

#[lion::test(flavor = "multi_thread", worker_threads = 3)]
async fn a_test_runs_on_many_threads() {
  spawn_and_sleep().await;
}

#[lion::test(name = "named")]
async fn a_macro_names_the_runtime() {
  assert_eq!(lion::runtime::Handle::current().name(), Some("named"));
}
