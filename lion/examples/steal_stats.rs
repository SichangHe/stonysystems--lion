//! Shows the lines of the feature `steal-stats`: `LION_STEAL_LIMIT=16 cargo run --release --features steal-stats --example steal_stats`.

use lion::runtime::MultiRuntime;

fn main() {
  let rt = MultiRuntime::new(4).unwrap();
  rt.block_on(rt.handle().spawn(async {
    for _ in 0..200 {
      let all: Vec<_> = (0..1000).map(|_| lion::spawn(async { for _ in 0..5 { lion::task::yield_now().await } })).collect();
      for task in all { task.await.unwrap(); }
    }
  })).unwrap();
}
