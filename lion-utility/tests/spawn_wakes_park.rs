// A task spawned after `pop_injection` ran must keep the executor from sleeping in that tick.

use lion_executor::{spawn, RuntimeBuilder};
use lion_utility::sync::oneshot;
use lion_utility::yield_now;
use std::time::{Duration, Instant};

#[test]
fn spawn_after_a_wake_from_another_thread_does_not_wait_for_the_park() {
  let rt = RuntimeBuilder::new().event_interval(1).build().unwrap();
  rt.block_on(async {
    spawn(async {
      let mut times = Vec::new();
      for _ in 0..5 {
        // This wake ends a park and leaves the interrupt flag set.
        let (tx, rx) = oneshot::channel::<()>();
        let t = std::thread::spawn(move || {
          std::thread::sleep(Duration::from_millis(10));
          let _ = tx.send(());
        });
        rx.await.ok();
        t.join().unwrap();
        yield_now().await;
        let start = Instant::now();
        spawn(async {}).await.unwrap();
        times.push(start.elapsed());
      }
      assert!(times.iter().all(|t| *t < Duration::from_millis(50)), "{times:?}");
    })
    .await
    .unwrap();
  });
}
