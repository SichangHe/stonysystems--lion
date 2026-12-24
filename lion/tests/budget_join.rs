//! A known hang that the budget of a turn causes, and what helps against it. Tokio has it, too.
//!
//! A task joins two parts. The first receives until it is told to stop; the second sleeps and then says stop. Another task fills the
//! channel again each turn. So the first part, which `futures::join!` always polls first, uses up each turn, and the second is refused.

use futures_util::future::join;
use lion::runtime::Runtime;
use lion::spawn;
use lion::sync::mpsc;
use lion::task::unconstrained;
use lion::time::{sleep, timeout, Duration};
use std::cell::Cell;

/// As many as the units of a turn. With half of them, there is no hang.
const N_PLACES: usize = 1024;

/// Whether what `$run` makes of the two parts ends. If it does not, `timeout` drops it: each of its turns ends, so nothing spins on.
macro_rules! ends {
  ($n_places:expr, $limit:expr, |$receives:ident, $stops:ident| $run:expr) => {
    Runtime::new().unwrap().block_on(async {
      let (tx, mut rx) = mpsc::channel($n_places);
      spawn(async move { while tx.send(1).await.is_ok() {} });
      let stop = Cell::new(false);
      let $receives = async {
        while !stop.get() {
          rx.recv().await.unwrap();
        }
      };
      let $stops = async {
        sleep(Duration::from_millis(10)).await;
        stop.set(true);
      };
      timeout($limit, $run).await.is_ok()
    })
  };
}

/// Far more than it takes, also on a busy machine.
const LONG: Duration = Duration::from_secs(60);

/// If this fails, the hang is gone: then correct the docs of `coop.rs` and `TCB_and_limitations.md`.
#[test]
fn known_hang_of_a_join_in_a_fixed_order() {
  let limit = Duration::from_millis(if cfg!(miri) { 3000 } else { 300 });
  assert!(!ends!(N_PLACES, limit, |receives, stops| join(receives, stops)));
}

#[test]
fn fewer_places_than_units() {
  assert!(ends!(N_PLACES / 2, LONG, |receives, stops| join(receives, stops)));
}

#[test]
fn the_other_part_first() {
  assert!(ends!(N_PLACES, LONG, |receives, stops| join(stops, receives)));
}

#[test]
fn a_join_that_changes_the_order() {
  assert!(ends!(N_PLACES, LONG, |receives, stops| async { tokio::join!(receives, stops) }));
}

#[test]
fn unconstrained_around_the_join() {
  assert!(ends!(N_PLACES, LONG, |receives, stops| unconstrained(join(receives, stops))));
}

/// It uses no unit, so all are left for the other part. It waits once the channel is empty.
#[test]
fn unconstrained_around_the_busy_part() {
  assert!(ends!(N_PLACES, LONG, |receives, stops| join(unconstrained(receives), stops)));
}

/// It is not refused.
#[test]
fn unconstrained_around_the_part_that_stops() {
  assert!(ends!(N_PLACES, LONG, |receives, stops| join(receives, unconstrained(stops))));
}
