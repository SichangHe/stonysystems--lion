// Trusted glue: yield_now — cooperatively defer the current task once. Plain Rust
// over the executor's defer mechanism; verus::trusted under Verus.
#![cfg_attr(verus_keep_ghost, verus::trusted)]

mod join_set;
mod local_set;

pub use join_set::JoinSet;
pub use local_set::{spawn_local, LocalEnterGuard, LocalSet};
use lion_executor::tls;
use std::future::Future;
use std::pin::Pin;
use std::task::{Context, Poll};

pub async fn yield_now() {
  YieldNow { yielded: false }.await
}

struct YieldNow {
  yielded: bool,
}

impl Future for YieldNow {
  type Output = ();

  fn poll(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<()> {
    if self.yielded {
      Poll::Ready(())
    } else {
      self.yielded = true;
      tls::defer(cx);
      Poll::Pending
    }
  }
}
