// Trusted glue: yield_now — cooperatively defer the current task once. Plain Rust
// over the executor's defer mechanism; verus::trusted under Verus.
#![cfg_attr(verus_keep_ghost, verus::trusted)]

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
      // The caller's waker: it may be of a part of the task, as in `FuturesUnordered`.
      cx.waker().wake_by_ref();
      Poll::Pending
    }
  }
}
