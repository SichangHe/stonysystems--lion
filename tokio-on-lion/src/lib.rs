//! Lion under Tokio's name. It has only what static-web-server 2.38.0 and its dependencies need; the rest does not compile.
//! See `README.md`.

pub mod fs;
pub mod net;
pub mod runtime;

pub use lion::spawn;
pub use real::{pin, try_join};
pub use tokio_macros::{main, test};

/// These need no runtime. `AsyncFd` and the like are left out, as they need Tokio's.
pub mod io {
  pub use real::io::{
    AsyncBufRead, AsyncBufReadExt, AsyncRead, AsyncReadExt, AsyncSeek, AsyncSeekExt, AsyncWrite, AsyncWriteExt, Error,
    ErrorKind, ReadBuf, Result,
  };
}

pub mod sync {
  pub use lion::sync::{
    futures, mpsc, oneshot, watch, AcquireError, Mutex, MutexGuard, Notify, OwnedSemaphorePermit, Semaphore,
    SemaphorePermit, TryAcquireError,
  };
}

pub mod task {
  pub use lion::spawn;
  pub use lion::task::{spawn_blocking, yield_now, JoinError, JoinHandle};
}

pub mod time {
  pub use lion::time::{interval, sleep, sleep_until, timeout, Duration, Instant, Interval, Sleep, Timeout};
}

/// Does not compile if the real Tokio has a runtime: then `runtime` could mean two modules.
mod real_tokio_has_no_runtime {
  mod mine {
    pub mod runtime {
      pub struct Absent;
    }
  }
  #[allow(unused_imports)]
  use mine::*;
  #[allow(unused_imports)]
  use real::*;
  const _: runtime::Absent = runtime::Absent;
}
