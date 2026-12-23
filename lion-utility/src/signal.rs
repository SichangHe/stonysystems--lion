//! Unix signals. The handler only notes the signal and writes to a socket; one thread reads
//! that and wakes the listeners of all runtimes.
#![cfg_attr(verus_keep_ghost, verus::trusted)]

use crate::net::waiters::Waiters;
use std::collections::HashMap;
use std::io::{Error, ErrorKind, Read, Result, Write};
use std::os::unix::net::UnixStream;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, LazyLock, Mutex, PoisonError};

/// Waits for Ctrl-C. The first call turns off for good that Ctrl-C ends the process.
pub async fn ctrl_c() -> Result<()> {
  unix::signal(unix::SignalKind::interrupt())?.recv().await;
  Ok(())
}

/// One kind of signal.
#[derive(Default)]
struct Source {
  /// Set by the handler, cleared by the thread.
  came: AtomicBool,
  /// How many times the thread found `came`.
  n_events: AtomicU64,
  listeners: Arc<Waiters>,
}

struct Signals {
  sources: Mutex<HashMap<i32, Arc<Source>>>,
  /// Written to by the handler.
  socket: Arc<UnixStream>,
}

/// Starts the thread.
static SIGNALS: LazyLock<Result<Signals>> = LazyLock::new(|| {
  let (socket, mut events) = UnixStream::pair()?;
  // The handler must not block. If the socket is full, the thread is about to look anyway.
  socket.set_nonblocking(true)?;
  let signals = Signals { sources: Mutex::default(), socket: Arc::new(socket) };
  std::thread::Builder::new().name("lion-signal".into()).spawn(move || {
    let Ok(signals) = SIGNALS.as_ref() else { return };
    loop {
      match events.read(&mut [0; 256]) {
        Err(e) if e.kind() == ErrorKind::Interrupted => {}
        Ok(n) if n > 0 => signals.pass_on(),
        _ => return,
      }
    }
  })?;
  Ok(signals)
});

impl Signals {
  fn pass_on(&self) {
    let sources: Vec<_> = {
      let sources = self.sources.lock().unwrap_or_else(PoisonError::into_inner);
      sources.iter().map(|(kind, source)| (*kind, source.clone())).collect()
    };
    for (kind, source) in sources {
      if source.came.swap(false, Ordering::AcqRel) {
        source.n_events.fetch_add(1, Ordering::AcqRel);
        source.listeners.wake_all();
        if kind == unix::SignalKind::child().as_raw_value() {
          crate::process::reap_orphans();
        }
      }
    }
  }

  fn source(&self, kind: i32) -> Result<Arc<Source>> {
    let mut sources = self.sources.lock().unwrap_or_else(PoisonError::into_inner);
    if let Some(source) = sources.get(&kind) {
      return Ok(source.clone());
    }
    if kind < 0 || signal_hook_registry::FORBIDDEN.contains(&kind) {
      return Err(Error::new(ErrorKind::Other, format!("Refusing to register signal {kind}")));
    }
    let source = Arc::new(Source::default());
    let (noted, socket) = (source.clone(), self.socket.clone());
    // SAFETY: an atomic store and a write to a non-blocking socket may be done in a handler.
    unsafe {
      signal_hook_registry::register(kind, move || {
        noted.came.store(true, Ordering::Release);
        let _ = (&*socket).write(&[1]);
      })?;
    }
    sources.insert(kind, source.clone());
    Ok(source)
  }
}

pub mod unix {
  use super::{Source, SIGNALS};
  use std::io::{Error, Result};
  use std::sync::atomic::{AtomicUsize, Ordering};
  use std::sync::Arc;
  use std::task::{Context, Poll};

  #[derive(Clone, Copy, Debug, Hash, PartialEq, Eq)]
  pub struct SignalKind(i32);

  macro_rules! kinds {
    ($($name:ident = $SIGNAL:ident),*) => {
      impl SignalKind {$(
        pub const fn $name() -> Self {
          SignalKind(libc::$SIGNAL)
        }
      )*}
    };
  }

  kinds!(
    alarm = SIGALRM, child = SIGCHLD, hangup = SIGHUP, interrupt = SIGINT, io = SIGIO, pipe = SIGPIPE,
    quit = SIGQUIT, terminate = SIGTERM, user_defined1 = SIGUSR1, user_defined2 = SIGUSR2,
    window_change = SIGWINCH
  );

  impl SignalKind {
    pub const fn from_raw(signal: i32) -> Self {
      SignalKind(signal)
    }

    pub const fn as_raw_value(&self) -> i32 {
      self.0
    }
  }

  /// Hears each signal that comes after it was made. Several that come fast may count as one.
  pub struct Signal {
    source: Arc<Source>,
    key: usize,
    n_seen: u64,
  }

  /// The first call for a kind turns off its default effect for good. Needs no runtime.
  pub fn signal(kind: SignalKind) -> Result<Signal> {
    static NEXT_KEY: AtomicUsize = AtomicUsize::new(0);
    let signals = SIGNALS.as_ref().map_err(|e| Error::new(e.kind(), e.to_string()))?;
    let source = signals.source(kind.0)?;
    let n_seen = source.n_events.load(Ordering::Acquire);
    Ok(Signal { source, key: NEXT_KEY.fetch_add(1, Ordering::Relaxed), n_seen })
  }

  impl Signal {
    /// Never `None`. Cancel safe.
    pub async fn recv(&mut self) -> Option<()> {
      std::future::poll_fn(|cx| self.poll_recv(cx)).await
    }

    pub fn poll_recv(&mut self, cx: &mut Context<'_>) -> Poll<Option<()>> {
      // Before the look: a signal that comes after it wakes this.
      self.source.listeners.add(self.key, cx.waker().clone());
      let n_events = self.source.n_events.load(Ordering::Acquire);
      if n_events == self.n_seen {
        return Poll::Pending;
      }
      self.n_seen = n_events;
      self.source.listeners.remove(self.key);
      Poll::Ready(Some(()))
    }
  }

  impl Drop for Signal {
    fn drop(&mut self) {
      self.source.listeners.remove(self.key);
    }
  }

  impl std::fmt::Debug for Signal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
      f.debug_struct("Signal").finish_non_exhaustive()
    }
  }
}
