//! Tokio's channels and locks. They need nothing of a runtime, but for 2 things that Tokio does only with its own:
//! a blocking call in a task panics, and `send_timeout` needs a timer. So the types that have such a method are thin ones around
//! Tokio's, with these methods written for Lion.
//!
//! A library that wants Tokio's own type, as `ReceiverStream` of `tokio-stream` does, does not take the thin one. For the ends of
//! channels, `Semaphore` and `Notify`, `into()` gives Tokio's, and takes it back. Tokio's then does the 2 things as Tokio does.
#![cfg_attr(verus_keep_ghost, verus::trusted)]

/// Methods that only call Tokio's of the same name.
macro_rules! pass {
  () => {};
  (fn $name:ident(&self $(, $arg:ident: $A:ty)*) $(-> $R:ty)?; $($rest:tt)*) => {
    pub fn $name(&self $(, $arg: $A)*) $(-> $R)? { self.0.$name($($arg),*) }
    pass! { $($rest)* }
  };
  (fn $name:ident(&mut self $(, $arg:ident: $A:ty)*) $(-> $R:ty)?; $($rest:tt)*) => {
    pub fn $name(&mut self $(, $arg: $A)*) $(-> $R)? { self.0.$name($($arg),*) }
    pass! { $($rest)* }
  };
  (async fn $name:ident(&self $(, $arg:ident: $A:ty)*) $(-> $R:ty)?; $($rest:tt)*) => {
    pub async fn $name(&self $(, $arg: $A)*) $(-> $R)? { self.0.$name($($arg),*).await }
    pass! { $($rest)* }
  };
  (async fn $name:ident(&mut self $(, $arg:ident: $A:ty)*) $(-> $R:ty)?; $($rest:tt)*) => {
    pub async fn $name(&mut self $(, $arg: $A)*) $(-> $R)? { self.0.$name($($arg),*).await }
    pass! { $($rest)* }
  };
}

/// For the `*_owned` methods: the same `Arc`, but of Tokio's type. Only for a type that is `repr(transparent)` around it.
macro_rules! arc_of_tokios {
  ($Tokios:ty) => {
    fn tokios(self: std::sync::Arc<Self>) -> std::sync::Arc<$Tokios> {
      // SAFETY: both types have the same size, alignment and content, as `Self` is `repr(transparent)` around the other.
      unsafe { std::sync::Arc::from_raw(std::sync::Arc::into_raw(self) as *const $Tokios) }
    }
  };
}

/// The traits of a guard, which has Tokio's in the field `guard`.
macro_rules! reaches_the_data {
  ([$($generics:tt)*] $Guard:ty, $Data:ident) => {
    impl<$($generics)*> std::ops::Deref for $Guard {
      type Target = $Data;

      fn deref(&self) -> &$Data {
        &self.guard
      }
    }

    impl<$($generics)*> std::fmt::Debug for $Guard where $Data: std::fmt::Debug {
      fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.guard.fmt(f)
      }
    }

    impl<$($generics)*> std::fmt::Display for $Guard where $Data: std::fmt::Display {
      fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.guard.fmt(f)
      }
    }
  };
}

macro_rules! changes_the_data {
  ([$($generics:tt)*] $Guard:ty) => {
    impl<$($generics)*> std::ops::DerefMut for $Guard {
      fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.guard
      }
    }
  };
}

macro_rules! converts {
  ($tokio:ident: $($Type:ident $(<$T:ident>)?),*) => {$(
    impl$(<$T>)? From<$tokio::$Type$(<$T>)?> for $Type$(<$T>)? {
      fn from(tokios: $tokio::$Type$(<$T>)?) -> Self {
        $Type(tokios)
      }
    }

    impl$(<$T>)? From<$Type$(<$T>)?> for $tokio::$Type$(<$T>)? {
      fn from(thin: $Type$(<$T>)?) -> Self {
        thin.0
      }
    }
  )*};
}

/// Tokio's asks `T: Debug` of some.
macro_rules! debug_any {
  ($($Type:ident)*) => {$(
    impl<T> std::fmt::Debug for $Type<T> {
      fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct(stringify!($Type)).finish_non_exhaustive()
      }
    }
  )*};
}

pub mod broadcast;
pub mod mpsc;
pub mod mutex;
pub mod notify;
pub mod oneshot;
mod rwlock;
pub mod semaphore;
pub mod watch;

pub use mutex::{Mutex, MutexGuard, OwnedMutexGuard};
pub use notify::Notify;
pub use rwlock::{OwnedRwLockMappedWriteGuard, OwnedRwLockReadGuard, OwnedRwLockWriteGuard, RwLock};
pub use semaphore::{OwnedSemaphorePermit, Semaphore, SemaphorePermit};
pub use tokio::sync::*;

/// For the `blocking_*` functions: waits on this thread, which must not be polling a task.
#[track_caller]
fn block_on<F: std::future::Future>(future: F) -> F::Output {
  struct Thread(std::thread::Thread);

  impl std::task::Wake for Thread {
    fn wake(self: std::sync::Arc<Self>) {
      self.0.unpark();
    }
  }

  assert!(
    lion_executor::tls::may_block(),
    "Cannot block the current thread from within a runtime: it must drive the other tasks"
  );
  let waker = std::sync::Arc::new(Thread(std::thread::current())).into();
  let mut cx = std::task::Context::from_waker(&waker);
  let mut future = std::pin::pin!(future);
  loop {
    if let std::task::Poll::Ready(output) = future.as_mut().poll(&mut cx) {
      return output;
    }
    std::thread::park();
  }
}
