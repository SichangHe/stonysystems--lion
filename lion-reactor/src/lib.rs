// Plain-build lint allowances: imports/variables flagged unused here are used
// by ghost/proof code that plain `cargo build` (no Verus cfg) cannot see.
#![allow(unused_imports)]
#![allow(unused_variables)]
#![allow(unused_parens)]
#![allow(dead_code)]

pub mod spec;
pub mod types;
pub mod clock;
pub mod collections;
pub mod resource_slab;
pub mod reactor;
pub mod handle;
pub mod io_driver;
pub mod io_resource;
pub mod lock;
pub mod framework;
pub mod invariants;
pub mod proof;
pub mod alloc_verified;

pub use handle::{ReactorHandle, Registration, ReturnedTimers};
pub use io_driver::Group;
pub use io_resource::{IoResource, Kept, Seen};
pub use lion_timer_wheel::Timer;
pub use reactor::{Reactor, ReactorGuard};
pub use types::{
  Duration, FdSource, Instant, Interest, InterruptHandle, IoError, IoResult, OsSource, ResourceId,
  Source, Waker,
};
