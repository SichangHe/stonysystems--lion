//! Sockets, timers and files. Plain Rust: nothing is proven here, `tests` tests it.

pub mod time;
pub mod net;
pub mod fs;
pub mod sync;
pub mod task;
pub use task::yield_now;
