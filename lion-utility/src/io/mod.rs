pub(crate) mod blocking;
mod stdio;

pub use stdio::{stderr, stdin, stdout, Stderr, Stdin, Stdout};
