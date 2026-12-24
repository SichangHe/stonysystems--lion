// Plain-build lint allowances: imports/variables flagged unused here are used
// by ghost/proof code that plain `cargo build` (no Verus cfg) cannot see.
#![allow(unused_imports)]
#![allow(unused_variables)]
#![allow(unused_parens)]
#![allow(dead_code)]

pub mod framework;
pub mod utilities;
pub mod executor;
pub mod reactor;
// TODO(several workers): the end-to-end theorem over executor, reactor and tasks. The files are those of
// before the global queue. The version for one worker is on branch one-worker-theorem.
// pub mod composed;
