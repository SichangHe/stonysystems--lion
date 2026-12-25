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
// The end-to-end theorem over executor, reactor and tasks (module `composed`) is not here: it comes back in the
// branch plain_task_flags_and_theorem_for_many_workers, for any number of workers.
