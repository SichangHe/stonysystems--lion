//! The end-to-end theorem for a runtime with any number of workers, without stealing: `spec::theorem`.
//! Proven in `proof::every_task_finishes`, from the logs and the assumptions that the statement names. The example runs in `proof`
//! show that the assumptions fit together.
pub mod spec;
pub mod proof;
