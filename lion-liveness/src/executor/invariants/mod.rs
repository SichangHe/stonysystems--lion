pub mod tick_polls_if_runnable;
pub mod tick_has_park;
pub mod tick_has_all_turns;
pub mod fifo_task_selection;
pub mod valid_task_polling;

// The rules together, as `Executor::tick` keeps them.
#[allow(unused_imports)]
pub use lion_executor_spec::progress::{executor_action_safety_inv, executor_inv, executor_local_liveness_inv};
