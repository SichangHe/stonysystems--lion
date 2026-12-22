mod vec_deque;
mod mpsc_queue;

pub use vec_deque::VecDeque;
pub use mpsc_queue::{mpsc_queue, MpscSender, MpscReceiver};
