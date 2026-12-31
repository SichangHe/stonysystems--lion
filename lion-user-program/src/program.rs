use crate::{cache, layer::*};
use lion_liveness::in_time::program::*;
use lion_liveness::utilities::spec::events::*;
use vstd::prelude::*;

// THE PROGRAM OF THE USER. Task 1 computes an answer and sends it. Task 2 waits for it.

verus! {

pub enum Event {
  Computed { input: u64, answer: u64 },
}

pub open spec fn written(e: Event) -> NonRuntimeEvent {
  NonRuntimeEvent {
    path: "lion_user_program::program::Event"@,
    fields: match e { Event::Computed { input, answer } => map![0nat => 0int, 1nat => input as int, 2nat => answer as int] },
  }
}

/// Task 1 waits for nothing. Once finished, it has the right answer and has sent it.
pub open spec fn promise_1(input: u64, c: UID) -> Promise {
  Promise {
    may_wait_for: Set::empty(),
    at_finish: |entries: Seq<UtilityEvent>| {
      &&& has_settled(entries, c)
      &&& has_right_answer(entries, input)
    },
  }
}

pub open spec fn has_right_answer(entries: Seq<UtilityEvent>, input: u64) -> bool {
  exists |k: int, answer: u64| 0 <= k < entries.len() && answer == 2 * input
    && #[trigger] entries[k] == UtilityEvent::NonRuntime(#[trigger] written(Event::Computed { input, answer }))
}

/// Task 2 waits only for the channel.
pub open spec fn promise_2(c: UID) -> Promise {
  Promise { may_wait_for: set![c], at_finish: |entries: Seq<UtilityEvent>| true }
}

async fn task_1(input: u64, sender: Sender<u64>, Tracked(log): Tracked<TaskLog>) -> (r: Tracked<TaskLog>)
  requires
    input <= 1000,
    log.promise() == promise_1(input, sender.channel()),
  ensures
    r@.id() == log.id() && r@.promise() == log.promise(),
    (r@.promise().at_finish)(r@.entries()),
{
  let tracked mut log = log;
  let _ = cache::look_up(input, Tracked(&mut log));
  let mut answer = 0u64;
  for i in 0..input
    invariant
      answer == 2 * i,
      input <= 1000,
  {
    answer = answer + 2;
  }
  proof { log.add(written(Event::Computed { input, answer })); }
  let ghost k = log.entries().len() - 1;
  let ghost before = log.entries();
  sender.send(answer, Tracked(&mut log));
  proof {
    let l = log.entries();
    assert(l[k] == before[k]);
    assert(l[k] == UtilityEvent::NonRuntime(written(Event::Computed { input, answer })));
    assert(settles(l[k + 1], sender.channel()));
    assert(has_right_answer(l, input));
  }
  Tracked(log)
}

async fn task_2(receiver: Receiver<u64>, Tracked(log): Tracked<TaskLog>) -> (r: Tracked<TaskLog>)
  requires
    log.promise() == promise_2(receiver.channel()),
  ensures
    r@.id() == log.id() && r@.promise() == log.promise(),
{
  let tracked mut log = log;
  let answer = receiver.receive(Tracked(&mut log)).await;
  show(answer);
  Tracked(log)
}

#[verifier::external_body]
fn show(answer: Option<u64>) {
  println!("{answer:?}");
}

pub fn start(input: u64) -> (Handle, Handle)
  requires
    input <= 1000,
{
  let (sender, receiver) = channel();
  let ghost c = sender.channel();
  let (log_1, right_1) = new_task(Ghost(promise_1(input, c)));
  let (log_2, right_2) = new_task(Ghost(promise_2(c)));
  let second = spawn(task_2(receiver, log_2), right_2);
  let first = spawn(task_1(input, sender, log_1), right_1);
  (first, second)
}

}
