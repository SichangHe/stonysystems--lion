use lion::sync::oneshot;
use lion_liveness::in_time::program::*;
use lion_liveness::utilities::spec::events::*;
use std::future::Future;
use vstd::future::{FutureAdditionalSpecFns, FutureSpec};
use vstd::prelude::*;

// THE LAYER OF LION. Trusted: Verus does not look into the bodies here.
//
// It gives each task a ghost token for its log. Only the operations here write into it, and each writes what it really did.

verus! {

/// The log of one task, as the task sees it: only its entries, not when its polls begin and end.
#[verifier::external_body]
pub tracked struct TaskLog {}

impl TaskLog {
  pub uninterp spec fn entries(self) -> Seq<UtilityEvent>;

  /// What the task promised when it was made. Never changes.
  pub uninterp spec fn promise(self) -> Promise;

  /// Tells the log of this task from all others.
  pub uninterp spec fn id(self) -> int;

  pub open spec fn grows_to(self, new: TaskLog, more: Seq<UtilityEvent>) -> bool {
    new.entries() == self.entries() + more && new.promise() == self.promise() && new.id() == self.id()
  }

  /// The program or a library adds an event of its own.
  #[verifier::external_body]
  pub proof fn add(tracked &mut self, event: NonRuntimeEvent)
    ensures
      old(self).grows_to(*final(self), seq![UtilityEvent::NonRuntime(event)]),
  {
  }
}

/// The right to spawn 1 task with this log.
#[verifier::external_body]
pub tracked struct NotSpawned {}

impl NotSpawned {
  pub uninterp spec fn id(self) -> int;
}

#[verifier::external_body]
pub fn new_task(promise: Ghost<Promise>) -> (r: (Tracked<TaskLog>, Tracked<NotSpawned>))
  ensures
    r.0@.entries().len() == 0 && r.0@.promise() == promise@ && r.0@.id() == r.1@.id(),
{
  (Tracked::assume_new(), Tracked::assume_new())
}

#[verifier::external_body]
pub struct Handle(pub lion::JoinHandle<()>);

/// Verus checks here: if the future ends, the entries of the log that it gives back are as promised.
///
/// NOT CHECKED: that the task used only this log. It could make a second one with another promise, or lend its log to another task.
#[verifier::external_body]
pub fn spawn<F: Future<Output = Tracked<TaskLog>> + Send + 'static>(task: F, right: Tracked<NotSpawned>) -> Handle
  requires
    task.obeys_future_laws(),
    task.awaited() ==> task@@.id() == right@.id() && (task@@.promise().at_finish)(task@@.entries()),
{
  Handle(lion::spawn(async move { task.await; }))
}

#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
pub struct Sender<T>(oneshot::Sender<T>);

#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
pub struct Receiver<T>(oneshot::Receiver<T>);

impl<T> Sender<T> {
  pub uninterp spec fn channel(self) -> UID;

  /// Never waits.
  #[verifier::external_body]
  pub fn send(self, value: T, Tracked(log): Tracked<&mut TaskLog>)
    ensures
      exists |e: UtilityEvent| settles(e, self.channel()) && old(log).grows_to(*final(log), seq![e]),
  {
    let _ = self.0.send(value);
  }
}

impl<T> Receiver<T> {
  pub uninterp spec fn channel(self) -> UID;

  /// Verus checks here that the task may wait for this channel. `None` if the sender went without sending.
  #[verifier::external_body]
  pub async fn receive(self, Tracked(log): Tracked<&mut TaskLog>) -> (r: Option<T>)
    requires
      old(log).promise().may_wait_for.contains(self.channel()),
    ensures
      old(log).grows_to(*final(log), if r is Some { seq![received(self.channel())] } else { seq![] }),
  {
    self.0.await.ok()
  }
}

#[verifier::external_body]
pub fn channel<T>() -> (r: (Sender<T>, Receiver<T>))
  ensures
    r.0.channel() == r.1.channel(),
{
  let (sender, receiver) = oneshot::channel();
  (Sender(sender), Receiver(receiver))
}

}
