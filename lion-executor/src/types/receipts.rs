//! The logs of thief and victim tell of the same steals.
//!
//! A steal writes `StolenBy` to the victim's log and later `StolenFrom` to the thief's, each under another lock. The first step also
//! gives out a `Receipt`, which exists once. The thief can write its entry only with that in hand, and it stays with the entry for ever (`LogHeld`). So
//! at any time, each `StolenFrom` belongs to one `StolenBy` in the log of the worker that it names, with the same tasks in the same order and
//! the right thief, and no two share one: `each_theft_is_logged_twice`.

use lion_executor_spec::events::QueueEvent;
use vstd::invariant::InvariantPredicate;
use vstd::prelude::*;
use vstd::tokens::{InstanceId, KeyValueToken, UniqueKeyValueToken, ValueToken};
use super::ids::RuntimeName;
use super::queue_state::QueueSm;
use super::waker::CtxIds;
use super::{TID, WorkerId};

verus! {

/// Whose log it is.
pub ghost struct LogKey {
  pub sm: InstanceId,
  pub worker: WorkerId,
  /// `CtxIds::tasks`: the same for all workers of a runtime.
  pub tasks: InstanceId,
}

impl CtxIds {
  pub open spec fn log_key(self) -> LogKey {
    LogKey { sm: self.queue.sm, worker: self.worker, tasks: self.tasks }
  }
}

/// That a thief took these tasks. The victim's log says so, too. Exists once per steal.
pub tracked struct Receipt {
  tracked sm: QueueSm::Instance,
  tracked token: QueueSm::given,
  /// Says that `sm` is the victim's.
  tracked name: RuntimeName,
  ghost victim: WorkerId,
}

impl Receipt {
  #[verifier::type_invariant]
  spec fn wf(self) -> bool {
    &&& self.token.instance_id() == self.sm.id()
    &&& self.name@.of(self.victim) matches Some(k) && k.queue.sm == self.sm.id()
    &&& self.name@.tasks == self.name.id()
  }

  /// All tasks, in order.
  pub closed spec fn ids(self) -> Seq<TID> {
    self.token.value().0
  }

  pub closed spec fn thief(self) -> WorkerId {
    self.token.value().1
  }

  pub closed spec fn victim(self) -> WorkerId {
    self.victim
  }

  /// The place of the steal in the victim's log.
  pub closed spec fn at(self) -> nat {
    self.token.key()
  }

  /// `RuntimeIds::tasks` of the runtime.
  pub closed spec fn runtime(self) -> InstanceId {
    self.name.id()
  }

  pub(super) proof fn new(tracked sm: QueueSm::Instance, tracked token: QueueSm::given, tracked name: RuntimeName, victim: WorkerId)
    -> (tracked r: Self)
    requires
      token.instance_id() == sm.id(),
      name@.of(victim) matches Some(k) && k.queue.sm == sm.id(),
      name@.tasks == name.id(),
    ensures
      r.ids() == token.value().0 && r.thief() == token.value().1 && r.victim() == victim && r.runtime() == name.id(),
  {
    Receipt { sm, token, name, victim }
  }

  /// It is for this entry of the log `k`.
  pub open spec fn is_for(self, k: LogKey, e: QueueEvent) -> bool {
    &&& e matches QueueEvent::StolenFrom { first, rest, victim }
      && self.ids() == seq![first] + rest && self.victim() == victim
    &&& self.thief() == k.worker && self.runtime() == k.tasks
  }
}

/// The log of a queue, with a receipt for each `StolenFrom` in it, by its place.
pub tracked struct LogHeld {
  pub tracked log: QueueSm::log,
  pub tracked receipts: Map<int, Receipt>,
}

pub struct QueueLogInv;

impl InvariantPredicate<LogKey, LogHeld> for QueueLogInv {
  open spec fn inv(k: LogKey, v: LogHeld) -> bool {
    let log = v.log.value();
    &&& v.log.instance_id() == k.sm
    &&& forall |p: int| 0 <= p < log.len() && #[trigger] log[p] is StolenFrom ==>
          v.receipts.contains_key(p) && v.receipts[p].is_for(k, log[p])
  }
}

/// Entry p of the thief's log is a `StolenFrom` that names this victim. Then entry i of the victim's log is the `StolenBy` of the same
/// steal, and no other `StolenFrom` belongs to it. This needs only what the two invariants say, which holds at any time.
pub proof fn each_theft_is_logged_twice(
  kt: LogKey, tracked thief: &mut LogHeld, kv: CtxIds, tracked victim: &LogHeld, tracked name: &RuntimeName, p: int,
) -> (i: int)
  requires
    QueueLogInv::inv(kt, *old(thief)) && QueueLogInv::inv(kv.log_key(), *victim),
    // Two workers of one runtime.
    name.id() == kt.tasks && name@.of(kv.worker) == Some(kv),
    0 <= p < old(thief).log.value().len(),
    old(thief).log.value()[p] matches QueueEvent::StolenFrom { victim, .. } && victim == kv.worker,
  ensures
    *final(thief) == *old(thief),
    old(thief).receipts[p].at() == i,
    0 <= i < victim.log.value().len(),
    old(thief).log.value()[p] matches QueueEvent::StolenFrom { first, rest, .. }
      && victim.log.value()[i] == (QueueEvent::StolenBy { ids: seq![first] + rest, thief: kt.worker }),
    forall |q: int| 0 <= q < old(thief).log.value().len() && q != p
      && (#[trigger] old(thief).log.value()[q] matches QueueEvent::StolenFrom { victim, .. } && victim == kv.worker)
      ==> old(thief).receipts[q].at() != i,
{
  let before = *thief;
  let tracked mut one = thief.receipts.tracked_remove(p);
  use_type_invariant(&one);
  one.name.same(name);
  one.sm.given_is_logged(one.token.key(), one.token.value(), &victim.log, &one.token);
  let i = one.token.key() as int;
  if exists |q: int| 0 <= q < before.log.value().len() && q != p
    && (#[trigger] before.log.value()[q] matches QueueEvent::StolenFrom { victim, .. } && victim == kv.worker)
    && before.receipts[q].at() == i
  {
    let q = choose |q: int| 0 <= q < before.log.value().len() && q != p
      && (#[trigger] before.log.value()[q] matches QueueEvent::StolenFrom { victim, .. } && victim == kv.worker)
      && before.receipts[q].at() == i;
    let tracked other = thief.receipts.tracked_borrow(q);
    use_type_invariant(other);
    other.name.same(name);
    one.token.unique(&other.token);
  }
  thief.receipts.tracked_insert(p, one);
  assert(thief.receipts =~= before.receipts);
  i
}

}
