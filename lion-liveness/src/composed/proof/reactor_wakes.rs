use vstd::prelude::*;
use crate::composed::spec::alignment::*;
use crate::composed::spec::assumptions::*;
use crate::composed::spec::runtime::{RuntimeState, Wid};
use crate::composed::spec::state::*;
use crate::composed::spec::theorem::{one_tick_of, runtime_ok, worker_logs_grow};
use crate::composed::spec::types::TaskId;
use crate::composed::spec::wakes::*;
use crate::executor::spec::log::{has_poll_task_for_id_after, is_poll_task_for_id_at, last_poll_is_pending};
use crate::framework::action_safety::action_safety_satisfied;
use crate::reactor::contracts::bounded_io_wakeup::*;
use crate::reactor::invariants::reactor_inv;
use crate::reactor::proof::io_liveness::*;
use crate::reactor::proof::round_extension::*;
use crate::reactor::proof::timer_liveness::timer_wakes;
use crate::reactor::reactor_progress;
use crate::reactor::spec::events as re;
use crate::reactor::spec::log as rl;
use crate::reactor::spec::types::ResourceIdView;
use crate::utilities::invariants::resource_ownership::*;
use crate::utilities::spec::events as ue;
use crate::utilities::spec::log as ul;

// A task that waits for a timer or a socket: the reactor calls its waker in time. All lemmas speak of one reactor and the
// futures that use it, so they hold wherever the called waker sends the task.
//
// WAIT for the human's answer on the owner of a woken task, since they need it: that a called waker puts the task into a
// queue (`called_wakers_wake`), which queue that is, that one worker's log has all polls of the task (`finishes_within`),
// that counting the ticks of one worker is enough, and the induction over the polls.

verus! {

// === Rounds of the reactor ===

/// Each round looks at the clock and asks for events at least once, whatever place we count from.
pub proof fn a_round_counts(l: rl::Log, l2: rl::Log, start: int)
  requires
    reactor_inv(l),
    reactor_progress(l, l2),
    0 <= start <= l.len(),
  ensures
    count_get_current_time_in_range(l2, start, l2.len() as int)
      >= count_get_current_time_in_range(l, start, l.len() as int) + 1,
    count_poll_events_in_range(l2, start, l2.len() as int)
      >= count_poll_events_in_range(l, start, l.len() as int) + 1,
{
  let (mid, end) = (l.len() as int, l2.len() as int);
  one_round_has_at_least_one_timestamp(l, l2);
  one_round_has_at_least_one_poll_events(l, l2);
  count_split_additive(l2, start, mid, end);
  count_on_prefix_eq(l, l2, start, mid);
  count_poll_events_split_additive(l2, start, mid, end);
  count_poll_events_on_prefix_eq(l, l2, start, mid);
}

// === Who holds a socket ===

/// The logs of one reactor and of all futures that use it fit together.
pub open spec fn logs_fit(s: WorkerView) -> bool {
  &&& reactor_inv(s.reactor_log)
  &&& action_mediation_state(s)
  &&& forall |tid: TaskId| #[trigger] s.task_logs.contains_key(tid)
        ==> action_safety_satisfied(resource_ownership(), s.task_logs[tid])
}

/// Does not need the owner rule, but the text of `runtime_ok`.
pub proof fn logs_of_the_theorem_fit(s: RuntimeState, w: Wid)
  requires
    runtime_ok(s, w),
  ensures
    logs_fit(s.view_with_others(w)),
{
  let all = s.view_with_others(w);
  assert forall |tid: TaskId| #[trigger] all.task_logs.contains_key(tid)
    implies action_safety_satisfied(resource_ownership(), all.task_logs[tid]) by {
    assert(s.workers[w].others.contains_key(tid) || s.workers[w].tasks.contains_key(tid));
  }
}

/// A tick of the theorem in which tid is not polled is such a round. Does not need the owner rule either.
pub proof fn tick_without_poll_is_a_round(s: RuntimeState, s2: RuntimeState, w: Wid, tid: TaskId)
  requires
    runtime_ok(s, w),
    one_tick_of(s, s2, w),
    s.workers[w].tasks.contains_key(tid),
    !has_poll_task_for_id_after(s2.workers[w].worker, tid, s.workers[w].worker.len() as int),
  ensures
    round_without(s.view_with_others(w), s2.view_with_others(w), tid),
    agree_on(s2.view(w), s2.view_with_others(w), tid),
{
  let (l, l2) = (s.workers[w], s2.workers[w]);
  logs_of_the_theorem_fit(s2, w);
  assert(worker_logs_grow(s.workers[w], s2.workers[w]));
  assert(l2.tasks.contains_key(tid) && is_task_log_prefix(l.tasks[tid], l2.tasks[tid]));
  assert(!l.others.contains_key(tid) && !l2.others.contains_key(tid));
  let (v, v2) = (s.view(w), s2.view(w));
  assert(poll_alignment(v, v2));
  assert(v.task_logs.contains_key(tid) && v2.task_logs.contains_key(tid));
  if v.task_logs[tid].len() < v2.task_logs[tid].len() {
    assert(task_polled_during_progress(v2.executor_log, tid, v.executor_log.len() as int));
    let i = choose |i: int| #![trigger l2.worker[i]]
      l.worker.len() <= i < l2.worker.len() && is_poll_task_for_id_at(l2.worker, i, tid);
    assert(has_poll_task_for_id_after(l2.worker, tid, l.worker.len() as int));
  }
  assert(l2.tasks[tid] =~= l.tasks[tid]);
}

/// Event r of the reactor is what tid did at t.
pub open spec fn did(s: WorkerView, tid: TaskId, t: int, r: int) -> bool {
  &&& s.task_logs.contains_key(tid) && 0 <= t < s.task_logs[tid].len()
  &&& 0 <= r < s.reactor_log.len()
  &&& is_reactor_operation(s.task_logs[tid][t])
  &&& succ_reactor_event_matches_task_operation(s.reactor_log[r], s.task_logs[tid][t])
}

proof fn event_of(s: WorkerView, tid: TaskId, t: int) -> (r: int)
  requires
    logs_fit(s),
    s.task_logs.contains_key(tid) && 0 <= t < s.task_logs[tid].len(),
    is_reactor_operation(s.task_logs[tid][t]),
  ensures
    did(s, tid, t, r),
{
  assert(operation_to_reactor_exists(s));
  choose |r: int| 0 <= r < s.reactor_log.len()
    && succ_reactor_event_matches_task_operation(s.reactor_log[r], s.task_logs[tid][t])
}

/// Only the holder drops a socket. So if the reactor registered rid at r for tid and dropped it later, then tid did that, after
/// it registered.
proof fn holder_dropped_it(s: WorkerView, tid: TaskId, t: int, r: int, rid: ResourceIdView, hi: int, some: int) -> (d: (int, int))
  requires
    logs_fit(s),
    did(s, tid, t, r) && ue::is_register_io(s.task_logs[tid][t]) && ue::get_resource_id(s.task_logs[tid][t]) == Some(rid),
    r < some < hi <= s.reactor_log.len(),
    rl::io_syscall_deregistered_at(s.reactor_log, some) && re::get_io_syscall_deregister_rid(s.reactor_log[some]) == rid,
  ensures
    did(s, tid, d.0, d.1) && t < d.0 && r < d.1 < hi,
    ue::is_deregister_io(s.task_logs[tid][d.0]) && ue::get_resource_id(s.task_logs[tid][d.0]) == Some(rid),
{
  let l = s.reactor_log;
  let first = first_io_dereg_in(l, rid, r + 1, hi);
  first_io_dereg_in_props(l, rid, r + 1, hi, some);
  assert(rl::io_syscall_active_at(l, r, first));
  assert(is_task_initiated_reactor_event(l[first]));
  assert(reactor_outbound_to_task_exists(s));
  let (tid2, t2) = choose |tid2: TaskId, t2: int| s.task_logs.contains_key(tid2) && 0 <= t2 < s.task_logs[tid2].len()
    && succ_reactor_event_matches_task_operation(l[first], s.task_logs[tid2][t2]);
  reveal(succ_deregister_io_by_owner);
  assert(tid2 == tid);
  if t2 < t {
    monotonic_alignment_use(s, tid, t2, t, first, r);
  }
  (t2, first)
}

/// Whoever sets a waker for a socket made the registration that is the latest one there.
#[verifier::rlimit(50)]
proof fn setter_holds_it(s: WorkerView, tid: TaskId, t: int, sw: int, rid: ResourceIdView) -> (t_reg: int)
  requires
    logs_fit(s),
    did(s, tid, t, sw) && ue::is_succ_set_waker(s.task_logs[tid][t]) && ue::get_resource_id(s.task_logs[tid][t]) == Some(rid),
  ensures
    did(s, tid, t_reg, rl::find_io_syscall_register_for_rid(s.reactor_log, rid, sw)),
    ue::is_register_io(s.task_logs[tid][t_reg]),
{
  let l = s.reactor_log;
  let log = s.task_logs[tid];
  let ro = resource_ownership();
  assert((ro.acceptance)(log, t));
  assert((ro.validity)(log, t));
  assert(io_active_before(log, rid, t));
  let t_reg = choose |j: int| #![trigger log[j]] 0 <= j < t && ue::is_register_io(log[j])
    && ue::get_resource_id(log[j]) == Some(rid)
    && !(exists |k: int| #![trigger log[k]] j < k < t && ue::is_deregister_io(log[k]) && ue::get_resource_id(log[k]) == Some(rid));
  let r = event_of(s, tid, t_reg);
  monotonic_alignment_use(s, tid, t_reg, t, r, sw);
  let latest = rl::find_io_syscall_register_for_rid(l, rid, sw);
  rl::find_io_syscall_register_for_rid_ge(l, rid, sw, r);
  rl::find_io_syscall_register_for_rid_valid(l, rid, sw);
  if r < latest {
    dropped_between(s, rid, r, latest);
    let some = choose |j: int| r < j < latest && #[trigger] rl::io_syscall_deregistered_at(l, j)
      && re::get_io_syscall_deregister_rid(l[j]) == rid;
    let d = holder_dropped_it(s, tid, t_reg, r, rid, latest, some);
    if t < d.0 {
      monotonic_alignment_use(s, tid, t, d.0, sw, d.1);
    }
    assert(t_reg < d.0 < t);
    assert(ue::is_deregister_io(log[d.0]));
    assert(false);
  }
  t_reg
}

/// The reactor gives a number to a second socket only after the first one is gone.
proof fn dropped_between(s: WorkerView, rid: ResourceIdView, r: int, r2: int)
  requires
    reactor_inv(s.reactor_log),
    0 <= r < r2 < s.reactor_log.len(),
    rl::io_syscall_registered_at(s.reactor_log, r) && re::get_io_syscall_register_rid(s.reactor_log[r]) == rid,
    rl::io_syscall_registered_at(s.reactor_log, r2) && re::get_io_syscall_register_rid(s.reactor_log[r2]) == rid,
  ensures
    exists |j: int| r < j < r2 && #[trigger] rl::io_syscall_deregistered_at(s.reactor_log, j)
      && re::get_io_syscall_deregister_rid(s.reactor_log[j]) == rid,
{
  use crate::reactor::invariants::io_reg_uniqueness::*;
  let l = s.reactor_log;
  let u = io_reg_uniqueness();
  assert(action_safety_satisfied(u, l));
  assert((u.acceptance)(l, r2));
  assert((u.validity)(l, r2));
  reveal_no_prior_io_syscall_registration(l, rid, r2);
}

/// tid asked for a wake from a socket in its last poll, and still holds the socket.
pub open spec fn holds_and_awaits(s: WorkerView, tid: TaskId, rid: ResourceIdView) -> bool {
  let last = s.task_logs[tid].len() - 1;
  &&& s.task_logs.contains_key(tid)
  &&& task_log_ends_with_pending(s.task_logs[tid])
  &&& ul::is_io_active(s.task_logs[tid], rid, last)
  &&& ul::has_waker_set_in_current_poll(s.task_logs[tid], rid, last)
}

/// While tid waits for a socket, the last waker that the reactor got for it is that of tid. No other task or future sets one.
#[verifier::rlimit(50)]
pub proof fn last_waker_is_of_the_waiting_task(s: WorkerView, tid: TaskId, rid: ResourceIdView)
  requires
    logs_fit(s),
    holds_and_awaits(s, tid, rid),
  ensures
    ({
      let sw = find_last_set_waker_for_rid(s.reactor_log, rid, s.reactor_log.len() as int);
      &&& 0 <= sw < s.reactor_log.len()
      &&& rl::is_succ_set_waker_at(s.reactor_log, sw) && re::get_set_waker_rid(s.reactor_log[sw]) == rid
      &&& forall |tid2: TaskId, t2: int| #[trigger] did(s, tid2, t2, sw) ==> tid2 == tid
    }),
{
  let l = s.reactor_log;
  let log = s.task_logs[tid];
  let last = log.len() - 1;
  let t = choose |j: int| #![trigger log[j]] ul::in_current_poll_cycle(log, j, last) && ue::is_succ_set_waker(log[j])
    && ue::get_resource_id(log[j]) == Some(rid);
  let mine = event_of(s, tid, t);
  let sw = find_last_set_waker_for_rid(l, rid, l.len() as int);
  find_last_set_waker_exists_if_some(l, rid, l.len() as int, mine);
  // Its own registration is the latest one, at `mine` and still at `sw`.
  let t_reg = setter_holds_it(s, tid, t, mine, rid);
  let reg = rl::find_io_syscall_register_for_rid(l, rid, mine);
  rl::find_io_syscall_register_for_rid_valid(l, rid, mine);
  let latest = rl::find_io_syscall_register_for_rid(l, rid, sw);
  assert(reg < mine) by { find_register_before(l, rid, mine); }
  rl::find_io_syscall_register_for_rid_ge(l, rid, sw, reg);
  rl::find_io_syscall_register_for_rid_valid(l, rid, sw);
  if reg < latest {
    dropped_between(s, rid, reg, latest);
    let some = choose |j: int| reg < j < latest && #[trigger] rl::io_syscall_deregistered_at(l, j)
      && re::get_io_syscall_deregister_rid(l[j]) == rid;
    let d = holder_dropped_it(s, tid, t_reg, reg, rid, latest, some);
    assert(ue::is_deregister_io(log[d.0]));
    assert(ul::is_io_deregistered_before(log, rid, last));
    assert(false);
  }
  assert forall |tid2: TaskId, t2: int| #[trigger] did(s, tid2, t2, sw) implies tid2 == tid by {
    let e = s.task_logs[tid2][t2];
    assert(ue::is_succ_set_waker(e) && ue::get_resource_id(e) == Some(rid));
    let t2_reg = setter_holds_it(s, tid2, t2, sw, rid);
    assert(did(s, tid2, t2_reg, latest) && did(s, tid, t_reg, latest));
    assert(reactor_to_operation_unique(s));
    assert(s.task_logs[tid2][t2_reg] == s.task_logs[tid2][t2_reg] && s.task_logs[tid][t_reg] == log[t_reg]);
  }
}

proof fn find_register_before(l: rl::Log, rid: ResourceIdView, before: int)
  ensures
    before >= 0 ==> rl::find_io_syscall_register_for_rid(l, rid, before) < before,
  decreases before,
{
  if before > 0 {
    find_register_before(l, rid, before - 1);
  }
}

// === Rounds in which the task is not polled ===

/// One round of the reactor. Other futures do as they like, and tid does nothing.
pub open spec fn round_without(s: WorkerView, s2: WorkerView, tid: TaskId) -> bool {
  &&& logs_fit(s2)
  &&& reactor_progress(s.reactor_log, s2.reactor_log)
  &&& action_mediation_step(s, s2)
  &&& s.task_logs.contains_key(tid) && s2.task_logs.contains_key(tid) && s2.task_logs[tid] == s.task_logs[tid]
}

pub open spec fn rounds_without(s: WorkerView, s2: WorkerView, tid: TaskId, n: nat) -> bool
  decreases n,
{
  if n == 0 {
    s2 == s
  } else {
    exists |mid: WorkerView| rounds_without(s, mid, tid, (n - 1) as nat) && #[trigger] round_without(mid, s2, tid)
  }
}

/// A socket that tid waits for keeps the same last waker.
proof fn last_waker_stays(s: WorkerView, s2: WorkerView, tid: TaskId, rid: ResourceIdView)
  requires
    logs_fit(s),
    round_without(s, s2, tid),
    holds_and_awaits(s, tid, rid),
  ensures
    find_last_set_waker_for_rid(s2.reactor_log, rid, s2.reactor_log.len() as int)
      == find_last_set_waker_for_rid(s.reactor_log, rid, s.reactor_log.len() as int),
{
  let (l, l2) = (s.reactor_log, s2.reactor_log);
  let sw = find_last_set_waker_for_rid(l2, rid, l2.len() as int);
  last_waker_is_of_the_waiting_task(s2, tid, rid);
  if sw >= l.len() {
    assert(is_task_initiated_reactor_event(l2[sw]));
    let (tid2, t2) = choose |tid2: TaskId, t2: int| s2.task_logs.contains_key(tid2)
      && (if s.task_logs.contains_key(tid2) { s.task_logs[tid2].len() as int } else { 0int }) <= t2 < s2.task_logs[tid2].len()
      && succ_reactor_event_matches_task_operation(l2[sw], s2.task_logs[tid2][t2]);
    assert(did(s2, tid2, t2, sw));
    assert(false);
  }
  find_last_set_waker_no_later(l2, rid, l2.len() as int);
  find_last_stable_no_new_setwaker(l, l2, rid, l2.len() as int);
}

/// n rounds later, the reactor has looked at the clock n times since any place in its log before, and has asked for events n
/// times since the waker of tid.
pub proof fn rounds_count(s: WorkerView, s2: WorkerView, tid: TaskId, n: nat)
  requires
    logs_fit(s),
    rounds_without(s, s2, tid, n),
  ensures
    logs_fit(s2),
    s.task_logs.contains_key(tid) ==> s2.task_logs.contains_key(tid) && s2.task_logs[tid] == s.task_logs[tid],
    rl::is_prefix_of(s.reactor_log, s2.reactor_log),
    forall |start: int| 0 <= start <= s.reactor_log.len()
      ==> #[trigger] count_get_current_time_in_range(s2.reactor_log, start, s2.reactor_log.len() as int) >= n,
    forall |rid: ResourceIdView| #[trigger] holds_and_awaits(s, tid, rid) ==> {
      let sw = find_last_set_waker_for_rid(s2.reactor_log, rid, s2.reactor_log.len() as int);
      &&& sw == find_last_set_waker_for_rid(s.reactor_log, rid, s.reactor_log.len() as int)
      &&& count_poll_events_in_range(s2.reactor_log, sw, s2.reactor_log.len() as int) >= n
    },
  decreases n,
{
  if n > 0 {
    let mid = choose |mid: WorkerView| rounds_without(s, mid, tid, (n - 1) as nat) && #[trigger] round_without(mid, s2, tid);
    rounds_count(s, mid, tid, (n - 1) as nat);
    let (l, l2) = (mid.reactor_log, s2.reactor_log);
    assert forall |start: int| 0 <= start <= s.reactor_log.len()
      implies #[trigger] count_get_current_time_in_range(l2, start, l2.len() as int) >= n by {
      a_round_counts(l, l2, start);
    }
    assert forall |rid: ResourceIdView| #[trigger] holds_and_awaits(s, tid, rid) implies {
      let sw = find_last_set_waker_for_rid(l2, rid, l2.len() as int);
      &&& sw == find_last_set_waker_for_rid(s.reactor_log, rid, s.reactor_log.len() as int)
      &&& count_poll_events_in_range(l2, sw, l2.len() as int) >= n
    } by {
      assert(holds_and_awaits(mid, tid, rid));
      last_waker_stays(mid, s2, tid, rid);
      last_waker_is_of_the_waiting_task(mid, tid, rid);
      a_round_counts(l, l2, find_last_set_waker_for_rid(l, rid, l.len() as int));
    }
  }
}

// === The waker is called ===

/// The timer registered at reg is one of tid, and the reactor looked at the clock often enough.
pub proof fn timer_of_the_task_fires(s: WorkerView, tid: TaskId, reg: int)
  requires
    reactor_inv(s.reactor_log),
    timers_behave(s, tid),
    is_timer_of(s, tid, reg),
    count_get_current_time_in_range(s.reactor_log, reg, s.reactor_log.len() as int) >= s.limits.max_timer_rounds,
  ensures
    timer_wake_owned(s, tid),
{
  let l = s.reactor_log;
  let log = s.task_logs[tid];
  timer_wakes(l, reg, s.limits.max_timer_rounds);
  let t = choose |t: int| #![trigger log[t]] 0 <= t < log.len() && ue::is_register_timer(log[t])
    && ul::in_current_poll_cycle(log, t, log.len() - 1)
    && !ul::timer_deregistered_after_in_poll(log, re::get_register_timer_rid(l[reg]), t, log.len() - 1)
    && succ_reactor_event_matches_task_operation(l[reg], log[t]);
  assert(ue::get_resource_id(log[t]) == Some(re::get_register_timer_rid(l[reg])));
  assert(timer_reg_current_poll_owned(s, reg)) by {
    reveal(timer_reg_current_poll_owned);
    assert(ue::is_register_timer(s.task_logs[tid][t]));
  }
}

/// tid set a timer in its last poll and kept it. So the reactor has it.
pub proof fn task_with_timer_has_one_in_the_reactor(s: WorkerView, tid: TaskId) -> (reg: int)
  requires
    logs_fit(s),
    s.task_logs.contains_key(tid) && s.task_logs[tid].len() > 0,
    ul::has_active_timer_with_waker(s.task_logs[tid], s.task_logs[tid].len() - 1),
  ensures
    is_timer_of(s, tid, reg),
{
  let log = s.task_logs[tid];
  let last = log.len() - 1;
  let rid = choose |rid: ue::RID| #[trigger] ul::has_timer_registered_in_current_poll(log, rid, last);
  let t = choose |j: int| #![trigger log[j]] ul::in_current_poll_cycle(log, j, last) && ue::is_register_timer(log[j])
    && ue::get_resource_id(log[j]) == Some(rid) && !ul::timer_deregistered_after_in_poll(log, rid, j, last);
  let reg = event_of(s, tid, t);
  assert(ue::is_register_timer(s.task_logs[tid][t]));
  reg
}

/// The reactor asked for events often enough since the waker for rid, so it has called it.
pub proof fn socket_of_the_task_wakes(s: WorkerView, tid: TaskId, rid: ResourceIdView)
  requires
    logs_fit(s),
    sockets_behave(s, tid),
    is_awaited_by(s, tid, rid) && holds_and_awaits(s, tid, rid),
    count_poll_events_in_range(
      s.reactor_log, find_last_set_waker_for_rid(s.reactor_log, rid, s.reactor_log.len() as int), s.reactor_log.len() as int,
    ) >= s.limits.max_io_rounds,
  ensures
    io_wake_in_current_window(s.reactor_log, rid),
{
  use crate::reactor::invariants::set_waker_active_io::set_waker_active_io;
  let l = s.reactor_log;
  let sw = find_last_set_waker_for_rid(l, rid, l.len() as int);
  last_waker_is_of_the_waiting_task(s, tid, rid);
  let a = set_waker_active_io();
  assert(action_safety_satisfied(a, l));
  assert((a.acceptance)(l, sw));
  assert((a.validity)(l, sw));
  assert(io_syscall_active_at_set_waker(l, rid, sw));
  env_io_wake_general(l, rid, sw);
}

/// Two views of the same worker that agree on tid.
pub open spec fn agree_on(s: WorkerView, all: WorkerView, tid: TaskId) -> bool {
  &&& s.reactor_log == all.reactor_log && s.executor_log == all.executor_log && s.limits == all.limits
  &&& s.task_logs.contains_key(tid) && all.task_logs.contains_key(tid) && s.task_logs[tid] == all.task_logs[tid]
}

/// The last poll of tid is Pending, and tid waits for a timer, a socket or a yield, maybe among other things. Then its waker
/// was called after so many rounds without a poll. `start` and `all` are with the futures that are no tasks, `s` need not be.
pub proof fn waker_is_called_in_time(start: WorkerView, all: WorkerView, s: WorkerView, tid: TaskId, n: nat)
  requires
    logs_fit(start),
    rounds_without(start, all, tid, n),
    start.task_logs.contains_key(tid),
    task_log_ends_with_pending(start.task_logs[tid]),
    action_safety_satisfied(crate::utilities::invariants::wakeup_guarantee::wakeup_guarantee(), start.task_logs[tid]),
    !waits_only_for_task_wake(start.task_logs[tid]),
    agree_on(s, all, tid),
    last_poll_is_pending(s.executor_log, tid),
    timers_behave(s, tid) && sockets_behave(s, tid),
    n >= s.limits.max_timer_rounds && n >= s.limits.max_io_rounds,
  ensures
    waker_was_called(s, tid),
{
  let log = start.task_logs[tid];
  let last = log.len() - 1;
  let l = s.reactor_log;
  rounds_count(start, all, tid, n);
  let g = crate::utilities::invariants::wakeup_guarantee::wakeup_guarantee();
  assert((g.acceptance)(log, last));
  assert((g.validity)(log, last));
  reveal(reactor_wake_arrival);
  if ul::has_defer_in_current_poll(log, last) {
  } else if ul::has_active_timer_with_waker(log, last) {
    let reg = task_with_timer_has_one_in_the_reactor(start, tid);
    let t = choose |t: int| #![trigger log[t]] 0 <= t < log.len() && ue::is_register_timer(log[t])
      && ul::in_current_poll_cycle(log, t, last)
      && !ul::timer_deregistered_after_in_poll(log, re::get_register_timer_rid(start.reactor_log[reg]), t, last)
      && succ_reactor_event_matches_task_operation(start.reactor_log[reg], log[t]);
    assert(l[reg] == start.reactor_log[reg]);
    assert(ue::is_register_timer(s.task_logs[tid][t]));
    assert(is_timer_of(s, tid, reg));
    timer_of_the_task_fires(s, tid, reg);
  } else {
    let rid = choose |rid: ue::RID| #[trigger] ul::is_io_active(log, rid, last) && ul::has_waker_set_in_current_poll(log, rid, last);
    assert(holds_and_awaits(start, tid, rid));
    assert(is_awaited_by(s, tid, rid));
    assert(sockets_behave(all, tid)) by {
      assert forall |r: ResourceIdView| #[trigger] is_awaited_by(all, tid, r) implies is_awaited_by(s, tid, r) by {}
    }
    assert(is_awaited_by(all, tid, rid));
    socket_of_the_task_wakes(all, tid, rid);
    assert(ul::has_waker_set_in_current_poll(s.task_logs[tid], rid, last));
  }
}

}
