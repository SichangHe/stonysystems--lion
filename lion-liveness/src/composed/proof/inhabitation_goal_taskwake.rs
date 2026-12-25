use vstd::prelude::*;
#[allow(unused_imports)]
use crate::composed::spec::state::*;
#[allow(unused_imports)]
use crate::composed::spec::types::*;
#[allow(unused_imports)]
use crate::composed::spec::progress::*;
#[allow(unused_imports)]
use crate::composed::spec::alignment::*;
use crate::executor::spec::events as ee;
use crate::executor::spec::types::TID;
use crate::executor::spec::log as el;
use crate::reactor::spec::events as re;
use crate::reactor::spec::log as rl;
use crate::utilities::spec::events as ue;
use crate::utilities::spec::log as ul;
#[cfg(verus_keep_ghost)]
use crate::composed::proof::inhabitation_goal_wake::{bexec1, bexec2, bsched,
  bexec2_idx, bexec2_flags, bexec2_exec_progress, bexec2_queue_len, bexec1_idx, bexec1_flags, bexec1_exec_progress, bexec1_queue, bexec1_queue_len,
  bpoll_count_bexec1, bexec_injected};
#[cfg(verus_keep_ghost)]
use crate::composed::proof::inhabitation_goal_defer::{dreac1, dreac2,
  dreac1_idx, dreac2_idx, dreac1_flags, dreac2_flags, dreac1_reac_progress, dreac2_reac_progress,
  d_reac_env_facts};
#[cfg(verus_keep_ghost)]
use crate::composed::proof::assumption_satisfiable::{env_N, bounded_poll_count_here_with_bound,
  io_ready_forward_here, end_to_end_env, env_holds_at_state_core,
  task_wake_queued_within};
#[cfg(verus_keep_ghost)]
use crate::composed::spec::assumptions::{
  timer_deadline_gap_bounded, timer_resources_remain_active,
  queue_length_bounded, get_max_timer_deadline_gap,
  get_max_queue_length};

verus! {

// ============================================================================
// TASKWAKE witness: in tick 1 a task passes its waker to somebody (PassWaker) and polls
// Pending. While tick 2 parks, somebody calls the waker, so the task joins the queue there
// (`joined` of the park), and it is polled Ready. The executor log is that of the timer
// witness (bexec1, bexec2); the reactor has empty park cycles (dreac), so nothing but the
// task wake can explain the join. task_wake_queued_within holds vacuously at both states
// (at ts1 only one tick has ended since the poll, ts2 is Ready); that it can hold
// NON-vacuously is task_wake_queued_within_nonvacuous_witness below. cap = 2. UID for the waker handle:
// ============================================================================

pub open spec fn UID() -> ue::UID { 5 }

// --- Task log: Poll(begin), PassWaker(uid), Poll(Pending), [Poll, Ready] ---
pub open spec fn ttask_pending() -> ul::Log {
  seq![
    ue::UtilityEvent::Inbound(ue::InboundCall::Poll { result: None }),
    ue::UtilityEvent::Outbound(ue::OutboundCall::PassWaker { uid: UID() }),
    ue::UtilityEvent::Inbound(ue::InboundCall::Poll { result: Some(ue::PollResult::Pending) }),
  ]
}

pub open spec fn ttask_ready() -> ul::Log {
  ttask_pending() + seq![
    ue::UtilityEvent::Inbound(ue::InboundCall::Poll { result: None }),
    ue::UtilityEvent::Inbound(ue::InboundCall::Poll { result: Some(ue::PollResult::Ready) }),
  ]
}

pub proof fn ttask_idx()
  ensures
    ttask_pending().len() == 3,
    ttask_ready().len() == 5,
    forall |i: int| 0 <= i < 3 ==> ttask_ready()[i] == ttask_pending()[i],
    ue::is_poll_begin(ttask_pending()[0]),
    ue::is_pass_waker(ttask_pending()[1]),
    ue::is_poll_end_pending(ttask_pending()[2]),
    ue::is_poll_begin(ttask_ready()[3]),
    ue::is_poll_end(ttask_ready()[4]),
    !ue::is_poll_end_pending(ttask_ready()[4]),
    forall |i: int| #![trigger ttask_ready()[i]] 0 <= i < ttask_ready().len() ==>
      !crate::composed::spec::alignment::is_reactor_operation(ttask_ready()[i]),
    forall |i: int| #![trigger ttask_pending()[i]] 0 <= i < ttask_pending().len() ==>
      !crate::composed::spec::alignment::is_reactor_operation(ttask_pending()[i]),
{
  assert forall |i: int| #![trigger ttask_ready()[i]] 0 <= i < ttask_ready().len() implies
    !crate::composed::spec::alignment::is_reactor_operation(ttask_ready()[i]) by {
    if i == 0 {} else if i == 1 {} else if i == 2 {} else if i == 3 {} else if i == 4 {}
  }
  assert forall |i: int| #![trigger ttask_pending()[i]] 0 <= i < ttask_pending().len() implies
    !crate::composed::spec::alignment::is_reactor_operation(ttask_pending()[i]) by {
    if i == 0 {} else if i == 1 {} else if i == 2 {}
  }
}

pub proof fn ttask_utilities_inv()
  ensures
    crate::utilities::invariants::wakeup_guarantee::utilities_inv(ttask_pending()),
    crate::utilities::invariants::wakeup_guarantee::utilities_inv(ttask_ready()),
{
  ttask_idx();
  use crate::utilities::invariants::wakeup_guarantee::*;
  let wg = wakeup_guarantee();
  let ro = crate::utilities::invariants::resource_ownership::resource_ownership();
  // wakeup_guarantee @2 (PollEnd Pending): has_pass_waker_in_current_poll (PassWaker@1).
  assert(crate::framework::action_safety::action_safety_satisfied(wg, ttask_pending())) by {
    assert forall |i: int| #[trigger] (wg.acceptance)(ttask_pending(), i) implies (wg.validity)(ttask_pending(), i) by {
      if i == 2 {
        assert(crate::utilities::spec::log::current_poll_start(ttask_pending(), 2) == 0) by {
          assert(ue::is_poll_begin(ttask_pending()[0]));
          assert(crate::utilities::spec::log::find_last_poll_begin(ttask_pending(), 0) == 0);
          assert(crate::utilities::spec::log::find_last_poll_begin(ttask_pending(), 1) == 0);
          assert(crate::utilities::spec::log::find_last_poll_begin(ttask_pending(), 2) == 0);
        }
        assert(crate::utilities::spec::log::has_pass_waker_in_current_poll(ttask_pending(), 2)) by {
          assert(crate::utilities::spec::log::in_current_poll_cycle(ttask_pending(), 1, 2));
          assert(ue::is_pass_waker(ttask_pending()[1]));
        }
        assert(crate::utilities::spec::log::has_active_wakeup_source(ttask_pending(), 2));
      }
    }
  }
  assert(crate::framework::action_safety::action_safety_satisfied(ro, ttask_pending())) by {
    assert forall |i: int| #[trigger] (ro.acceptance)(ttask_pending(), i) implies (ro.validity)(ttask_pending(), i) by { }
  }
  assert(crate::framework::action_safety::action_safety_satisfied(wg, ttask_ready())) by {
    assert forall |i: int| #[trigger] (wg.acceptance)(ttask_ready(), i) implies (wg.validity)(ttask_ready(), i) by {
      if i == 2 {
        assert(crate::utilities::spec::log::current_poll_start(ttask_ready(), 2) == 0) by {
          assert(ue::is_poll_begin(ttask_ready()[0]));
          assert(crate::utilities::spec::log::find_last_poll_begin(ttask_ready(), 0) == 0);
          assert(crate::utilities::spec::log::find_last_poll_begin(ttask_ready(), 1) == 0);
          assert(crate::utilities::spec::log::find_last_poll_begin(ttask_ready(), 2) == 0);
        }
        assert(crate::utilities::spec::log::has_pass_waker_in_current_poll(ttask_ready(), 2)) by {
          assert(crate::utilities::spec::log::in_current_poll_cycle(ttask_ready(), 1, 2));
          assert(ue::is_pass_waker(ttask_ready()[1]));
        }
        assert(crate::utilities::spec::log::has_active_wakeup_source(ttask_ready(), 2));
      }
    }
  }
  assert(crate::framework::action_safety::action_safety_satisfied(ro, ttask_ready())) by {
    assert forall |i: int| #[trigger] (ro.acceptance)(ttask_ready(), i) implies (ro.validity)(ttask_ready(), i) by { }
  }
}

// ============================================================================
// Composed states + alignment + progress + env + domain
// ============================================================================

pub open spec fn ts1(tid: TID) -> ComposedState {
  ComposedState {
    executor_log: bexec1(tid),
    reactor_log: dreac1(),
    task_logs: Map::<TaskId, ul::Log>::empty().insert(tid, ttask_pending()),
    injection_schedule: bsched(tid),
  }
}

pub open spec fn ts2(tid: TID) -> ComposedState {
  ComposedState {
    executor_log: bexec2(tid),
    reactor_log: dreac2(),
    task_logs: Map::<TaskId, ul::Log>::empty().insert(tid, ttask_ready()),
    injection_schedule: bsched(tid),
  }
}

// action_mediation_state: 0 reactor ops + no task-initiated reactor events ⟹ vacuous.
#[verifier::rlimit(50)]
proof fn ts_am_state(s: ComposedState, tid: TID)
  requires
    s.task_logs.contains_key(tid),
    (s.reactor_log == dreac1() && s.task_logs[tid] == ttask_pending()) ||
    (s.reactor_log == dreac2() && s.task_logs[tid] == ttask_ready()),
    forall |t2: TaskId| s.task_logs.contains_key(t2) ==> t2 == tid,
  ensures
    crate::composed::spec::alignment::action_mediation_state(s),
{
  dreac1_idx(); dreac2_idx(); ttask_idx();
  use crate::composed::spec::alignment::*;
  let is1 = s.reactor_log == dreac1();
  assert(operation_to_reactor_exists(s)) by {
    assert forall |t2: TaskId, i: int|
      s.task_logs.contains_key(t2) && 0 <= i < s.task_logs[t2].len() &&
      is_reactor_operation(#[trigger] s.task_logs[t2][i])
      implies exists |j: int| 0 <= j < s.reactor_log.len() &&
        succ_reactor_event_matches_task_operation(s.reactor_log[j], s.task_logs[t2][i]) by { assert(t2 == tid); }
  }
  assert(reactor_registration_to_task_exists(s)) by {
    assert forall |j: int| #![trigger s.reactor_log[j]]
      0 <= j < s.reactor_log.len() &&
      (re::is_succ_register_timer(s.reactor_log[j]) || re::is_succ_io_syscall_register(s.reactor_log[j]))
      implies exists |t2: TaskId, ti: int| s.task_logs.contains_key(t2) &&
        0 <= ti < s.task_logs[t2].len() &&
        succ_reactor_event_matches_task_operation(s.reactor_log[j], s.task_logs[t2][ti]) by {
      if is1 { dreac1_flags(j); } else { dreac2_flags(j); }
    }
  }
  assert(reactor_outbound_to_task_exists(s)) by {
    assert forall |j: int| #![trigger s.reactor_log[j]]
      0 <= j < s.reactor_log.len() && is_task_initiated_reactor_event(s.reactor_log[j])
      implies exists |t2: TaskId, ti: int| s.task_logs.contains_key(t2) &&
        0 <= ti < s.task_logs[t2].len() &&
        succ_reactor_event_matches_task_operation(s.reactor_log[j], s.task_logs[t2][ti]) by {
      if is1 { dreac1_flags(j); } else { dreac2_flags(j); }
    }
  }
  assert(reactor_to_operation_unique(s)) by {
    assert forall |t1: TaskId, t2: TaskId, ti1: int, ti2: int, ri: int|
      #![trigger s.task_logs[t1][ti1], s.task_logs[t2][ti2], s.reactor_log[ri]]
      s.task_logs.contains_key(t1) && s.task_logs.contains_key(t2) &&
      0 <= ti1 < s.task_logs[t1].len() && 0 <= ti2 < s.task_logs[t2].len() &&
      is_reactor_operation(s.task_logs[t1][ti1]) && is_reactor_operation(s.task_logs[t2][ti2]) &&
      0 <= ri < s.reactor_log.len() &&
      succ_reactor_event_matches_task_operation(s.reactor_log[ri], s.task_logs[t1][ti1]) &&
      succ_reactor_event_matches_task_operation(s.reactor_log[ri], s.task_logs[t2][ti2])
      implies t1 == t2 && ti1 == ti2 by { assert(t1 == tid); }
  }
  assert forall |t2: TaskId, a: int, b: int|
    #![trigger s.task_logs[t2][a], s.task_logs[t2][b]]
    s.task_logs.contains_key(t2) && 0 <= a < b < s.task_logs[t2].len() &&
    is_reactor_operation(s.task_logs[t2][a])
    implies !is_reactor_operation(s.task_logs[t2][b]) by { assert(t2 == tid); }
  monotonic_alignment_holds_no_two_ops(s);
  assert(succ_deregister_by_owner(s)) by { reveal(succ_deregister_by_owner); }
  assert(deregister_matches_own_registration(s)) by { reveal(deregister_matches_own_registration); }
  assert(deregister_io_matches_own_registration(s)) by { reveal(deregister_io_matches_own_registration); }
  assert(succ_deregister_io_by_owner(s)) by { reveal(succ_deregister_io_by_owner); }
}

proof fn ts1_obs_consistency(tid: TID)
  ensures
    crate::composed::spec::alignment::observation_consistency_state(ts1(tid)),
    crate::composed::spec::alignment::observation_consistency_step(
      crate::composed::proof::assumption_satisfiable::arrival_witness(tid), ts1(tid)),
{
  let s = crate::composed::proof::assumption_satisfiable::arrival_witness(tid);
  let s2 = ts1(tid);
  bexec1_idx(tid); ttask_idx();
  use crate::composed::spec::alignment::*;
  assert(observation_consistency_state(s2)) by {
    assert(polled_task_has_log_inv(s2)) by {
      assert forall |t2: TaskId| el::has_poll_for_id(s2.executor_log, t2) implies s2.task_logs.contains_key(t2) by {
        if !s2.task_logs.contains_key(t2) {
          assert forall |i: int| #![trigger s2.executor_log[i]] 0 <= i < s2.executor_log.len()
            implies !el::is_poll_task_for_id_at(s2.executor_log, i, t2) by { bexec1_flags(tid, i); }
        }
      }
    }
    assert(pending_poll_inv(s2)) by {
      assert forall |t2: TaskId| #![trigger s2.task_logs[t2]]
        s2.task_logs.contains_key(t2) && el::last_poll_is_pending(s2.executor_log, t2)
        implies task_log_ends_with_pending(s2.task_logs[t2]) by {
        assert(t2 == tid);
        assert(ue::is_poll_end_pending(ttask_pending()[2]));
      }
    }
  }
  assert(observation_consistency_step(s, s2)) by {
    assert(poll_alignment(s, s2)) by {
      assert forall |t2: TaskId| #![trigger s2.task_logs[t2]]
        s.task_logs.contains_key(t2) && s2.task_logs.contains_key(t2) &&
        s.task_logs[t2].len() < s2.task_logs[t2].len()
        implies el::has_poll_task_for_id_after(s2.executor_log, t2, s.executor_log.len() as int) by {
        assert(!s.task_logs.contains_key(t2));
      }
    }
    assert(pending_poll_alignment(s, s2)) by {
      assert forall |t2: TaskId, i: int| #![trigger s2.executor_log[i], s2.task_logs[t2]]
        s.executor_log.len() as int <= i < s2.executor_log.len() &&
        el::is_poll_pending_for_id_at(s2.executor_log, i, t2) && s2.task_logs.contains_key(t2)
        implies task_log_ends_with_pending(s2.task_logs[t2]) by {
        assert(t2 == tid && i == 4);
        assert(ue::is_poll_end_pending(ttask_pending()[2]));
      }
    }
    assert(new_poll_has_task_log(s, s2)) by {
      assert forall |t2: TaskId, i: int| #![trigger s2.executor_log[i], s2.task_logs[t2]]
        s.executor_log.len() as int <= i < s2.executor_log.len() &&
        el::is_poll_task_for_id_at(s2.executor_log, i, t2)
        implies s2.task_logs.contains_key(t2) by { assert(i == 4 && t2 == tid); }
    }
    assert(new_poll_changes_task_log(s, s2)) by {
      assert forall |t2: TaskId, i: int| #![trigger s2.executor_log[i], s2.task_logs[t2]]
        s.executor_log.len() as int <= i < s2.executor_log.len() &&
        el::is_poll_task_for_id_at(s2.executor_log, i, t2) && s.task_logs.contains_key(t2)
        implies s.task_logs[t2].len() < s2.task_logs[t2].len() by { assert(!s.task_logs.contains_key(t2)); }
    }
  }
}

proof fn ts2_obs_consistency(tid: TID)
  ensures
    crate::composed::spec::alignment::observation_consistency_state(ts2(tid)),
    crate::composed::spec::alignment::observation_consistency_step(ts1(tid), ts2(tid)),
{
  let s = ts1(tid);
  let s2 = ts2(tid);
  bexec2_idx(tid); bexec1_idx(tid); ttask_idx();
  use crate::composed::spec::alignment::*;
  assert(observation_consistency_state(s2)) by {
    assert(polled_task_has_log_inv(s2)) by {
      assert forall |t2: TaskId| el::has_poll_for_id(s2.executor_log, t2) implies s2.task_logs.contains_key(t2) by {
        if !s2.task_logs.contains_key(t2) {
          assert forall |i: int| #![trigger s2.executor_log[i]] 0 <= i < s2.executor_log.len()
            implies !el::is_poll_task_for_id_at(s2.executor_log, i, t2) by { bexec2_flags(tid, i); }
        }
      }
    }
    assert(pending_poll_inv(s2)) by {
      assert forall |t2: TaskId| #![trigger s2.task_logs[t2]]
        s2.task_logs.contains_key(t2) && el::last_poll_is_pending(s2.executor_log, t2)
        implies task_log_ends_with_pending(s2.task_logs[t2]) by {
        assert(t2 == tid);
        crate::composed::proof::end_to_end::last_poll_idx_properties(s2.executor_log, tid);
        assert(el::is_poll_task_for_id_at(s2.executor_log, 10, tid));
        assert(!el::is_poll_pending_for_id_at(s2.executor_log, 10, tid));
      }
    }
  }
  assert(observation_consistency_step(s, s2)) by {
    assert(poll_alignment(s, s2)) by {
      assert forall |t2: TaskId| #![trigger s2.task_logs[t2]]
        s.task_logs.contains_key(t2) && s2.task_logs.contains_key(t2) &&
        s.task_logs[t2].len() < s2.task_logs[t2].len()
        implies el::has_poll_task_for_id_after(s2.executor_log, t2, s.executor_log.len() as int) by {
        assert(t2 == tid);
        assert(el::is_poll_task_for_id_at(s2.executor_log, 10, tid) && 6 <= 10);
      }
    }
    assert(pending_poll_alignment(s, s2)) by {
      assert forall |t2: TaskId, i: int| #![trigger s2.executor_log[i], s2.task_logs[t2]]
        s.executor_log.len() as int <= i < s2.executor_log.len() &&
        el::is_poll_pending_for_id_at(s2.executor_log, i, t2) && s2.task_logs.contains_key(t2)
        implies task_log_ends_with_pending(s2.task_logs[t2]) by { bexec2_flags(tid, i); }
    }
    assert(new_poll_has_task_log(s, s2)) by {
      assert forall |t2: TaskId, i: int| #![trigger s2.executor_log[i], s2.task_logs[t2]]
        s.executor_log.len() as int <= i < s2.executor_log.len() &&
        el::is_poll_task_for_id_at(s2.executor_log, i, t2)
        implies s2.task_logs.contains_key(t2) by { assert(i == 10 && t2 == tid); }
    }
    assert(new_poll_changes_task_log(s, s2)) by {
      assert forall |t2: TaskId, i: int| #![trigger s2.executor_log[i], s2.task_logs[t2]]
        s.executor_log.len() as int <= i < s2.executor_log.len() &&
        el::is_poll_task_for_id_at(s2.executor_log, i, t2) && s.task_logs.contains_key(t2)
        implies s.task_logs[t2].len() < s2.task_logs[t2].len() by {
        assert(i == 10 && t2 == tid);
        assert(s.task_logs[tid] == ttask_pending() && s2.task_logs[tid] == ttask_ready());
      }
    }
  }
}

proof fn ts1_park_alignment(tid: TID)
  ensures
    crate::composed::spec::alignment::park_alignment(
      crate::composed::proof::assumption_satisfiable::arrival_witness(tid), ts1(tid)),
{
  bexec1_idx(tid); dreac1_idx();
  use crate::composed::spec::alignment::*;
  let e = bexec1(tid);
  assert(count_park_events_in(e, 6, 6) == 0);
  assert(count_park_events_in(e, 5, 6) == 0) by { bexec1_flags(tid, 5); }
  assert(count_park_events_in(e, 4, 6) == 0) by { bexec1_flags(tid, 4); }
  assert(count_park_events_in(e, 3, 6) == 1) by { bexec1_flags(tid, 3); }
  assert(count_park_events_in(e, 2, 6) == 1) by { bexec1_flags(tid, 2); }
  assert(count_park_events_in(e, 1, 6) == 1) by { bexec1_flags(tid, 1); }
  assert(count_park_events_in(e, 0, 6) == 1) by { bexec1_flags(tid, 0); }
  let r = dreac1();
  assert(count_park_cycles_in(r, 4, 4) == 0);
  assert(count_park_cycles_in(r, 3, 4) == 1) by { dreac1_flags(3); }
  assert(count_park_cycles_in(r, 2, 4) == 1) by { dreac1_flags(2); }
  assert(count_park_cycles_in(r, 1, 4) == 1) by { dreac1_flags(1); }
  assert(count_park_cycles_in(r, 0, 4) == 1) by { dreac1_flags(0); }
}

proof fn ts2_park_alignment(tid: TID)
  ensures
    crate::composed::spec::alignment::park_alignment(ts1(tid), ts2(tid)),
{
  bexec2_idx(tid); dreac2_idx();
  use crate::composed::spec::alignment::*;
  let e = bexec2(tid);
  assert(count_park_events_in(e, 12, 12) == 0);
  assert(count_park_events_in(e, 11, 12) == 0) by { bexec2_flags(tid, 11); }
  assert(count_park_events_in(e, 10, 12) == 0) by { bexec2_flags(tid, 10); }
  assert(count_park_events_in(e, 9, 12) == 1) by { bexec2_flags(tid, 9); }
  assert(count_park_events_in(e, 8, 12) == 1) by { bexec2_flags(tid, 8); }
  assert(count_park_events_in(e, 7, 12) == 1) by { bexec2_flags(tid, 7); }
  assert(count_park_events_in(e, 6, 12) == 1) by { bexec2_flags(tid, 6); }
  let r = dreac2();
  assert(count_park_cycles_in(r, 8, 8) == 0);
  assert(count_park_cycles_in(r, 7, 8) == 1) by { dreac2_flags(7); }
  assert(count_park_cycles_in(r, 6, 8) == 1) by { dreac2_flags(6); }
  assert(count_park_cycles_in(r, 5, 8) == 1) by { dreac2_flags(5); }
  assert(count_park_cycles_in(r, 4, 8) == 1) by { dreac2_flags(4); }
}

pub proof fn ts1_cross(tid: TID)
  ensures
    cross_module_alignment(
      crate::composed::proof::assumption_satisfiable::arrival_witness(tid), ts1(tid)),
{
  reveal(cross_module_alignment);
  let s = crate::composed::proof::assumption_satisfiable::arrival_witness(tid);
  let s2 = ts1(tid);
  bexec1_idx(tid); dreac1_idx(); ttask_idx();
  use crate::composed::spec::alignment::*;
  ts_am_state(s2, tid);
  assert(action_mediation_step(s, s2)) by {
    assert(new_operation_alignment(s, s2)) by {
      assert forall |t2: TaskId, i: int|
        is_new_task_operation(s, s2, t2, i) && is_reactor_operation(#[trigger] s2.task_logs[t2][i])
        implies exists |j: int| s.reactor_log.len() as int <= j < s2.reactor_log.len() &&
          succ_reactor_event_matches_task_operation(s2.reactor_log[j], s2.task_logs[t2][i]) by { assert(t2 == tid); }
    }
    assert(new_operation_uniqueness(s, s2)) by {
      assert forall |t1: TaskId, t2: TaskId, a1: int, a2: int, ri: int|
        #![trigger s2.task_logs[t1][a1], s2.task_logs[t2][a2], s2.reactor_log[ri]]
        is_new_task_operation(s, s2, t1, a1) && is_new_task_operation(s, s2, t2, a2) &&
        is_reactor_operation(s2.task_logs[t1][a1]) && is_reactor_operation(s2.task_logs[t2][a2]) &&
        s.reactor_log.len() as int <= ri < s2.reactor_log.len() &&
        succ_reactor_event_matches_task_operation(s2.reactor_log[ri], s2.task_logs[t1][a1]) &&
        succ_reactor_event_matches_task_operation(s2.reactor_log[ri], s2.task_logs[t2][a2])
        implies t1 == t2 && a1 == a2 by { assert(t1 == tid); }
    }
    assert(new_op_matches_only_new_reactor(s, s2)) by {
      assert forall |t2: TaskId, ti: int, ri: int|
        is_new_task_operation(s, s2, t2, ti) && is_reactor_operation(#[trigger] s2.task_logs[t2][ti]) &&
        0 <= ri < s2.reactor_log.len() &&
        succ_reactor_event_matches_task_operation(#[trigger] s2.reactor_log[ri], s2.task_logs[t2][ti])
        implies ri >= s.reactor_log.len() by { assert(t2 == tid); }
    }
    assert(reactor_outbound_has_task_operation(s, s2)) by {
      assert forall |j: int| #![trigger s2.reactor_log[j]]
        s.reactor_log.len() as int <= j < s2.reactor_log.len() &&
        is_task_initiated_reactor_event(s2.reactor_log[j])
        implies exists |t2: TaskId, ti: int| s2.task_logs.contains_key(t2) &&
          0 <= ti < s2.task_logs[t2].len() &&
          succ_reactor_event_matches_task_operation(s2.reactor_log[j], s2.task_logs[t2][ti]) by { dreac1_flags(j); }
    }
    assert(new_reactor_event_has_new_op(s, s2)) by {
      assert forall |j: int| #![trigger s2.reactor_log[j]]
        s.reactor_log.len() as int <= j < s2.reactor_log.len() &&
        is_task_initiated_reactor_event(s2.reactor_log[j])
        implies exists |t2: TaskId, ti: int| s2.task_logs.contains_key(t2) &&
          (if s.task_logs.contains_key(t2) { s.task_logs[t2].len() as int } else { 0int })
            <= ti < s2.task_logs[t2].len() &&
          succ_reactor_event_matches_task_operation(s2.reactor_log[j], s2.task_logs[t2][ti]) by { dreac1_flags(j); }
    }
  }
  ts1_obs_consistency(tid);
  ts1_park_alignment(tid);
}

pub proof fn ts2_cross(tid: TID)
  ensures
    cross_module_alignment(ts1(tid), ts2(tid)),
{
  reveal(cross_module_alignment);
  let s = ts1(tid);
  let s2 = ts2(tid);
  bexec2_idx(tid); dreac2_idx(); ttask_idx();
  use crate::composed::spec::alignment::*;
  ts_am_state(s2, tid);
  assert(action_mediation_step(s, s2)) by {
    assert(new_operation_alignment(s, s2)) by {
      assert forall |t2: TaskId, i: int|
        is_new_task_operation(s, s2, t2, i) && is_reactor_operation(#[trigger] s2.task_logs[t2][i])
        implies exists |j: int| s.reactor_log.len() as int <= j < s2.reactor_log.len() &&
          succ_reactor_event_matches_task_operation(s2.reactor_log[j], s2.task_logs[t2][i]) by { assert(t2 == tid); }
    }
    assert(new_operation_uniqueness(s, s2)) by {
      assert forall |t1: TaskId, t2: TaskId, a1: int, a2: int, ri: int|
        #![trigger s2.task_logs[t1][a1], s2.task_logs[t2][a2], s2.reactor_log[ri]]
        is_new_task_operation(s, s2, t1, a1) && is_new_task_operation(s, s2, t2, a2) &&
        is_reactor_operation(s2.task_logs[t1][a1]) && is_reactor_operation(s2.task_logs[t2][a2]) &&
        s.reactor_log.len() as int <= ri < s2.reactor_log.len() &&
        succ_reactor_event_matches_task_operation(s2.reactor_log[ri], s2.task_logs[t1][a1]) &&
        succ_reactor_event_matches_task_operation(s2.reactor_log[ri], s2.task_logs[t2][a2])
        implies t1 == t2 && a1 == a2 by { assert(t1 == tid); }
    }
    assert(new_op_matches_only_new_reactor(s, s2)) by {
      assert forall |t2: TaskId, ti: int, ri: int|
        is_new_task_operation(s, s2, t2, ti) && is_reactor_operation(#[trigger] s2.task_logs[t2][ti]) &&
        0 <= ri < s2.reactor_log.len() &&
        succ_reactor_event_matches_task_operation(#[trigger] s2.reactor_log[ri], s2.task_logs[t2][ti])
        implies ri >= s.reactor_log.len() by { assert(t2 == tid); }
    }
    assert(reactor_outbound_has_task_operation(s, s2)) by {
      assert forall |j: int| #![trigger s2.reactor_log[j]]
        s.reactor_log.len() as int <= j < s2.reactor_log.len() &&
        is_task_initiated_reactor_event(s2.reactor_log[j])
        implies exists |t2: TaskId, ti: int| s2.task_logs.contains_key(t2) &&
          0 <= ti < s2.task_logs[t2].len() &&
          succ_reactor_event_matches_task_operation(s2.reactor_log[j], s2.task_logs[t2][ti]) by { dreac2_flags(j); }
    }
    assert(new_reactor_event_has_new_op(s, s2)) by {
      assert forall |j: int| #![trigger s2.reactor_log[j]]
        s.reactor_log.len() as int <= j < s2.reactor_log.len() &&
        is_task_initiated_reactor_event(s2.reactor_log[j])
        implies exists |t2: TaskId, ti: int| s2.task_logs.contains_key(t2) &&
          (if s.task_logs.contains_key(t2) { s.task_logs[t2].len() as int } else { 0int })
            <= ti < s2.task_logs[t2].len() &&
          succ_reactor_event_matches_task_operation(s2.reactor_log[j], s2.task_logs[t2][ti]) by { dreac2_flags(j); }
    }
  }
  ts2_obs_consistency(tid);
  ts2_park_alignment(tid);
}

// executor/queue env facts.
proof fn t_common_env_facts(s: ComposedState, tid: TID)
  requires
    (s.reactor_log == dreac1() && s.executor_log == bexec1(tid) &&
     s.task_logs == Map::<TaskId, ul::Log>::empty().insert(tid, ttask_pending()) &&
     s.injection_schedule == bsched(tid)) ||
    (s.reactor_log == dreac2() && s.executor_log == bexec2(tid) &&
     s.task_logs == Map::<TaskId, ul::Log>::empty().insert(tid, ttask_ready()) &&
     s.injection_schedule == bsched(tid)),
    get_max_queue_length(s) >= 1,
  ensures
    el::tid_unique(s.executor_log, tid),
    queue_length_bounded(s),
{
  let is1 = s.executor_log == bexec1(tid);
  bexec1_idx(tid); bexec2_idx(tid); ttask_idx();
  let l = s.executor_log;
  assert(el::tid_unique(l, tid)) by {
    assert forall |a: int, b: int| 0 <= a < b < l.len() &&
      el::is_pop_injection_at(l, a) && ee::get_pop_injection_task(l[a]) == Some(crate::executor::spec::types::TaskView { id: tid }) &&
      el::is_pop_injection_at(l, b) && ee::get_pop_injection_task(l[b]) == Some(crate::executor::spec::types::TaskView { id: tid })
      implies false by {
      if is1 { bexec1_flags(tid, a); bexec1_flags(tid, b); } else { bexec2_flags(tid, a); bexec2_flags(tid, b); }
    }
  }
  if is1 { bexec1_queue_len(tid); } else { bexec2_queue_len(tid); }
  assert(queue_length_bounded(s)) by {
    assert forall |i: int|
      #![trigger crate::executor::invariants::fifo_task_selection::fifo_queue_at(l, i)]
      0 <= i <= l.len() implies
      crate::executor::invariants::fifo_task_selection::fifo_queue_at(l, i).len() <= get_max_queue_length(s) by {
      if is1 { bexec1_queue_len(tid); } else { bexec2_queue_len(tid); }
    }
  }
}

proof fn ts1_env(tid: TID)
  requires
    get_max_queue_length(ts1(tid)) >= 1,
  ensures env_N(ts1(tid), tid, 2nat),
{
  let s = ts1(tid);
  bexec1_idx(tid); dreac1_idx(); ttask_idx();
  d_reac_env_facts(s, tid);
  t_common_env_facts(s, tid);
  assert(bounded_poll_count_here_with_bound(s, tid, 2nat)) by { bpoll_count_bexec1(tid); }
  assert(env_holds_at_state_core(s, tid));
  assert(end_to_end_env(s, tid));
  // Nobody woke the task yet, and only one tick (< cap + 1 = 3) has ended since its poll@4.
  assert(task_wake_queued_within(s, tid, 3nat)) by {
    reveal(task_wake_queued_within);
    crate::composed::proof::end_to_end::last_poll_idx_properties(s.executor_log, tid);
    assert(el::last_poll_idx_for_id(s.executor_log, tid) == 4);
    reveal_with_fuel(el::count_tick_ends_between, 4);
    assert(el::count_tick_ends_after(s.executor_log, 4) == 1);
  }
}

proof fn ts2_env(tid: TID)
  requires
    get_max_queue_length(ts2(tid)) >= 1,
  ensures env_N(ts2(tid), tid, 2nat),
{
  let s = ts2(tid);
  bexec2_idx(tid); dreac2_idx(); ttask_idx();
  d_reac_env_facts(s, tid);
  t_common_env_facts(s, tid);
  assert(bounded_poll_count_here_with_bound(s, tid, 2nat)) by {
    assert(el::is_poll_ready_for_id_at(s.executor_log, 10, tid));
    assert(crate::composed::spec::assumptions::task_polled_to_ready(s.executor_log, tid));
  }
  assert(env_holds_at_state_core(s, tid));
  assert(end_to_end_env(s, tid));
  assert(!el::last_poll_is_pending(s.executor_log, tid)) by {
    crate::composed::proof::end_to_end::last_poll_idx_properties(s.executor_log, tid);
    assert(el::is_poll_task_for_id_at(s.executor_log, 10, tid));
    assert(!el::is_poll_pending_for_id_at(s.executor_log, 10, tid));
  }
  crate::composed::proof::assumption_satisfiable::task_wake_queued_within_vacuous(s, tid, 3nat);
}

pub proof fn ts1_composed_progress(tid: TID)
  ensures
    composed_progress(crate::composed::proof::assumption_satisfiable::arrival_witness(tid), ts1(tid)),
{
  reveal(composed_progress);
  let s = crate::composed::proof::assumption_satisfiable::arrival_witness(tid);
  let s2 = ts1(tid);
  assert(el::is_prefix_of(s.executor_log, s2.executor_log)) by { assert(s.executor_log =~= s2.executor_log.subrange(0, 0)); }
  assert(rl::is_prefix_of(s.reactor_log, s2.reactor_log)) by { assert(s.reactor_log =~= s2.reactor_log.subrange(0, 0)); }
  assert(is_extension_of(s, s2));
  bexec1_exec_progress(tid);
  dreac1_reac_progress();
  ts1_cross(tid);
  assert(crate::composed::spec::progress::task_logs_preserve_utilities_inv(s, s2)) by {
    ttask_utilities_inv();
    assert forall |t2: TaskId| s2.task_logs.contains_key(t2) implies
      crate::utilities::invariants::wakeup_guarantee::utilities_inv(#[trigger] s2.task_logs[t2]) by {
      assert(t2 == tid && s2.task_logs[t2] == ttask_pending());
    }
  }
  crate::composed::spec::alignment::monotonic_alignment_holds_no_two_ops(s2);
  ts_am_state(s2, tid);
  crate::composed::proof::inhabitation_goal_wake::bpops_deliver(tid);
  // fired_wake_queued_step vacuous: no WakeTask in the reactor log at s.
  crate::composed::proof::assumption_satisfiable::no_waketask_no_fired_wake(s, s2);
  reveal(crate::composed::spec::wake_queues::deferred_drain_step);
  assert(crate::composed::spec::wake_queues::deferred_drain_step(s, s2)) by {
    assert forall |t2: TaskId, d: int|
      crate::composed::spec::wake_queues::in_deferred_queue(s, t2) &&
      s.executor_log.len() as int <= d < s2.executor_log.len() &&
      el::is_drain_deferred_at(s2.executor_log, d)
      implies el::task_id_in_drain_at(s2.executor_log, d, t2) by {
      assert(!s.task_logs.contains_key(t2));
    }
  }
}

pub proof fn ts2_composed_progress(tid: TID)
  ensures
    composed_progress(ts1(tid), ts2(tid)),
{
  reveal(composed_progress);
  let s = ts1(tid);
  let s2 = ts2(tid);
  bexec2_idx(tid); dreac2_idx(); ttask_idx(); bexec1_idx(tid);
  assert(el::is_prefix_of(s.executor_log, s2.executor_log)) by { assert(s.executor_log =~= s2.executor_log.subrange(0, 6)); }
  assert(rl::is_prefix_of(s.reactor_log, s2.reactor_log)) by { assert(s.reactor_log =~= s2.reactor_log.subrange(0, 4)); }
  assert(is_extension_of(s, s2)) by {
    assert(s.task_logs[tid] == ttask_pending() && s2.task_logs[tid] == ttask_ready());
    assert(crate::composed::spec::state::is_task_log_prefix(ttask_pending(), ttask_ready()));
  }
  bexec2_exec_progress(tid);
  dreac2_reac_progress();
  ts2_cross(tid);
  assert(crate::composed::spec::progress::task_logs_preserve_utilities_inv(s, s2)) by {
    ttask_utilities_inv();
    assert forall |t2: TaskId| s2.task_logs.contains_key(t2) implies
      crate::utilities::invariants::wakeup_guarantee::utilities_inv(#[trigger] s2.task_logs[t2]) by {
      assert(t2 == tid && s2.task_logs[t2] == ttask_ready());
    }
  }
  crate::composed::spec::alignment::monotonic_alignment_holds_no_two_ops(s2);
  ts_am_state(s2, tid);
  crate::composed::proof::inhabitation_goal_wake::bpops_deliver(tid);
  // reactor_wake vacuous (dreac1 no waketask), deferred vacuous (ttask no defer).
  // fired_wake_queued_step vacuous: no WakeTask in the reactor log at s.
  crate::composed::proof::assumption_satisfiable::no_waketask_no_fired_wake(s, s2);
  reveal(crate::composed::spec::wake_queues::deferred_drain_step);
  assert(crate::composed::spec::wake_queues::deferred_drain_step(s, s2)) by {
    assert forall |t2: TaskId, d: int|
      crate::composed::spec::wake_queues::in_deferred_queue(s, t2) &&
      s.executor_log.len() as int <= d < s2.executor_log.len() &&
      el::is_drain_deferred_at(s2.executor_log, d)
      implies el::task_id_in_drain_at(s2.executor_log, d, t2) by {
      // ttask_pending has no Defer ⟹ in_deferred_queue false ⟹ vacuous.
      assert(t2 == tid);
      assert(!crate::utilities::spec::log::has_defer_in_current_poll(
        s.task_logs[tid], (s.task_logs[tid].len() - 1) as int)) by {
        assert(s.task_logs[tid] == ttask_pending());
        assert forall |j: int| #![trigger ttask_pending()[j]] 0 <= j < ttask_pending().len() implies
          !ue::is_defer(ttask_pending()[j]) by { ttask_idx(); }
      }
    }
  }
}

// ============================================================================
// Anti-vacuity of the task-wake clause: tmid is a concrete state, bexec2 cut off after the
// park@9 of the second tick, where the premises of task_wake_queued_within(tmid, tid, 1)
// HOLD (it waits only for a task wake, last poll Pending @4, one tick end @5 since) and so
// does the conclusion: tid is in the runnable FIFO, since it joined in that park.
// ============================================================================

pub open spec fn texecmid(tid: TID) -> el::Log { bexec2(tid).subrange(0, 10) }

pub open spec fn tmid(tid: TID) -> ComposedState {
  ComposedState {
    executor_log: texecmid(tid),
    reactor_log: dreac1(),
    task_logs: Map::<TaskId, ul::Log>::empty().insert(tid, ttask_pending()),
    injection_schedule: bsched(tid),
  }
}

// The task's PassWaker@1 is in the current poll cycle at the last log index (2).
proof fn ttask_pending_pass_waker()
  ensures
    ul::has_pass_waker_in_current_poll(ttask_pending(), 2),
{
  ttask_idx();
  let tl = ttask_pending();
  assert(ul::find_last_poll_begin(tl, 0) == 0);
  assert(ul::find_last_poll_begin(tl, 1) == 0);
  assert(ul::find_last_poll_begin(tl, 2) == 0);
  assert(ul::current_poll_start(tl, 2) == 0);
  assert(ul::in_current_poll_cycle(tl, 1, 2));
  assert(ue::is_pass_waker(tl[1]));
}

#[verifier::rlimit(50)]
pub proof fn task_wake_queued_within_nonvacuous_witness(tid: TID)
  ensures
    task_wake_queued_within(tmid(tid), tid, 1nat),
    // the premises hold ...
    tmid(tid).task_logs.contains_key(tid),
    crate::composed::spec::wake_queues::waits_only_for_task_wake(tmid(tid).task_logs[tid]),
    el::last_poll_is_pending(tmid(tid).executor_log, tid),
    el::count_tick_ends_after(tmid(tid).executor_log,
      el::last_poll_idx_for_id(tmid(tid).executor_log, tid)) >= 1,
    // ... and so does the conclusion.
    crate::composed::spec::wake_queues::in_run_queue(tmid(tid).executor_log, tid),
{
  let s = tmid(tid);
  let l = s.executor_log;
  bexec2_idx(tid); bexec1_idx(tid); ttask_idx();
  ttask_pending_pass_waker();
  assert(el::is_poll_pending_for_id_at(l, 4, tid));
  crate::composed::proof::end_to_end::last_poll_idx_properties(l, tid);
  let q = el::last_poll_idx_for_id(l, tid);
  assert(q == 4) by {
    if q != 4 { bexec2_flags(tid, q); assert(el::is_poll_task_for_id_at(l, 4, tid)); }
  }
  crate::executor::proof::bounded_drain_poll::count_includes_tick_end_at(l, 4, 10, 5);
  let joined = seq![tid];
  assert(ee::get_joined(l[9]) == joined && joined[0] == tid);
  assert(el::task_joins_at(l, 9, tid));
  crate::composed::proof::end_to_end::joining_adds_tid_to_queue(l, tid, 9);
  assert(crate::composed::spec::wake_queues::in_run_queue(l, tid));
  reveal(task_wake_queued_within);
}

pub proof fn t_domain_inhabited(tid: TaskId)
  requires
    get_max_queue_length(ts1(tid)) >= 1,
  ensures
    crate::composed::proof::assumption_satisfiable::ete_reachable_N(
      crate::composed::proof::assumption_satisfiable::arrival_witness(tid), ts2(tid), 2nat, 2nat, tid),
    crate::composed::spec::contract::end_to_end_response(ts2(tid), tid),
    !crate::composed::spec::contract::end_to_end_trigger(
      crate::composed::proof::assumption_satisfiable::arrival_witness(tid), tid),
    !crate::composed::spec::contract::end_to_end_response(
      crate::composed::proof::assumption_satisfiable::arrival_witness(tid), tid),
{
  let s0 = crate::composed::proof::assumption_satisfiable::arrival_witness(tid);
  let s1 = ts1(tid);
  let s2 = ts2(tid);
  bexec2_idx(tid);
  assert(get_max_queue_length(s2) == get_max_queue_length(s1));
  assert(get_max_queue_length(s0) == get_max_queue_length(s1));
  crate::composed::proof::inhabitation_goal_wake::bs0_env(tid);
  ts1_env(tid); ts2_env(tid);
  ts1_composed_progress(tid); ts2_composed_progress(tid);
  let progress = crate::composed::spec::progress::composed_module_spec().progress;
  let env = |x: ComposedState, t2: TaskId| env_N(x, t2, 2nat);
  let trace: Seq<ComposedState> = seq![s0, s1, s2];
  assert(crate::framework::module_spec::is_valid_trace(progress, trace)) by {
    assert forall |i: int| 0 <= i < trace.len() - 1 implies progress(#[trigger] trace[i], trace[i + 1]) by {
      if i == 0 { assert((progress)(s0, s1)); } else { assert(i == 1); assert((progress)(s1, s2)); }
    }
  }
  assert(crate::framework::module_spec::env_holds_along(progress, trace, env, tid)) by {
    assert forall |i: int| 0 <= i < trace.len() implies #[trigger] env(trace[i], tid) by {
      if i == 0 { } else if i == 1 { } else { assert(i == 2); }
    }
  }
  assert(crate::framework::module_spec::env_progress_n(progress, s0, s2, 2nat, env, tid)) by {
    assert(trace.len() == 2nat + 1 && trace.first() == s0 && trace.last() == s2 &&
      crate::framework::module_spec::is_valid_trace(progress, trace) &&
      crate::framework::module_spec::env_holds_along(progress, trace, env, tid));
  }
  assert(crate::composed::spec::contract::end_to_end_response(s2, tid)) by {
    assert(el::is_poll_ready_for_id_at(s2.executor_log, 10, tid));
  }
  assert(!crate::composed::spec::contract::end_to_end_trigger(s0, tid)) by {
    assert forall |i: int| #![trigger s0.executor_log[i]] 0 <= i < s0.executor_log.len() implies false by {}
  }
  assert(!crate::composed::spec::contract::end_to_end_response(s0, tid)) by {
    assert forall |i: int| #![trigger s0.executor_log[i]] 0 <= i < s0.executor_log.len() implies false by {}
  }
}

}
