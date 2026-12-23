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
use crate::reactor::spec::types::{IoResultView, ResourceIdView};
use crate::utilities::spec::events as ue;
use crate::utilities::spec::log as ul;
#[cfg(verus_keep_ghost)]
use crate::composed::proof::inhabitation_goal_wake::{RID, WK, bexec1, bsched, bexec1_idx,
  bexec1_exec_progress, bpoll_count_bexec1, bexec_injected, bs0_env};
#[cfg(verus_keep_ghost)]
use crate::composed::proof::inhabitation_goal_taskwake::UID;
#[cfg(verus_keep_ghost)]
use crate::composed::proof::inhabitation_budget::{bidle_tick, bpark_cycle, bidle_tick_idx,
  exec_inv_append_idle, injected_append_none, no_sw_find_last_none};
#[cfg(verus_keep_ghost)]
use crate::composed::proof::assumption_satisfiable::{env_N, arrival_witness, ete_reachable_N,
  bounded_poll_count_here_with_bound, io_ready_forward_here, io_assumption_here,
  contract_io_assumption_here, end_to_end_env, env_holds_at_state_core,
  wakes_queued_within_vacuous, wakes_queued_within_nothing_fired};
#[cfg(verus_keep_ghost)]
use crate::composed::spec::wake_queues::{in_run_queue, own_wake_fired_at, fired_wake_queued_within};
#[cfg(verus_keep_ghost)]
use crate::composed::spec::assumptions::{timer_deadline_gap_bounded, timer_resources_remain_active,
  queue_length_bounded, get_max_timer_deadline_gap, get_max_queue_length, count_polls_for_tid};
#[cfg(verus_keep_ghost)]
use crate::executor::invariants::fifo_task_selection::fifo_queue_at;

verus! {

// ============================================================================
// Receive with timeout that times out: the task passes its waker and registers a
// timer (deadline 3). Nobody wakes it through the waker; an idle tick passes;
// the timer fires at tick 3. cap = 2.
// ============================================================================

// Reactor log of all three ticks; earlier states hold its prefixes of length 5 and 9.
pub open spec fn rreac() -> rl::Log {
  seq![
    re::ReactorEvent::Inbound(re::InboundCall::RegisterTimer {
      deadline: 3int, waker: WK(), result: Some(IoResultView::Ok(RID())),
    })] + bpark_cycle(1) + bpark_cycle(2) + seq![
    bpark_cycle(3)[0], bpark_cycle(3)[1], bpark_cycle(3)[2],
    re::ReactorEvent::Outbound(re::OutboundCall::WakeTask { waker: WK(), source_rid: RID() }),
    bpark_cycle(3)[3],
  ]
}

pub open spec fn rtick3(tid: TID) -> el::Log {
  seq![
    bidle_tick()[0], bidle_tick()[1], bidle_tick()[2], bidle_tick()[3], bidle_tick()[4],
    ee::ExecutorEvent::Outbound(ee::OutboundCall::Drain {
      source: ee::DrainSource::TaskWake, task_ids: seq![tid],
    }),
    ee::ExecutorEvent::Outbound(ee::OutboundCall::PollTask {
      task_id: tid, task: None, result: crate::executor::spec::types::PollResult::Ready(()),
    }),
    bidle_tick()[6],
  ]
}

// Executor log of all three ticks; earlier states hold its prefixes of length 8, 15 and 21.
pub open spec fn rexec(tid: TID) -> el::Log {
  bexec1(tid) + bidle_tick() + rtick3(tid)
}

pub open spec fn rtask_pending() -> ul::Log {
  seq![
    ue::UtilityEvent::Inbound(ue::InboundCall::Poll { result: None }),
    ue::UtilityEvent::Outbound(ue::OutboundCall::PassWaker { uid: UID() }),
    ue::UtilityEvent::Outbound(ue::OutboundCall::RegisterTimer { resource_id: RID(), deadline: 3nat }),
    ue::UtilityEvent::Inbound(ue::InboundCall::Poll { result: Some(ue::PollResult::Pending) }),
  ]
}

pub open spec fn rtask_ready() -> ul::Log {
  rtask_pending() + seq![
    ue::UtilityEvent::Inbound(ue::InboundCall::Poll { result: None }),
    ue::UtilityEvent::Inbound(ue::InboundCall::Poll { result: Some(ue::PollResult::Ready) }),
  ]
}

pub open spec fn rst(tid: TID, en: int, rn: int, tl: ul::Log) -> ComposedState {
  ComposedState {
    executor_log: rexec(tid).subrange(0, en),
    reactor_log: rreac().subrange(0, rn),
    task_logs: Map::<TaskId, ul::Log>::empty().insert(tid, tl),
    injection_schedule: bsched(tid),
  }
}

pub open spec fn rs1(tid: TID) -> ComposedState { rst(tid, 8, 5, rtask_pending()) }
pub open spec fn rs2(tid: TID) -> ComposedState { rst(tid, 15, 9, rtask_pending()) }
pub open spec fn rs3(tid: TID) -> ComposedState { rst(tid, 23, 14, rtask_ready()) }
pub open spec fn rmid(tid: TID) -> ComposedState { rst(tid, 21, 14, rtask_pending()) }

// ============================================================================
// Index facts
// ============================================================================

proof fn rexec_idx(tid: TID)
  ensures
    rexec(tid).len() == 23,
    rexec(tid).subrange(0, 23) == rexec(tid),
    rexec(tid).subrange(0, 8) == bexec1(tid),
    rexec(tid).subrange(0, 15) == bexec1(tid) + bidle_tick(),
    forall |k: int| #![trigger rexec(tid)[k]] 0 <= k < 8 ==> rexec(tid)[k] == bexec1(tid)[k],
    forall |k: int| #![trigger rexec(tid)[k]] 8 <= k < 15 ==> rexec(tid)[k] == bidle_tick()[k - 8],
    forall |k: int| #![trigger rexec(tid)[k]] 15 <= k < 23 ==> rexec(tid)[k] == rtick3(tid)[k - 15],
    forall |k: int| #![trigger el::is_tick_begin_at(rexec(tid), k)]
      el::is_tick_begin_at(rexec(tid), k) <==> (k == 0 || k == 8 || k == 15),
    forall |k: int| #![trigger el::is_tick_end_at(rexec(tid), k)]
      el::is_tick_end_at(rexec(tid), k) <==> (k == 7 || k == 14 || k == 22),
    forall |k: int| #![trigger el::is_park_at(rexec(tid), k)]
      el::is_park_at(rexec(tid), k) <==> (k == 4 || k == 12 || k == 19),
    forall |k: int| #![trigger el::is_pop_injection_at(rexec(tid), k)]
      el::is_pop_injection_at(rexec(tid), k) <==> (k == 1 || k == 9 || k == 16),
    forall |k: int| #![trigger el::is_poll_task_at(rexec(tid), k)]
      el::is_poll_task_at(rexec(tid), k) <==> (k == 6 || k == 21),
    forall |k: int| #![trigger el::is_drain_task_wake_at(rexec(tid), k)]
      el::is_drain_task_wake_at(rexec(tid), k) <==> (k == 3 || k == 5 || k == 11 || k == 13 || k == 18 || k == 20),
    forall |k: int| #![trigger el::is_drain_task_wake_at(rexec(tid), k)]
      k <= 18 && el::is_drain_task_wake_at(rexec(tid), k) ==> !el::task_id_in_drain_at(rexec(tid), k, tid),
{
  bexec1_idx(tid); bidle_tick_idx();
  let l = rexec(tid);
  assert(l.subrange(0, 23) =~= l);
  assert(l.subrange(0, 8) =~= bexec1(tid));
  assert(l.subrange(0, 15) =~= bexec1(tid) + bidle_tick());
  assert forall |k: int| 0 <= k < 23 implies
    (el::is_tick_begin_at(l, k) <==> (k == 0 || k == 8 || k == 15)) &&
    (el::is_tick_end_at(l, k) <==> (k == 7 || k == 14 || k == 22)) &&
    (el::is_park_at(l, k) <==> (k == 4 || k == 12 || k == 19)) &&
    (el::is_pop_injection_at(l, k) <==> (k == 1 || k == 9 || k == 16)) &&
    (el::is_poll_task_at(l, k) <==> (k == 6 || k == 21)) &&
    (el::is_drain_task_wake_at(l, k) <==> (k == 3 || k == 5 || k == 11 || k == 13 || k == 18 || k == 20)) &&
    (k <= 18 && el::is_drain_task_wake_at(l, k) ==> !el::task_id_in_drain_at(l, k, tid)) by {
    if k < 8 {
      assert(l[k] == bexec1(tid)[k]);
      if k == 0 {} else if k == 1 {} else if k == 2 {} else if k == 3 {} else if k == 4 {}
      else if k == 5 {} else if k == 6 {} else {}
    } else if k < 15 {
      assert(l[k] == bidle_tick()[k - 8]);
      if k == 8 {} else if k == 9 {} else if k == 10 {} else if k == 11 {} else if k == 12 {}
      else if k == 13 {} else {}
    } else {
      assert(l[k] == rtick3(tid)[k - 15]);
      if k == 15 {} else if k == 16 {} else if k == 17 {} else if k == 18 {} else if k == 19 {}
      else if k == 20 {} else if k == 21 {} else {}
    }
  }
}

proof fn rexec_queue(tid: TID)
  ensures
    forall |i: int| 0 <= i <= 23 ==> #[trigger] fifo_queue_at(rexec(tid), i) =~=
      (if 2 <= i <= 6 || i == 21 { seq![tid] } else { Seq::<TID>::empty() }),
{
  let l = rexec(tid);
  rexec_idx(tid); bexec1_idx(tid); bidle_tick_idx();
  assert(fifo_queue_at(l, 0) =~= Seq::<TID>::empty());
  assert(fifo_queue_at(l, 1) =~= Seq::<TID>::empty());
  assert(fifo_queue_at(l, 2) =~= seq![tid]);
  assert(fifo_queue_at(l, 3) =~= seq![tid]);
  assert(fifo_queue_at(l, 4) =~= seq![tid]);
  assert(fifo_queue_at(l, 5) =~= seq![tid]);
  assert(fifo_queue_at(l, 6) =~= seq![tid]);
  assert(fifo_queue_at(l, 7) =~= Seq::<TID>::empty());
  assert(fifo_queue_at(l, 8) =~= Seq::<TID>::empty());
  assert(fifo_queue_at(l, 9) =~= Seq::<TID>::empty());
  assert(fifo_queue_at(l, 10) =~= Seq::<TID>::empty());
  assert(fifo_queue_at(l, 11) =~= Seq::<TID>::empty());
  assert(fifo_queue_at(l, 12) =~= Seq::<TID>::empty());
  assert(fifo_queue_at(l, 13) =~= Seq::<TID>::empty());
  assert(fifo_queue_at(l, 14) =~= Seq::<TID>::empty());
  assert(fifo_queue_at(l, 15) =~= Seq::<TID>::empty());
  assert(fifo_queue_at(l, 16) =~= Seq::<TID>::empty());
  assert(fifo_queue_at(l, 17) =~= Seq::<TID>::empty());
  assert(fifo_queue_at(l, 18) =~= Seq::<TID>::empty());
  assert(fifo_queue_at(l, 19) =~= Seq::<TID>::empty());
  assert(fifo_queue_at(l, 20) =~= Seq::<TID>::empty());
  assert(fifo_queue_at(l, 21) =~= seq![tid]);
  assert(fifo_queue_at(l, 22) =~= Seq::<TID>::empty());
  assert(fifo_queue_at(l, 23) =~= Seq::<TID>::empty());
  assert forall |i: int| 0 <= i <= 23 implies #[trigger] fifo_queue_at(l, i) =~=
    (if 2 <= i <= 6 || i == 21 { seq![tid] } else { Seq::<TID>::empty() }) by {
    if i == 0 {} else if i == 1 {} else if i == 2 {} else if i == 3 {} else if i == 4 {} else if i == 5 {} else if i == 6 {} else if i == 7 {} else if i == 8 {} else if i == 9 {} else if i == 10 {} else if i == 11 {} else if i == 12 {} else if i == 13 {} else if i == 14 {} else if i == 15 {} else if i == 16 {} else if i == 17 {} else if i == 18 {} else if i == 19 {} else if i == 20 {} else if i == 21 {} else if i == 22 {} else if i == 23 {}
  }
}

// Queue of every prefix of rexec.
proof fn rprefix_queue(tid: TID, en: int, i: int)
  requires 0 <= i <= en <= 23,
  ensures fifo_queue_at(rexec(tid).subrange(0, en), i) =~=
    (if 2 <= i <= 6 || i == 21 { seq![tid] } else { Seq::<TID>::empty() }),
{
  rexec_idx(tid); rexec_queue(tid);
  crate::executor::proof::prefix_monotonicity::fifo_queue_at_prefix_equals(
    rexec(tid).subrange(0, en), rexec(tid), i);
}

#[verifier::rlimit(100)]
proof fn rexec_inv(tid: TID)
  ensures
    crate::executor::invariants::executor_inv(rexec(tid)),
{
  let l = rexec(tid);
  rexec_idx(tid); rexec_queue(tid); bexec1_idx(tid);
  let p_fifo = crate::executor::invariants::fifo_task_selection::fifo_task_selection();
  assert(crate::framework::action_safety::action_safety_satisfied(p_fifo, l)) by {
    assert forall |i: int| #[trigger] (p_fifo.acceptance)(l, i) implies (p_fifo.validity)(l, i) by {
      assert(el::is_poll_task_at(l, i));
      if i == 6 { assert(crate::executor::invariants::fifo_task_selection::is_fifo_head_at(l, 6, tid)); }
      else { assert(crate::executor::invariants::fifo_task_selection::is_fifo_head_at(l, 21, tid)); }
    }
  }
  let p_vtp = crate::executor::invariants::valid_task_polling::valid_task_polling();
  assert(crate::framework::action_safety::action_safety_satisfied(p_vtp, l)) by {
    assert forall |i: int| #[trigger] (p_vtp.acceptance)(l, i) implies (p_vtp.validity)(l, i) by {
      assert(el::is_poll_task_at(l, i));
      assert(el::is_pop_injection_at(l, 1) && ee::get_pop_injection_task(l[1]).unwrap().id == tid);
      assert(crate::executor::invariants::valid_task_polling::tid_was_injected_before(l, i, tid));
      assert(!crate::executor::invariants::valid_task_polling::tid_returned_ready_before(l, i, tid)) by {
        assert forall |j: int| 0 <= j < i implies
          !(el::is_poll_task_at(l, j) && ee::get_poll_task_id(l[j]) == tid
            && ee::get_poll_result(l[j]) == crate::executor::spec::types::PollResult::Ready(())) by {
          if el::is_poll_task_at(l, j) { assert(j == 6); assert(l[6] == bexec1(tid)[6]); }
        }
      }
      assert(!crate::executor::invariants::valid_task_polling::tid_is_invalid(l, i, tid));
    }
  }
  let p = crate::executor::invariants::tick_has_park::tick_has_park();
  assert(crate::framework::action_safety::action_safety_satisfied(p, l)) by {
    assert forall |i: int| #[trigger] (p.acceptance)(l, i) implies (p.validity)(l, i) by {
      assert(el::is_tick_end_at(l, i));
      let j: int = if i == 7 { 4 } else if i == 14 { 12 } else { 19 };
      assert(0 <= j < i && el::is_park_at(l, j));
      assert forall |k: int| j < k < i implies !#[trigger] el::is_tick_begin_at(l, k) by {}
    }
  }
  let p = crate::executor::invariants::tick_has_pop_injection::tick_has_pop_injection();
  assert(crate::framework::action_safety::action_safety_satisfied(p, l)) by {
    assert forall |i: int| #[trigger] (p.acceptance)(l, i) implies (p.validity)(l, i) by {
      assert(el::is_tick_end_at(l, i));
      let j: int = if i == 7 { 1 } else if i == 14 { 9 } else { 16 };
      assert(0 <= j < i && el::is_pop_injection_at(l, j));
      assert forall |k: int| j < k < i implies !#[trigger] el::is_tick_begin_at(l, k) by {}
    }
  }
  let p = crate::executor::invariants::tick_has_drain_deferred::tick_has_drain_deferred();
  assert(crate::framework::action_safety::action_safety_satisfied(p, l)) by {
    assert forall |i: int| #[trigger] (p.acceptance)(l, i) implies (p.validity)(l, i) by {
      assert(el::is_tick_end_at(l, i));
      let j: int = if i == 7 { 2 } else if i == 14 { 10 } else { 17 };
      assert(0 <= j < i && el::is_drain_deferred_at(l, j));
      assert forall |k: int| j < k < i implies !#[trigger] el::is_tick_begin_at(l, k) by {}
    }
  }
  let p = crate::executor::invariants::tick_has_drain_task_wake::tick_has_drain_task_wake();
  assert(crate::framework::action_safety::action_safety_satisfied(p, l)) by {
    assert forall |i: int| #[trigger] (p.acceptance)(l, i) implies (p.validity)(l, i) by {
      assert(el::is_tick_end_at(l, i));
      let j: int = if i == 7 { 3 } else if i == 14 { 11 } else { 18 };
      assert(0 <= j < i && el::is_drain_task_wake_at(l, j));
      assert forall |k: int| j < k < i implies !#[trigger] el::is_tick_begin_at(l, k) by {}
    }
  }
  let pw = crate::executor::invariants::park_drain_task_wake::park_drain_task_wake();
  assert(crate::framework::local_liveness::local_liveness_satisfied(pw, l)) by {
    assert forall |i: int| #[trigger] (pw.acceptance)(l, i) implies
      exists |j: int| #![trigger (pw.fulfillment)(l, i, j)]
        j > i && (pw.fulfillment)(l, i, j) && (pw.timely)(l, i, j) by {
      assert(el::is_park_at(l, i));
      let j = i + 1;
      assert(el::is_drain_task_wake_at(l, j));
      assert(j > i && (pw.fulfillment)(l, i, j) && (pw.timely)(l, i, j));
    }
  }
  let pt = crate::executor::invariants::tick_polls_if_runnable::tick_polls_if_runnable();
  assert(crate::framework::local_liveness::local_liveness_satisfied(pt, l)) by {
    assert forall |i: int| #[trigger] (pt.acceptance)(l, i) implies
      exists |j: int| #![trigger (pt.fulfillment)(l, i, j)]
        j > i && (pt.fulfillment)(l, i, j) && (pt.timely)(l, i, j) by {
      assert(el::is_tick_begin_at(l, i));
      assert(fifo_queue_at(l, i).len() == 0);
    }
  }
}

proof fn rexec_progress(tid: TID)
  ensures
    crate::executor::executor_progress(rexec(tid).subrange(0, 0), rexec(tid).subrange(0, 8)),
    crate::executor::executor_progress(rexec(tid).subrange(0, 8), rexec(tid).subrange(0, 15)),
    crate::executor::executor_progress(rexec(tid).subrange(0, 15), rexec(tid)),
{
  let l = rexec(tid);
  rexec_idx(tid);
  assert(l.subrange(0, 0) =~= Seq::<ee::ExecutorEvent>::empty());
  bexec1_exec_progress(tid);
  let l1 = l.subrange(0, 8);
  let l2 = l.subrange(0, 15);
  assert(fifo_queue_at(l1, 8) =~= Seq::<TID>::empty()) by { rprefix_queue(tid, 8, 8); }
  exec_inv_append_idle(l1);
  rexec_inv(tid);
  assert(l1 =~= l2.subrange(0, 8));
  assert(l2 =~= l.subrange(0, 15));
  assert(crate::executor::is_complete_tick_cycle(l2, 8, 15)) by {
    assert(el::is_tick_begin_at(l, 8));
    assert(el::is_tick_end_at(l, 14));
    assert forall |k: int| 8 < k < 14 implies
      !#[trigger] el::is_tick_begin_at(l2, k) && !el::is_tick_end_at(l2, k) by {
      assert(!el::is_tick_begin_at(l, k) && !el::is_tick_end_at(l, k));
    }
  }
  assert(crate::executor::is_complete_tick_cycle(l, 15, 23)) by {
    assert(el::is_tick_begin_at(l, 15));
    assert(el::is_tick_end_at(l, 22));
    assert forall |k: int| 15 < k < 22 implies
      !#[trigger] el::is_tick_begin_at(l, k) && !el::is_tick_end_at(l, k) by {}
  }
}

// Injection, last poll and poll count of the prefixes.
proof fn rexec_facts(tid: TID, en: int)
  requires en == 8 || en == 15 || en == 21 || en == 23,
  ensures
    crate::executor::spec::injection_schedule::pops_deliver_schedule(
      rexec(tid).subrange(0, en), bsched(tid)),
    el::last_poll_idx_for_id(rexec(tid).subrange(0, en), tid) == (if en < 23 { 6int } else { 21int }),
    el::last_poll_is_pending(rexec(tid).subrange(0, en), tid) == (en < 23),
    el::has_poll_for_id(rexec(tid).subrange(0, en), tid),
    el::tid_unique(rexec(tid).subrange(0, en), tid),
{
  use crate::executor::spec::injection_schedule::*;
  let l = rexec(tid).subrange(0, en);
  rexec_idx(tid); bexec1_idx(tid); bidle_tick_idx(); bexec_injected(tid);
  let t = l.subrange(8, en);
  assert(l =~= bexec1(tid) + t);
  assert forall |p: int| 0 <= p < t.len() implies
    !(ee::is_pop_injection(#[trigger] t[p]) && ee::get_pop_injection_task(t[p]).is_some()) by {
    assert(t[p] == rexec(tid)[p + 8]);
    if p < 7 { assert(t[p] == bidle_tick()[p]); } else { assert(t[p] == rtick3(tid)[p - 7]); }
  }
  injected_append_none(bexec1(tid), t);
  assert(injected_tasks(l) =~= bsched(tid).subrange(0, 1));
  assert(is_task_prefix(injected_tasks(l), bsched(tid)));
  let p: int = if en < 23 { 6 } else { 21 };
  assert(el::is_poll_task_at(rexec(tid), p));
  assert(el::is_poll_task_for_id_at(l, p, tid));
  crate::composed::proof::end_to_end::last_poll_idx_properties(l, tid);
  let q = el::last_poll_idx_for_id(l, tid);
  assert(el::is_poll_task_at(rexec(tid), q));
  assert(q == p);
  assert(el::is_poll_pending_for_id_at(l, p, tid) == (en < 23));
  assert(el::tid_unique(l, tid)) by {
    assert forall |a: int, b: int| 0 <= a < b < l.len() &&
      el::is_pop_injection_at(l, a) && ee::get_pop_injection_task(l[a]) == Some(crate::executor::spec::types::TaskView { id: tid }) &&
      el::is_pop_injection_at(l, b) && ee::get_pop_injection_task(l[b]) == Some(crate::executor::spec::types::TaskView { id: tid })
      implies false by {
      assert(el::is_pop_injection_at(rexec(tid), a) && el::is_pop_injection_at(rexec(tid), b));
      assert(rexec(tid)[9] == bidle_tick()[1]);
      assert(rexec(tid)[16] == rtick3(tid)[1]);
    }
  }
}

proof fn rreac_flags(n: int)
  requires n == 5 || n == 9 || n == 14,
  ensures ({
    let l = rreac().subrange(0, n);
    &&& l.len() == n
    &&& rl::is_succ_register_timer_at(l, 0)
    &&& re::get_register_timer_rid(l[0]) == RID()
    &&& re::get_register_timer_deadline(l[0]) == 3
    &&& re::get_register_timer_waker(l[0]) == WK()
    &&& n == 14 ==> re::get_wake_task_source_rid(l[12]) == RID() && re::get_wake_task_waker(l[12]) == WK()
    &&& forall |j: int| #![trigger rl::is_succ_register_timer_at(l, j)] rl::is_succ_register_timer_at(l, j) <==> j == 0
    &&& forall |j: int| #![trigger rl::is_wake_task_at(l, j)] rl::is_wake_task_at(l, j) <==> (n == 14 && j == 12)
    &&& forall |j: int| #![trigger rl::is_park_begin_at(l, j)]
          rl::is_park_begin_at(l, j) <==> 0 <= j < n && (j == 1 || j == 5 || j == 9)
    &&& forall |j: int| #![trigger rl::is_park_end_at(l, j)]
          rl::is_park_end_at(l, j) <==> 0 <= j < n && (j == 4 || j == 8 || j == 13)
    &&& forall |j: int| #![trigger rl::is_get_current_time_at(l, j)]
          rl::is_get_current_time_at(l, j) <==> 0 <= j < n && (j == 2 || j == 6 || j == 10)
    &&& forall |j: int| #![trigger rl::is_get_current_time_at(l, j)]
          rl::is_get_current_time_at(l, j) ==> re::get_current_timestamp(l[j]) == (j + 2) / 4
    &&& forall |j: int| !#[trigger] rl::is_deregister_timer_at(l, j)
    &&& forall |j: int| !#[trigger] rl::io_syscall_registered_at(l, j)
    &&& forall |j: int| !#[trigger] rl::io_syscall_register_at(l, j)
    &&& forall |j: int| !#[trigger] rl::io_syscall_deregistered_at(l, j)
    &&& forall |j: int| !#[trigger] rl::is_succ_set_waker_at(l, j)
    &&& forall |j: int| !#[trigger] rl::is_set_waker_at(l, j)
    &&& forall |j: int| !#[trigger] rl::is_io_event_ready_at(l, j)
  }),
{
  let l = rreac().subrange(0, n);
  assert forall |j: int| 0 <= j < n implies
    (rl::is_succ_register_timer_at(l, j) <==> j == 0) &&
    (rl::is_wake_task_at(l, j) <==> (n == 14 && j == 12)) &&
    (rl::is_park_begin_at(l, j) <==> (j == 1 || j == 5 || j == 9)) &&
    (rl::is_park_end_at(l, j) <==> (j == 4 || j == 8 || j == 13)) &&
    (rl::is_get_current_time_at(l, j) <==> (j == 2 || j == 6 || j == 10)) &&
    (rl::is_get_current_time_at(l, j) ==> re::get_current_timestamp(l[j]) == (j + 2) / 4) &&
    !rl::is_deregister_timer_at(l, j) && !rl::io_syscall_registered_at(l, j) &&
    !rl::io_syscall_register_at(l, j) && !rl::io_syscall_deregistered_at(l, j) &&
    !rl::is_succ_set_waker_at(l, j) && !rl::is_set_waker_at(l, j) &&
    !rl::is_io_event_ready_at(l, j) by {
    assert(l[j] == rreac()[j]);
    if j == 0 {} else if j == 1 {} else if j == 2 {} else if j == 3 {} else if j == 4 {} else if j == 5 {} else if j == 6 {} else if j == 7 {} else if j == 8 {} else if j == 9 {} else if j == 10 {} else if j == 11 {} else if j == 12 {} else if j == 13 {}
  }
}

// Before tick 3 no clock reading reaches the deadline.
proof fn rno_timeout(n: int, start: int)
  requires n == 5 || n == 9, 0 <= start <= n,
  ensures crate::reactor::invariants::wake_on_expired::find_first_timeout_point_from(
    rreac().subrange(0, n), 0, start) == -1,
  decreases n - start,
{
  let l = rreac().subrange(0, n);
  rreac_flags(n);
  if start < n {
    assert(!crate::reactor::invariants::wake_on_expired::has_timeout_point_at(l, 0, start));
    rno_timeout(n, start + 1);
  }
}

#[verifier::rlimit(100)]
proof fn rreac_inv(n: int)
  requires n == 5 || n == 9 || n == 14,
  ensures
    crate::reactor::invariants::reactor_inv(rreac().subrange(0, n)),
{
  let l = rreac().subrange(0, n);
  rreac_flags(n);
  let p_pht = crate::reactor::invariants::park_has_timestamp::park_has_timestamp();
  let p_ppo = crate::reactor::invariants::park_poll_once::park_poll_once();
  assert forall |i: int| rl::is_park_end_at(l, i) implies
    #[trigger] crate::reactor::invariants::park_has_timestamp::has_get_current_time_in_park(l, i) &&
    crate::reactor::invariants::park_poll_once::has_exactly_one_poll_events_in_park(l, i) by {
    let s = i - 3 - (if i == 13 { 1int } else { 0int });
    reveal_with_fuel(rl::current_park_start, 6);
    assert(rl::current_park_start(l, i) == s) by {
      assert(rl::is_park_begin_at(l, s));
      if i == 4 {} else if i == 8 {} else { assert(i == 13); }
    }
    assert(rl::is_get_current_time_at(l, s + 1));
    reveal_with_fuel(crate::reactor::invariants::park_poll_once::count_poll_events_in_range, 6);
    assert(l[s] == rreac()[s] && l[s + 1] == rreac()[s + 1] && l[s + 2] == rreac()[s + 2]
      && l[s + 3] == rreac()[s + 3] && l[i] == rreac()[i]);
    if i == 4 {} else if i == 8 {} else {}
  }
  assert(crate::framework::action_safety::action_safety_satisfied(p_pht, l)) by {
    assert forall |i: int| #[trigger] (p_pht.acceptance)(l, i) implies (p_pht.validity)(l, i) by {
      assert(rl::is_park_end_at(l, i));
    }
  }
  assert(crate::framework::action_safety::action_safety_satisfied(p_ppo, l)) by {
    assert forall |i: int| #[trigger] (p_ppo.acceptance)(l, i) implies (p_ppo.validity)(l, i) by {
      assert(rl::is_park_end_at(l, i));
      assert(crate::reactor::invariants::park_has_timestamp::has_get_current_time_in_park(l, i));
    }
  }
  let p_tdf = crate::reactor::invariants::timer_deadline_future::timer_deadline_future();
  assert(crate::framework::action_safety::action_safety_satisfied(p_tdf, l)) by {
    assert forall |i: int| #[trigger] (p_tdf.acceptance)(l, i) implies (p_tdf.validity)(l, i) by {
      assert(rl::is_succ_register_timer_at(l, i));
      assert(rl::max_timestamp_up_to(l, 0) == 0);
    }
  }
  let p_tru = crate::reactor::invariants::timer_reg_uniqueness::timer_reg_uniqueness();
  assert(crate::framework::action_safety::action_safety_satisfied(p_tru, l)) by {
    assert forall |i: int| #[trigger] (p_tru.acceptance)(l, i) implies (p_tru.validity)(l, i) by {
      assert(rl::is_succ_register_timer_at(l, i));
      crate::reactor::invariants::timer_reg_uniqueness::intro_no_prior_timer_registration(l, RID(), 0);
    }
  }
  let p_tid = crate::reactor::invariants::timer_io_disjoint::timer_io_disjoint_at_timer();
  assert(crate::framework::action_safety::action_safety_satisfied(p_tid, l)) by {
    assert forall |i: int| #[trigger] (p_tid.acceptance)(l, i) implies (p_tid.validity)(l, i) by {
      assert(rl::is_succ_register_timer_at(l, i));
      crate::reactor::invariants::timer_io_disjoint::intro_no_io_syscall_registration_with_rid(l, RID(), 0);
    }
  }
  if n == 14 {
    assert(rl::timer_active_at(l, 0, 12)) by {
      assert forall |m: int| 0 < m < 12 implies !rl::timer_retired_at(l, RID(), m) by {
        if rl::timer_retired_at(l, RID(), m) {
          rl::reveal_timer_retired_implies(l, RID(), m);
          assert(!rl::is_wake_task_at(l, m));
          assert(!rl::is_deregister_timer_at(l, m));
        }
      }
    }
  }
  let p_twv = crate::reactor::invariants::timer_waker_validity::timer_waker_validity();
  assert(crate::framework::action_safety::action_safety_satisfied(p_twv, l)) by {
    assert forall |i: int| #[trigger] (p_twv.acceptance)(l, i) implies (p_twv.validity)(l, i) by {
      assert(rl::is_wake_task_at(l, i));
      assert(rl::is_succ_register_timer_at(l, 0) && rl::timer_active_at(l, 0, 12));
    }
  }
  let p_whr = crate::reactor::invariants::wake_has_registration::wake_has_registration();
  assert(crate::framework::action_safety::action_safety_satisfied(p_whr, l)) by {
    assert forall |i: int| #[trigger] (p_whr.acceptance)(l, i) implies (p_whr.validity)(l, i) by {
      assert(rl::is_wake_task_at(l, i));
      assert(rl::is_succ_register_timer_at(l, 0));
    }
  }
  let p0 = crate::reactor::invariants::io_ready_in_park::io_ready_in_park();
  assert(crate::framework::action_safety::action_safety_satisfied(p0, l)) by {
    assert forall |i: int| #[trigger] (p0.acceptance)(l, i) implies (p0.validity)(l, i) by {
      assert(!rl::io_syscall_registered_at(l, i) && !rl::io_syscall_register_at(l, i));
      assert(!rl::io_syscall_deregistered_at(l, i) && !rl::is_succ_set_waker_at(l, i));
      assert(!rl::is_io_event_ready_at(l, i));
    } }
  let p1 = crate::reactor::invariants::io_waker_validity::io_waker_validity();
  assert(crate::framework::action_safety::action_safety_satisfied(p1, l)) by {
    assert forall |i: int| #[trigger] (p1.acceptance)(l, i) implies (p1.validity)(l, i) by {
      assert(!rl::io_syscall_registered_at(l, i) && !rl::io_syscall_register_at(l, i));
      assert(!rl::io_syscall_deregistered_at(l, i) && !rl::is_succ_set_waker_at(l, i));
      assert(!rl::is_io_event_ready_at(l, i));
    } }
  let p2 = crate::reactor::invariants::io_reg_uniqueness::io_reg_uniqueness();
  assert(crate::framework::action_safety::action_safety_satisfied(p2, l)) by {
    assert forall |i: int| #[trigger] (p2.acceptance)(l, i) implies (p2.validity)(l, i) by {
      assert(!rl::io_syscall_registered_at(l, i) && !rl::io_syscall_register_at(l, i));
      assert(!rl::io_syscall_deregistered_at(l, i) && !rl::is_succ_set_waker_at(l, i));
      assert(!rl::is_io_event_ready_at(l, i));
    } }
  let p3 = crate::reactor::invariants::timer_io_disjoint::timer_io_disjoint_at_io();
  assert(crate::framework::action_safety::action_safety_satisfied(p3, l)) by {
    assert forall |i: int| #[trigger] (p3.acceptance)(l, i) implies (p3.validity)(l, i) by {
      assert(!rl::io_syscall_registered_at(l, i) && !rl::io_syscall_register_at(l, i));
      assert(!rl::io_syscall_deregistered_at(l, i) && !rl::is_succ_set_waker_at(l, i));
      assert(!rl::is_io_event_ready_at(l, i));
    } }
  let p4 = crate::reactor::invariants::register_io_in_cycle::register_io_in_cycle();
  assert(crate::framework::action_safety::action_safety_satisfied(p4, l)) by {
    assert forall |i: int| #[trigger] (p4.acceptance)(l, i) implies (p4.validity)(l, i) by {
      assert(!rl::io_syscall_registered_at(l, i) && !rl::io_syscall_register_at(l, i));
      assert(!rl::io_syscall_deregistered_at(l, i) && !rl::is_succ_set_waker_at(l, i));
      assert(!rl::is_io_event_ready_at(l, i));
    } }
  let p5 = crate::reactor::invariants::deregister_io_in_cycle::deregister_io_in_cycle();
  assert(crate::framework::action_safety::action_safety_satisfied(p5, l)) by {
    assert forall |i: int| #[trigger] (p5.acceptance)(l, i) implies (p5.validity)(l, i) by {
      assert(!rl::io_syscall_registered_at(l, i) && !rl::io_syscall_register_at(l, i));
      assert(!rl::io_syscall_deregistered_at(l, i) && !rl::is_succ_set_waker_at(l, i));
      assert(!rl::is_io_event_ready_at(l, i));
    } }
  let p6 = crate::reactor::invariants::inbound_register_io_result::inbound_register_io_result();
  assert(crate::framework::action_safety::action_safety_satisfied(p6, l)) by {
    assert forall |i: int| #[trigger] (p6.acceptance)(l, i) implies (p6.validity)(l, i) by {
      assert(!rl::io_syscall_registered_at(l, i) && !rl::io_syscall_register_at(l, i));
      assert(!rl::io_syscall_deregistered_at(l, i) && !rl::is_succ_set_waker_at(l, i));
      assert(!rl::is_io_event_ready_at(l, i));
    } }
  let p7 = crate::reactor::invariants::inbound_deregister_io_result::inbound_deregister_io_result();
  assert(crate::framework::action_safety::action_safety_satisfied(p7, l)) by {
    assert forall |i: int| #[trigger] (p7.acceptance)(l, i) implies (p7.validity)(l, i) by {
      assert(!rl::io_syscall_registered_at(l, i) && !rl::io_syscall_register_at(l, i));
      assert(!rl::io_syscall_deregistered_at(l, i) && !rl::is_succ_set_waker_at(l, i));
      assert(!rl::is_io_event_ready_at(l, i));
    } }
  let p8 = crate::reactor::invariants::set_waker_active_io::set_waker_active_io();
  assert(crate::framework::action_safety::action_safety_satisfied(p8, l)) by {
    assert forall |i: int| #[trigger] (p8.acceptance)(l, i) implies (p8.validity)(l, i) by {
      assert(!rl::io_syscall_registered_at(l, i) && !rl::io_syscall_register_at(l, i));
      assert(!rl::io_syscall_deregistered_at(l, i) && !rl::is_succ_set_waker_at(l, i));
      assert(!rl::is_io_event_ready_at(l, i));
    } }
  let q1 = crate::reactor::invariants::wake_on_expired::wake_on_expired();
  assert(crate::framework::local_liveness::local_liveness_satisfied(q1, l)) by {
    assert forall |i: int| #[trigger] (q1.acceptance)(l, i) implies
      exists |j: int| #![trigger (q1.fulfillment)(l, i, j)]
        j > i && (q1.fulfillment)(l, i, j) && (q1.timely)(l, i, j) by {
      assert(rl::is_succ_register_timer_at(l, i));
      if n != 14 {
        rno_timeout(n, 1);
      } else {
        assert(rl::is_wake_task_at(l, 12));
        assert(!crate::reactor::invariants::wake_on_expired::timer_awaiting_wake(l, 0));
      }
    }
  }
  let q2 = crate::reactor::invariants::wake_on_io_ready::wake_on_io_ready_readable();
  assert(crate::framework::local_liveness::local_liveness_satisfied(q2, l)) by {
    assert forall |i: int| #[trigger] (q2.acceptance)(l, i) implies
      exists |j: int| #![trigger (q2.fulfillment)(l, i, j)]
        j > i && (q2.fulfillment)(l, i, j) && (q2.timely)(l, i, j) by { assert(!rl::is_io_event_ready_at(l, i)); } }
  let q3 = crate::reactor::invariants::wake_on_io_ready::wake_on_io_ready_writable();
  assert(crate::framework::local_liveness::local_liveness_satisfied(q3, l)) by {
    assert forall |i: int| #[trigger] (q3.acceptance)(l, i) implies
      exists |j: int| #![trigger (q3.fulfillment)(l, i, j)]
        j > i && (q3.fulfillment)(l, i, j) && (q3.timely)(l, i, j) by { assert(!rl::is_io_event_ready_at(l, i)); } }
}

// One park cycle [a, b) per tick.
proof fn rreac_progress(m: int, n: int, a: int)
  requires (m == 0 && n == 5 && a == 1) || (m == 5 && n == 9 && a == 5) || (m == 9 && n == 14 && a == 9),
  ensures crate::reactor::reactor_progress(rreac().subrange(0, m), rreac().subrange(0, n)),
{
  let l = rreac().subrange(0, n);
  rreac_flags(n);
  rreac_inv(n);
  assert(rreac().subrange(0, m) =~= l.subrange(0, m));
  assert(crate::reactor::is_complete_park_cycle(l, a, n)) by {
    assert(rl::is_park_begin_at(l, a));
    assert(rl::is_park_end_at(l, n - 1));
    assert forall |k: int| a < k < n - 1 implies
      !#[trigger] rl::is_park_begin_at(l, k) && !rl::is_park_end_at(l, k) by {}
  }
  if m == 0 {
    assert(rreac().subrange(0, m) =~= Seq::<re::ReactorEvent>::empty());
    assert(re::is_inbound_non_park(l[0]));
  }
}

// ============================================================================
// Task log
// ============================================================================

proof fn rtask_facts(tl: ul::Log)
  requires tl == rtask_pending() || tl == rtask_ready(),
  ensures
    ul::has_pass_waker_in_current_poll(tl, 3),
    ul::has_timer_registered_in_current_poll(tl, RID(), 3),
    ul::has_active_timer_with_waker(tl, 3),
    forall |j: int| #![trigger tl[j]] 0 <= j < tl.len() ==> !ue::is_defer(tl[j]) &&
      (is_reactor_operation(tl[j]) <==> j == 2),
    crate::utilities::invariants::wakeup_guarantee::utilities_inv(tl),
{
  assert(ul::find_last_poll_begin(tl, 0) == 0);
  assert(ul::find_last_poll_begin(tl, 1) == 0);
  assert(ul::find_last_poll_begin(tl, 2) == 0);
  assert(ul::find_last_poll_begin(tl, 3) == 0);
  assert(ul::current_poll_start(tl, 3) == 0);
  assert(ul::in_current_poll_cycle(tl, 1, 3));
  assert(ue::is_pass_waker(tl[1]));
  assert(ul::in_current_poll_cycle(tl, 2, 3));
  assert(!ul::timer_deregistered_after_in_poll(tl, RID(), 2, 3));
  assert(ul::has_timer_registered_in_current_poll(tl, RID(), 3));
  assert forall |j: int| #![trigger tl[j]] 0 <= j < tl.len() implies !ue::is_defer(tl[j]) &&
    (is_reactor_operation(tl[j]) <==> j == 2) by {
    if j == 0 {} else if j == 1 {} else if j == 2 {} else if j == 3 {} else if j == 4 {} else {}
  }
  use crate::utilities::invariants::wakeup_guarantee::*;
  let wg = wakeup_guarantee();
  let ro = crate::utilities::invariants::resource_ownership::resource_ownership();
  assert(crate::framework::action_safety::action_safety_satisfied(wg, tl)) by {
    assert forall |i: int| #[trigger] (wg.acceptance)(tl, i) implies (wg.validity)(tl, i) by {
      assert(i == 3);
      assert(ul::has_active_wakeup_source(tl, 3));
    }
  }
  assert(crate::framework::action_safety::action_safety_satisfied(ro, tl)) by {
    assert forall |i: int| #[trigger] (ro.acceptance)(tl, i) implies (ro.validity)(tl, i) by { }
  }
}

// ============================================================================
// Alignment, progress
// ============================================================================

proof fn ram_state(tid: TID, en: int, n: int, tl: ul::Log)
  requires
    n == 5 || n == 9 || n == 14,
    tl == rtask_pending() || tl == rtask_ready(),
  ensures
    action_mediation_state(rst(tid, en, n, tl)),
    monotonic_task_reactor_alignment(rst(tid, en, n, tl)),
{
  let s = rst(tid, en, n, tl);
  rreac_flags(n); rtask_facts(tl);
  assert(s.task_logs[tid] == tl);
  assert(succ_reactor_event_matches_task_operation(s.reactor_log[0], tl[2]));
  assert(operation_to_reactor_exists(s)) by {
    assert forall |t2: TaskId, i: int|
      s.task_logs.contains_key(t2) && 0 <= i < s.task_logs[t2].len() &&
      is_reactor_operation(#[trigger] s.task_logs[t2][i])
      implies exists |j: int| 0 <= j < s.reactor_log.len() &&
        succ_reactor_event_matches_task_operation(s.reactor_log[j], s.task_logs[t2][i]) by {
      assert(t2 == tid && i == 2);
    }
  }
  assert forall |j: int| 0 <= j < s.reactor_log.len() &&
    (is_task_initiated_reactor_event(#[trigger] s.reactor_log[j]) ||
     re::is_succ_register_timer(s.reactor_log[j]) || re::is_succ_io_syscall_register(s.reactor_log[j]))
    implies j == 0 by {
    assert(s.reactor_log[j] == rreac()[j]);
    if j == 0 {} else if j == 1 {} else if j == 2 {} else if j == 3 {} else if j == 4 {} else if j == 5 {} else if j == 6 {} else if j == 7 {} else if j == 8 {} else if j == 9 {} else if j == 10 {} else if j == 11 {} else if j == 12 {} else if j == 13 {}
  }
  assert(reactor_registration_to_task_exists(s)) by {
    assert forall |j: int| #![trigger s.reactor_log[j]]
      0 <= j < s.reactor_log.len() &&
      (re::is_succ_register_timer(s.reactor_log[j]) || re::is_succ_io_syscall_register(s.reactor_log[j]))
      implies exists |t2: TaskId, ti: int| s.task_logs.contains_key(t2) &&
        0 <= ti < s.task_logs[t2].len() &&
        succ_reactor_event_matches_task_operation(s.reactor_log[j], s.task_logs[t2][ti]) by {
      assert(j == 0);
      assert(s.task_logs.contains_key(tid) && 0 <= 2 < s.task_logs[tid].len());
    }
  }
  assert(reactor_outbound_to_task_exists(s)) by {
    assert forall |j: int| #![trigger s.reactor_log[j]]
      0 <= j < s.reactor_log.len() && is_task_initiated_reactor_event(s.reactor_log[j])
      implies exists |t2: TaskId, ti: int| s.task_logs.contains_key(t2) &&
        0 <= ti < s.task_logs[t2].len() &&
        succ_reactor_event_matches_task_operation(s.reactor_log[j], s.task_logs[t2][ti]) by {
      assert(j == 0);
      assert(s.task_logs.contains_key(tid) && 0 <= 2 < s.task_logs[tid].len());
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
      implies t1 == t2 && ti1 == ti2 by { assert(t1 == tid && t2 == tid && ti1 == 2 && ti2 == 2); }
  }
  assert forall |t2: TaskId, a: int, b: int|
    #![trigger s.task_logs[t2][a], s.task_logs[t2][b]]
    s.task_logs.contains_key(t2) && 0 <= a < b < s.task_logs[t2].len() &&
    is_reactor_operation(s.task_logs[t2][a])
    implies !is_reactor_operation(s.task_logs[t2][b]) by { assert(t2 == tid && a == 2); }
  monotonic_alignment_holds_no_two_ops(s);
  assert(succ_deregister_by_owner(s)) by { reveal(succ_deregister_by_owner); }
  assert(deregister_matches_own_registration(s)) by { reveal(deregister_matches_own_registration); }
  assert(deregister_io_matches_own_registration(s)) by { reveal(deregister_io_matches_own_registration); }
  assert(succ_deregister_io_by_owner(s)) by { reveal(succ_deregister_io_by_owner); }
}

proof fn robs_state(tid: TID, en: int, n: int, tl: ul::Log)
  requires
    (en == 8 || en == 15) && tl == rtask_pending() || en == 23 && tl == rtask_ready(),
  ensures
    observation_consistency_state(rst(tid, en, n, tl)),
{
  let s = rst(tid, en, n, tl);
  rexec_idx(tid); rexec_facts(tid, en);
  assert(polled_task_has_log_inv(s)) by {
    assert forall |t2: TaskId| el::has_poll_for_id(s.executor_log, t2) implies s.task_logs.contains_key(t2) by {
      if t2 != tid {
        assert forall |i: int| #![trigger s.executor_log[i]] 0 <= i < s.executor_log.len()
          implies !el::is_poll_task_for_id_at(s.executor_log, i, t2) by {
          if el::is_poll_task_at(s.executor_log, i) {
            assert(el::is_poll_task_at(rexec(tid), i));
            assert(rexec(tid)[6] == bexec1(tid)[6]);
            assert(rexec(tid)[21] == rtick3(tid)[6]);
            bexec1_idx(tid);
          }
        }
      }
    }
  }
  assert(pending_poll_inv(s)) by {
    assert forall |t2: TaskId| #![trigger s.task_logs[t2]]
      s.task_logs.contains_key(t2) && el::last_poll_is_pending(s.executor_log, t2)
      implies task_log_ends_with_pending(s.task_logs[t2]) by {
      assert(t2 == tid);
      assert(ue::is_poll_end_pending(rtask_pending()[3]));
    }
  }
}

#[verifier::rlimit(100)]
proof fn rcross1(tid: TID)
  ensures cross_module_alignment(arrival_witness(tid), rs1(tid)),
{
  reveal(cross_module_alignment);
  let s = arrival_witness(tid);
  let s2 = rs1(tid);
  rexec_idx(tid); rexec_facts(tid, 8); rreac_flags(5); rtask_facts(rtask_pending()); bexec1_idx(tid);
  ram_state(tid, 8, 5, rtask_pending());
  robs_state(tid, 8, 5, rtask_pending());
  assert(s2.task_logs[tid] == rtask_pending());
  assert(is_new_task_operation(s, s2, tid, 2));
  assert(succ_reactor_event_matches_task_operation(s2.reactor_log[0], s2.task_logs[tid][2]));
  assert forall |j: int| 0 <= j < s2.reactor_log.len() &&
    is_task_initiated_reactor_event(#[trigger] s2.reactor_log[j]) implies j == 0 by {
    assert(s2.reactor_log[j] == rreac()[j]);
    if j == 0 {} else if j == 1 {} else if j == 2 {} else if j == 3 {} else {}
  }
  assert(action_mediation_step(s, s2)) by {
    assert(new_operation_alignment(s, s2)) by {
      assert forall |t2: TaskId, i: int|
        is_new_task_operation(s, s2, t2, i) && is_reactor_operation(#[trigger] s2.task_logs[t2][i])
        implies exists |j: int| s.reactor_log.len() as int <= j < s2.reactor_log.len() &&
          succ_reactor_event_matches_task_operation(s2.reactor_log[j], s2.task_logs[t2][i]) by {
        assert(t2 == tid && i == 2);
      }
    }
    assert(new_operation_uniqueness(s, s2)) by {
      assert forall |t1: TaskId, t2: TaskId, a1: int, a2: int, ri: int|
        #![trigger s2.task_logs[t1][a1], s2.task_logs[t2][a2], s2.reactor_log[ri]]
        is_new_task_operation(s, s2, t1, a1) && is_new_task_operation(s, s2, t2, a2) &&
        is_reactor_operation(s2.task_logs[t1][a1]) && is_reactor_operation(s2.task_logs[t2][a2]) &&
        s.reactor_log.len() as int <= ri < s2.reactor_log.len() &&
        succ_reactor_event_matches_task_operation(s2.reactor_log[ri], s2.task_logs[t1][a1]) &&
        succ_reactor_event_matches_task_operation(s2.reactor_log[ri], s2.task_logs[t2][a2])
        implies t1 == t2 && a1 == a2 by { assert(t1 == tid && t2 == tid && a1 == 2 && a2 == 2); }
    }
    assert(new_op_matches_only_new_reactor(s, s2)) by {
      assert forall |t2: TaskId, ti: int, ri: int|
        is_new_task_operation(s, s2, t2, ti) && is_reactor_operation(#[trigger] s2.task_logs[t2][ti]) &&
        0 <= ri < s2.reactor_log.len() &&
        succ_reactor_event_matches_task_operation(#[trigger] s2.reactor_log[ri], s2.task_logs[t2][ti])
        implies ri >= s.reactor_log.len() by { }
    }
    assert(reactor_outbound_has_task_operation(s, s2)) by {
      assert forall |j: int| #![trigger s2.reactor_log[j]]
        s.reactor_log.len() as int <= j < s2.reactor_log.len() &&
        is_task_initiated_reactor_event(s2.reactor_log[j])
        implies exists |t2: TaskId, ti: int| s2.task_logs.contains_key(t2) &&
          0 <= ti < s2.task_logs[t2].len() &&
          succ_reactor_event_matches_task_operation(s2.reactor_log[j], s2.task_logs[t2][ti]) by {
        assert(j == 0);
        assert(s2.task_logs.contains_key(tid) && 0 <= 2 < s2.task_logs[tid].len());
      }
    }
    assert(new_reactor_event_has_new_op(s, s2)) by {
      assert forall |j: int| #![trigger s2.reactor_log[j]]
        s.reactor_log.len() as int <= j < s2.reactor_log.len() &&
        is_task_initiated_reactor_event(s2.reactor_log[j])
        implies exists |t2: TaskId, ti: int| s2.task_logs.contains_key(t2) &&
          (if s.task_logs.contains_key(t2) { s.task_logs[t2].len() as int } else { 0int })
            <= ti < s2.task_logs[t2].len() &&
          succ_reactor_event_matches_task_operation(s2.reactor_log[j], s2.task_logs[t2][ti]) by {
        assert(j == 0);
        assert(!s.task_logs.contains_key(tid));
        assert(s2.task_logs.contains_key(tid) && 0int <= 2 < s2.task_logs[tid].len());
      }
    }
  }
  assert(observation_consistency_step(s, s2)) by {
    let l = s2.executor_log;
    assert(poll_alignment(s, s2)) by {
      assert forall |t2: TaskId| #![trigger s2.task_logs[t2]]
        s.task_logs.contains_key(t2) && s2.task_logs.contains_key(t2) &&
        s.task_logs[t2].len() < s2.task_logs[t2].len()
        implies el::has_poll_task_for_id_after(l, t2, s.executor_log.len() as int) by {
        assert(!s.task_logs.contains_key(t2));
      }
    }
    assert(pending_poll_alignment(s, s2)) by {
      assert forall |t2: TaskId, i: int| #![trigger s2.executor_log[i], s2.task_logs[t2]]
        s.executor_log.len() as int <= i < l.len() &&
        el::is_poll_pending_for_id_at(l, i, t2) && s2.task_logs.contains_key(t2)
        implies task_log_ends_with_pending(s2.task_logs[t2]) by {
        assert(t2 == tid);
        assert(ue::is_poll_end_pending(rtask_pending()[3]));
      }
    }
    assert(new_poll_has_task_log(s, s2)) by {
      assert forall |t2: TaskId, i: int| #![trigger s2.executor_log[i], s2.task_logs[t2]]
        s.executor_log.len() as int <= i < l.len() && el::is_poll_task_for_id_at(l, i, t2)
        implies s2.task_logs.contains_key(t2) by {
        assert(el::is_poll_task_at(rexec(tid), i));
        assert(l[6] == bexec1(tid)[6]);
      }
    }
    assert(new_poll_changes_task_log(s, s2)) by {
      assert forall |t2: TaskId, i: int| #![trigger s2.executor_log[i], s2.task_logs[t2]]
        s.executor_log.len() as int <= i < l.len() &&
        el::is_poll_task_for_id_at(l, i, t2) && s.task_logs.contains_key(t2)
        implies s.task_logs[t2].len() < s2.task_logs[t2].len() by { assert(!s.task_logs.contains_key(t2)); }
    }
  }
  assert(park_alignment(s, s2)) by {
    assert(count_park_events_in(s2.executor_log, 0, 8) == 1) by {
      reveal_with_fuel(count_park_events_in, 10);
      assert(forall |k: int| 0 <= k < 8 ==> (el::is_park_at(s2.executor_log, k) <==> el::is_park_at(rexec(tid), k)));
    }
    assert(count_park_cycles_in(s2.reactor_log, 0, 5) == 1) by { reveal_with_fuel(count_park_cycles_in, 7); }
  }
}

// Ticks 2 and 3: the reactor sees no new task operation.
#[verifier::rlimit(100)]
proof fn rcross_later(tid: TID, en: int, n: int, en2: int, n2: int, tl2: ul::Log)
  requires
    en == 8 && n == 5 && en2 == 15 && n2 == 9 && tl2 == rtask_pending() ||
    en == 15 && n == 9 && en2 == 23 && n2 == 14 && tl2 == rtask_ready(),
  ensures
    cross_module_alignment(rst(tid, en, n, rtask_pending()), rst(tid, en2, n2, tl2)),
{
  reveal(cross_module_alignment);
  let s = rst(tid, en, n, rtask_pending());
  let s2 = rst(tid, en2, n2, tl2);
  rexec_idx(tid); rexec_facts(tid, en2); rreac_flags(n2); rtask_facts(tl2); rtask_facts(rtask_pending());
  bexec1_idx(tid);
  ram_state(tid, en2, n2, tl2);
  robs_state(tid, en2, n2, tl2);
  assert(s.task_logs[tid] == rtask_pending() && s2.task_logs[tid] == tl2);
  assert forall |j: int| n <= j < n2 implies
    !is_task_initiated_reactor_event(#[trigger] s2.reactor_log[j]) by {
    assert(s2.reactor_log[j] == rreac()[j]);
    if j == 5 {} else if j == 6 {} else if j == 7 {} else if j == 8 {} else if j == 9 {} else if j == 10 {} else if j == 11 {} else if j == 12 {} else if j == 13 {}
  }
  assert forall |t2: TaskId, i: int| is_new_task_operation(s, s2, t2, i)
    implies !is_reactor_operation(#[trigger] s2.task_logs[t2][i]) by { assert(t2 == tid && i >= 4); }
  assert(action_mediation_step(s, s2));
  assert(observation_consistency_step(s, s2)) by {
    let l = s2.executor_log;
    assert forall |i: int| en <= i < en2 && el::is_poll_task_at(l, i) implies
      i == 21 && ee::get_poll_task_id(#[trigger] l[i]) == tid by {
      assert(el::is_poll_task_at(rexec(tid), i));
      assert(rexec(tid)[21] == rtick3(tid)[6]);
    }
    assert(poll_alignment(s, s2)) by {
      assert forall |t2: TaskId| #![trigger s2.task_logs[t2]]
        s.task_logs.contains_key(t2) && s2.task_logs.contains_key(t2) &&
        s.task_logs[t2].len() < s2.task_logs[t2].len()
        implies el::has_poll_task_for_id_after(l, t2, s.executor_log.len() as int) by {
        assert(t2 == tid && en2 == 23);
        assert(el::is_poll_task_at(rexec(tid), 21) && rexec(tid)[21] == rtick3(tid)[6]);
        assert(el::is_poll_task_for_id_at(l, 21, tid));
      }
    }
    assert(pending_poll_alignment(s, s2)) by {
      assert forall |t2: TaskId, i: int| #![trigger s2.executor_log[i], s2.task_logs[t2]]
        s.executor_log.len() as int <= i < l.len() &&
        el::is_poll_pending_for_id_at(l, i, t2) && s2.task_logs.contains_key(t2)
        implies task_log_ends_with_pending(s2.task_logs[t2]) by {
        assert(i == 21);
        assert(l[21] == rtick3(tid)[6]);
      }
    }
    assert(new_poll_has_task_log(s, s2)) by {
      assert forall |t2: TaskId, i: int| #![trigger s2.executor_log[i], s2.task_logs[t2]]
        s.executor_log.len() as int <= i < l.len() && el::is_poll_task_for_id_at(l, i, t2)
        implies s2.task_logs.contains_key(t2) by { assert(i == 21); }
    }
    assert(new_poll_changes_task_log(s, s2)) by {
      assert forall |t2: TaskId, i: int| #![trigger s2.executor_log[i], s2.task_logs[t2]]
        s.executor_log.len() as int <= i < l.len() &&
        el::is_poll_task_for_id_at(l, i, t2) && s.task_logs.contains_key(t2)
        implies s.task_logs[t2].len() < s2.task_logs[t2].len() by { assert(i == 21 && t2 == tid); }
    }
  }
  assert(park_alignment(s, s2)) by {
    assert(forall |k: int| en <= k < en2 ==> (el::is_park_at(s2.executor_log, k) <==> el::is_park_at(rexec(tid), k)));
    reveal_with_fuel(count_park_events_in, 10);
    reveal_with_fuel(count_park_cycles_in, 7);
    if en2 == 15 {
      assert(count_park_events_in(s2.executor_log, 8, 15) == 1);
      assert(count_park_cycles_in(s2.reactor_log, 5, 9) == 1);
    } else {
      assert(count_park_events_in(s2.executor_log, 15, 23) == 1);
      assert(count_park_cycles_in(s2.reactor_log, 9, 14) == 1);
    }
  }
}

proof fn rprogress(tid: TID)
  ensures
    composed_progress(arrival_witness(tid), rs1(tid)),
    composed_progress(rs1(tid), rs2(tid)),
    composed_progress(rs2(tid), rs3(tid)),
{
  reveal(composed_progress);
  reveal(crate::composed::spec::wake_queues::deferred_drain_step);
  let s0 = arrival_witness(tid);
  let s1 = rs1(tid);
  let s2 = rs2(tid);
  let s3 = rs3(tid);
  rexec_idx(tid); rexec_progress(tid);
  rtask_facts(rtask_pending()); rtask_facts(rtask_ready());
  rexec_facts(tid, 8); rexec_facts(tid, 15); rexec_facts(tid, 23);
  rreac_progress(0, 5, 1); rreac_progress(5, 9, 5); rreac_progress(9, 14, 9);
  assert(s0.executor_log =~= rexec(tid).subrange(0, 0));
  assert(s0.reactor_log =~= rreac().subrange(0, 0));
  rcross1(tid);
  rcross_later(tid, 8, 5, 15, 9, rtask_pending());
  rcross_later(tid, 15, 9, 23, 14, rtask_ready());
  ram_state(tid, 8, 5, rtask_pending());
  ram_state(tid, 15, 9, rtask_pending());
  ram_state(tid, 23, 14, rtask_ready());
  assert(is_extension_of(s0, s1)) by {
    assert(s0.executor_log =~= s1.executor_log.subrange(0, 0));
    assert(s0.reactor_log =~= s1.reactor_log.subrange(0, 0));
  }
  assert(is_extension_of(s1, s2)) by {
    assert(s1.executor_log =~= s2.executor_log.subrange(0, 8));
    assert(s1.reactor_log =~= s2.reactor_log.subrange(0, 5));
    assert(crate::composed::spec::state::is_task_log_prefix(rtask_pending(), rtask_pending()));
  }
  assert(is_extension_of(s2, s3)) by {
    assert(s2.executor_log =~= s3.executor_log.subrange(0, 15));
    assert(s2.reactor_log =~= s3.reactor_log.subrange(0, 9));
    assert(crate::composed::spec::state::is_task_log_prefix(rtask_pending(), rtask_ready()));
  }
  assert(task_logs_preserve_utilities_inv(s0, s1));
  assert(task_logs_preserve_utilities_inv(s1, s2));
  assert(task_logs_preserve_utilities_inv(s2, s3));
  assert forall |t2: TaskId| !#[trigger] crate::composed::spec::wake_queues::in_deferred_queue(s1, t2) &&
    !crate::composed::spec::wake_queues::in_deferred_queue(s2, t2) by {
    let tl = rtask_pending();
    assert(!ul::has_defer_in_current_poll(tl, 3)) by {
      assert forall |j: int| #![trigger tl[j]] 0 <= j < tl.len() implies !ue::is_defer(tl[j]) by {}
    }
  }
  assert forall |t2: TaskId| !#[trigger] crate::composed::spec::wake_queues::in_deferred_queue(s0, t2) by {
    assert(!s0.task_logs.contains_key(t2));
  }
}

// ============================================================================
// env_N at each state
// ============================================================================

proof fn rcore(tid: TID, en: int, n: int, tl: ul::Log)
  requires
    en == 8 && n == 5 || en == 15 && n == 9 || en == 23 && n == 14,
    get_max_queue_length(rst(tid, en, n, tl)) >= 1,
    get_max_timer_deadline_gap(rst(tid, en, n, tl), tid) >= 4,
  ensures
    end_to_end_env(rst(tid, en, n, tl), tid),
    forall |rid: ResourceIdView, m: nat|
      #![trigger io_ready_forward_here(rst(tid, en, n, tl).reactor_log, rid, m)]
      io_ready_forward_here(rst(tid, en, n, tl).reactor_log, rid, m),
{
  let s = rst(tid, en, n, tl);
  let l = s.reactor_log;
  rexec_idx(tid); rexec_facts(tid, en); rreac_flags(n);
  assert forall |rid: ResourceIdView|
    crate::reactor::contracts::bounded_io_wakeup::find_last_set_waker_for_rid(l, rid, l.len() as int) == -1 by {
    no_sw_find_last_none(l, rid, l.len() as int);
  }
  assert(crate::composed::spec::assumptions::timestamps_strictly_increasing(l));
  assert(crate::reactor::timestamps_positive(l));
  assert(timer_deadline_gap_bounded(s, tid)) by {
    reveal(timer_deadline_gap_bounded);
    assert forall |i: int| #![trigger s.reactor_log[i]]
      0 <= i < l.len() && rl::is_succ_register_timer_at(l, i) &&
      crate::reactor::invariants::wake_on_expired::timer_not_deregistered_through(l, i, l.len() as int)
      implies crate::reactor::proof::round_extension::compute_bound(
        re::get_register_timer_deadline(l[i]), rl::max_timestamp_up_to(l, (i + 1) as int))
        <= get_max_timer_deadline_gap(s, tid) by {
      assert(i == 0);
      assert(rl::max_timestamp_up_to(l, 0) == 0);
      assert(!rl::is_get_current_time_at(l, 0));
      assert(rl::max_timestamp_up_to(l, 1) == 0);
    }
  }
  assert(timer_resources_remain_active(s)) by {
    assert forall |i: int| #![trigger s.reactor_log[i]]
      0 <= i < l.len() && rl::is_succ_register_timer_at(l, i)
      implies crate::reactor::invariants::wake_on_expired::timer_not_deregistered_through(l, i, l.len() as int) by {
      assert forall |k: int| !rl::is_deregister_timer_at(l, k) by {}
    }
  }
  assert(contract_io_assumption_here(s)) by {
    assert forall |rid: ResourceIdView| #![trigger io_assumption_here(s.reactor_log, rid)]
      io_assumption_here(s.reactor_log, rid) by {
      assert(crate::reactor::contracts::bounded_io_wakeup::io_remains_active_assumption(l, rid));
    }
  }
  assert(queue_length_bounded(s)) by {
    assert forall |i: int| #![trigger fifo_queue_at(s.executor_log, i)]
      0 <= i <= s.executor_log.len() implies
      fifo_queue_at(s.executor_log, i).len() <= get_max_queue_length(s) by { rprefix_queue(tid, en, i); }
  }
  assert(env_holds_at_state_core(s, tid));
}

proof fn renv(tid: TID)
  requires
    get_max_queue_length(rs1(tid)) >= 1,
    get_max_timer_deadline_gap(rs1(tid), tid) >= 4,
  ensures
    env_N(rs1(tid), tid, 2nat),
    env_N(rs2(tid), tid, 2nat),
    env_N(rs3(tid), tid, 2nat),
{
  let s1 = rs1(tid);
  let s2 = rs2(tid);
  let s3 = rs3(tid);
  assert(get_max_queue_length(s2) == get_max_queue_length(s1));
  assert(get_max_queue_length(s3) == get_max_queue_length(s1));
  assert(get_max_timer_deadline_gap(s2, tid) == get_max_timer_deadline_gap(s1, tid));
  assert(get_max_timer_deadline_gap(s3, tid) == get_max_timer_deadline_gap(s1, tid));
  rcore(tid, 8, 5, rtask_pending());
  rcore(tid, 15, 9, rtask_pending());
  rcore(tid, 23, 14, rtask_ready());
  rexec_idx(tid); rexec_facts(tid, 23); rtask_facts(rtask_pending()); bidle_tick_idx();
  assert(count_polls_for_tid(rexec(tid).subrange(0, 8), tid) == 1) by { bpoll_count_bexec1(tid); }
  assert(count_polls_for_tid(rexec(tid).subrange(0, 15), tid) == 1) by {
    let l = rexec(tid);
    assert(l.subrange(0, 9).subrange(0, 8) =~= l.subrange(0, 8));
    assert(l[8] == bidle_tick()[0]);
    assert(count_polls_for_tid(l.subrange(0, 9), tid) == 1);
    assert(l.subrange(0, 10).subrange(0, 9) =~= l.subrange(0, 9));
    assert(l[9] == bidle_tick()[1]);
    assert(count_polls_for_tid(l.subrange(0, 10), tid) == 1);
    assert(l.subrange(0, 11).subrange(0, 10) =~= l.subrange(0, 10));
    assert(l[10] == bidle_tick()[2]);
    assert(count_polls_for_tid(l.subrange(0, 11), tid) == 1);
    assert(l.subrange(0, 12).subrange(0, 11) =~= l.subrange(0, 11));
    assert(l[11] == bidle_tick()[3]);
    assert(count_polls_for_tid(l.subrange(0, 12), tid) == 1);
    assert(l.subrange(0, 13).subrange(0, 12) =~= l.subrange(0, 12));
    assert(l[12] == bidle_tick()[4]);
    assert(count_polls_for_tid(l.subrange(0, 13), tid) == 1);
    assert(l.subrange(0, 14).subrange(0, 13) =~= l.subrange(0, 13));
    assert(l[13] == bidle_tick()[5]);
    assert(count_polls_for_tid(l.subrange(0, 14), tid) == 1);
    assert(l.subrange(0, 15).subrange(0, 14) =~= l.subrange(0, 14));
    assert(l[14] == bidle_tick()[6]);
    assert(count_polls_for_tid(l.subrange(0, 15), tid) == 1);
  }
  assert(bounded_poll_count_here_with_bound(s3, tid, 2nat)) by {
    assert(el::is_poll_task_at(rexec(tid), 21) && rexec(tid)[21] == rtick3(tid)[6]);
    assert(el::is_poll_ready_for_id_at(s3.executor_log, 21, tid));
    assert(crate::composed::spec::assumptions::task_polled_to_ready(s3.executor_log, tid));
  }
  assert(bounded_poll_count_here_with_bound(s1, tid, 2nat));
  assert(bounded_poll_count_here_with_bound(s2, tid, 2nat));
  // Before tick 3 nothing has fired, and the task has a timer besides the passed waker.
  rreac_flags(5); rreac_flags(9);
  assert(s1.task_logs[tid] == rtask_pending() && s2.task_logs[tid] == rtask_pending());
  wakes_queued_within_nothing_fired(s1, tid, 3nat);
  wakes_queued_within_nothing_fired(s2, tid, 3nat);
  wakes_queued_within_vacuous(s3, tid, 3nat);
}

// ============================================================================
// Results
// ============================================================================

pub proof fn timeout_domain_inhabited(tid: TaskId)
  requires
    get_max_queue_length(rs1(tid)) >= 1,
    get_max_timer_deadline_gap(rs1(tid), tid) >= 4,
  ensures
    ete_reachable_N(arrival_witness(tid), rs3(tid), 3nat, 2nat, tid),
    crate::composed::spec::contract::end_to_end_response(rs3(tid), tid),
    !crate::composed::spec::contract::end_to_end_trigger(arrival_witness(tid), tid),
    !crate::composed::spec::contract::end_to_end_response(arrival_witness(tid), tid),
    // At rs2 the task waits for both the passed waker and the timer.
    el::last_poll_is_pending(rs2(tid).executor_log, tid),
    ul::has_pass_waker_in_current_poll(rs2(tid).task_logs[tid], 3),
    ul::has_active_timer_with_waker(rs2(tid).task_logs[tid], 3),
    // No TaskWake drain takes it before the park of tick 3, though 2 tick ends precede the one at 18.
    forall |d: int| d <= 18 && #[trigger] el::is_drain_task_wake_at(rs3(tid).executor_log, d) ==>
      !el::task_id_in_drain_at(rs3(tid).executor_log, d, tid),
    el::last_poll_idx_for_id(rs2(tid).executor_log, tid) == 6,
    el::is_drain_task_wake_at(rs3(tid).executor_log, 18),
    el::count_tick_ends_between(rs3(tid).executor_log, 6, 18) >= 2,
{
  let s0 = arrival_witness(tid);
  let s1 = rs1(tid);
  let s2 = rs2(tid);
  let s3 = rs3(tid);
  bs0_env(tid); renv(tid); rprogress(tid);
  rexec_idx(tid); rexec_facts(tid, 15); rtask_facts(rtask_pending());
  assert(s2.task_logs[tid] == rtask_pending());
  let progress = composed_module_spec().progress;
  let env = |x: ComposedState, t2: TaskId| env_N(x, t2, 2nat);
  let trace: Seq<ComposedState> = seq![s0, s1, s2, s3];
  assert(crate::framework::module_spec::is_valid_trace(progress, trace)) by {
    assert forall |i: int| 0 <= i < trace.len() - 1 implies progress(#[trigger] trace[i], trace[i + 1]) by {
      if i == 0 { assert((progress)(s0, s1)); } else if i == 1 { assert((progress)(s1, s2)); }
      else { assert(i == 2); assert((progress)(s2, s3)); }
    }
  }
  assert(crate::framework::module_spec::env_holds_along(progress, trace, env, tid)) by {
    assert forall |i: int| 0 <= i < trace.len() implies #[trigger] env(trace[i], tid) by {
      if i == 0 { } else if i == 1 { } else if i == 2 { } else { assert(i == 3); }
    }
  }
  assert(crate::framework::module_spec::env_progress_n(progress, s0, s3, 3nat, env, tid)) by {
    assert(trace.len() == 3nat + 1 && trace.first() == s0 && trace.last() == s3);
  }
  assert(crate::composed::spec::contract::end_to_end_response(s3, tid)) by {
    assert(el::is_poll_task_at(rexec(tid), 21) && rexec(tid)[21] == rtick3(tid)[6]);
    assert(el::is_poll_ready_for_id_at(s3.executor_log, 21, tid));
  }
  assert(!crate::composed::spec::contract::end_to_end_trigger(s0, tid)) by {
    assert forall |i: int| #![trigger s0.executor_log[i]] 0 <= i < s0.executor_log.len() implies false by {}
  }
  assert(!crate::composed::spec::contract::end_to_end_response(s0, tid)) by {
    assert forall |i: int| #![trigger s0.executor_log[i]] 0 <= i < s0.executor_log.len() implies false by {}
  }
  assert(el::is_drain_task_wake_at(rexec(tid), 18));
  assert(el::count_tick_ends_between(rexec(tid), 6, 18) >= 2) by {
    assert(el::is_tick_end_at(rexec(tid), 7) && el::is_tick_end_at(rexec(tid), 14));
    crate::executor::proof::bounded_drain_poll::count_includes_tick_end_at(rexec(tid), 6, 11, 7);
    crate::executor::proof::bounded_drain_poll::count_includes_tick_end_at(rexec(tid), 11, 18, 14);
    crate::executor::proof::bounded_drain_poll::count_tick_ends_additivity_range(rexec(tid), 6, 11, 18);
  }
}

// Anti-vacuity of fired_wake_queued_within: in the middle of tick 3 the timer has fired, one
// park has ended since, the task is still pending and it is runnable.
pub proof fn fired_wake_queued_within_nonvacuous_witness(tid: TID)
  ensures
    exists |w: int| #![trigger own_wake_fired_at(rmid(tid), tid, w)]
      own_wake_fired_at(rmid(tid), tid, w) &&
      count_park_cycles_in(rmid(tid).reactor_log, w, rmid(tid).reactor_log.len() as int) >= 1,
    el::last_poll_is_pending(rmid(tid).executor_log, tid),
    fired_wake_queued_within(rmid(tid), tid, 1nat),
    in_run_queue(rmid(tid).executor_log, tid),
{
  let s = rmid(tid);
  rexec_idx(tid); rexec_facts(tid, 21); rreac_flags(14); rtask_facts(rtask_pending());
  assert(s.task_logs[tid] == rtask_pending());
  assert(rl::is_wake_task_at(s.reactor_log, 12));
  assert(rl::is_succ_register_timer_at(s.reactor_log, 0));
  assert(own_wake_fired_at(s, tid, 12));
  assert(count_park_cycles_in(s.reactor_log, 12, 14) == 1) by {
    reveal_with_fuel(count_park_cycles_in, 3);
    assert(rl::is_park_end_at(s.reactor_log, 13));
    assert(!rl::is_park_end_at(s.reactor_log, 12));
  }
  rprefix_queue(tid, 21, 21);
  assert(fifo_queue_at(s.executor_log, 21)[0] == tid);
  reveal(fired_wake_queued_within);
}

}
