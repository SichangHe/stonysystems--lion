//! What `park` must have done, read off its log.

use crate::spec::log::*;
use crate::spec::predicates::*;
use crate::spec::types::*;
use crate::types::IoEvent;
use vstd::prelude::*;

verus! {

/// All events that were handled, in order.
pub open spec fn handled(l: Log) -> Seq<IoEventView>
  decreases l.len(),
{
  if l.len() == 0 {
    Seq::empty()
  } else {
    match l.last() {
      ReactorEvent::Outbound(OutboundCall::IoEventReady { event }) => handled(l.drop_last()).push(event),
      _ => handled(l.drop_last()),
    }
  }
}

pub open spec fn views(events: Seq<IoEvent>) -> Seq<IoEventView> {
  events.map_values(|e: IoEvent| e@)
}

/// `wait` ends no later than was asked, nor later than the first timer is due.
pub open spec fn waits_no_longer(
  wait: Option<DurationView>,
  asked: Option<DurationView>,
  now: InstantView,
  timers: IMap<ResourceIdView, (InstantView, ResourceIdView, int)>,
) -> bool {
  &&& asked matches Some(t) ==> (wait matches Some(w) && w <= t)
  &&& forall |id: ResourceIdView| #[trigger] timers.contains_key(id) ==>
        (wait matches Some(w) && (w <= 0 || w <= timers[id].0 - now))
}

/// `log` goes on from `before` without a poll, which would take events that nobody handles.
pub open spec fn polls_nothing(before: Log, log: Log) -> bool {
  &&& before.len() <= log.len()
  &&& forall |k: int| 0 <= k < before.len() ==> log[k] == before[k]
  &&& forall |k: int| before.len() <= k < log.len() ==> !#[trigger] is_poll_events_at(log, k)
}

/// The last look at the clock in `log` gave `now`.
pub open spec fn is_last_time(log: Log, now: InstantView) -> bool {
  exists |k: int| #[trigger] is_last_time_at(log, now, k)
}

pub open spec fn is_last_time_at(log: Log, now: InstantView, k: int) -> bool {
  &&& 0 <= k < log.len()
  &&& log[k] == ReactorEvent::Outbound(OutboundCall::GetCurrentTime { timestamp: now })
  &&& forall |later: int| k < later < log.len() ==> !#[trigger] is_get_current_time_at(log, later)
}

/// Of `timers`, exactly those that are due by `now` are gone from `left`.
pub open spec fn due_are_gone(
  timers: IMap<ResourceIdView, (InstantView, ResourceIdView, int)>,
  now: InstantView,
  left: IMap<ResourceIdView, (InstantView, ResourceIdView, int)>,
) -> bool {
  forall |id: ResourceIdView| #[trigger] left.contains_key(id) <==> timers.contains_key(id) && timers[id].0 > now
}

/// The log of one `park` that began with the log `before` and with `timers` registered: it
/// looked at the clock, polled for no longer than allowed, removed the timers that were due when it looked (and
/// deregistered none and set no waker, so the log has a wake of each), and handled each event it polled, once
/// and in order. If the poll failed, `park` returns that error.
pub open spec fn is_one_park(
  before: Log,
  after: Log,
  asked: Option<DurationView>,
  timers: IMap<ResourceIdView, (InstantView, ResourceIdView, int)>,
  left: IMap<ResourceIdView, (InstantView, ResourceIdView, int)>,
  polled: Seq<IoEvent>,
  result: IoResultView<()>,
) -> bool {
  let n = before.len() as int;
  &&& after.len() > n + 3
  &&& after.subrange(0, n) == before
  &&& after[n] == ReactorEvent::Inbound(InboundCall::Park { timeout: asked, result: None })
  &&& after[n + 1] matches ReactorEvent::Outbound(OutboundCall::GetCurrentTime { timestamp: now })
  &&& after[n + 2] matches ReactorEvent::Outbound(OutboundCall::PollEvents { timeout: wait, result: found })
  &&& waits_no_longer(wait, asked, now, timers)
  &&& due_are_gone(timers, now, left)
  &&& found == match result {
        IoResultView::Ok(_) => IoResultView::Ok(polled.len()),
        IoResultView::Err(e) => IoResultView::Err(e),
      }
  &&& handled(after) == handled(before) + views(polled)
  &&& forall |k: int| n <= k < after.len() ==>
        !(#[trigger] is_deregister_timer_at(after, k)) && !is_succ_set_waker_at(after, k)
  &&& after.last() == ReactorEvent::Inbound(InboundCall::Park { timeout: asked, result: Some(result) })
}

pub proof fn handled_push(l: Log, e: ReactorEvent)
  ensures
    handled(l.push(e)) == match e {
      ReactorEvent::Outbound(OutboundCall::IoEventReady { event }) => handled(l).push(event),
      _ => handled(l),
    },
{
  assert(l.push(e).drop_last() =~= l);
}

pub proof fn handled_nothing_new(l: Log, longer: Log)
  requires
    l.len() <= longer.len(),
    forall |k: int| 0 <= k < l.len() ==> longer[k] == l[k],
    forall |k: int| l.len() <= k < longer.len() ==> !is_io_event_ready(#[trigger] longer[k]),
  ensures handled(longer) == handled(l),
  decreases longer.len(),
{
  if longer.len() == l.len() {
    assert(longer =~= l);
  } else {
    let shorter = longer.drop_last();
    assert forall |k: int| l.len() <= k < shorter.len() implies !is_io_event_ready(#[trigger] shorter[k]) by {
      assert(shorter[k] == longer[k]);
    };
    handled_nothing_new(l, shorter);
    assert(!is_io_event_ready(longer[longer.len() - 1]));
  }
}

/// What a `park` that goes through these logs handled. From `polled` to `waked` it only wakes timers.
pub proof fn one_park(l0: Log, l1: Log, l2: Log, polled: Log, waked: Log, before_end: Log, end: Log)
  requires
    l1.len() == l0.len() + 1, l2.len() == l0.len() + 2, polled.len() == l0.len() + 3,
    waked.len() >= polled.len(), before_end.len() >= waked.len(), end.len() == before_end.len() + 1,
    l1 == l0.push(l1.last()), l2 == l1.push(l2.last()), polled == l2.push(polled.last()), end == before_end.push(end.last()),
    !is_io_event_ready(l1.last()), !is_io_event_ready(l2.last()), !is_io_event_ready(polled.last()),
    !is_io_event_ready(end.last()),
    forall |k: int| 0 <= k < polled.len() ==> waked[k] == polled[k],
    forall |k: int| polled.len() <= k < waked.len() ==> !(#[trigger] is_io_event_ready_at(waked, k)),
    forall |k: int| 0 <= k < waked.len() ==> before_end[k] == waked[k],
  ensures
    end.subrange(0, l0.len() as int) == l0,
    forall |k: int| 0 <= k < polled.len() ==> end[k] == polled[k],
    handled(waked) == handled(l0),
    handled(end) == handled(before_end),
{
  handled_push(l0, l1.last());
  handled_push(l1, l2.last());
  handled_push(l2, polled.last());
  assert forall |k: int| polled.len() <= k < waked.len() implies !is_io_event_ready(#[trigger] waked[k]) by {
    assert(!is_io_event_ready_at(waked, k));
  };
  handled_nothing_new(polled, waked);
  handled_push(before_end, end.last());
  assert forall |k: int| 0 <= k < polled.len() implies end[k] == polled[k] by {
    assert(before_end[k] == waked[k]);
  };
  assert(end.subrange(0, l0.len() as int) =~= l0);
}

}
