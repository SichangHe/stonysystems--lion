use vstd::prelude::*;
use crate::utilities::spec::events::*;

verus! {

pub type Log = Seq<UtilityEvent>;

pub open spec fn find_last_poll_begin(l: Log, i: int) -> int
  recommends 0 <= i < l.len()
  decreases i + 1 when i >= -1
{
  if i < 0 {
    -1
  } else if i < l.len() && is_poll_begin(l[i]) {
    i
  } else {
    find_last_poll_begin(l, i - 1)
  }
}

pub open spec fn current_poll_start(l: Log, i: int) -> int {
  find_last_poll_begin(l, i)
}

pub open spec fn in_current_poll_cycle(l: Log, action_idx: int, i: int) -> bool {
  let poll_start = current_poll_start(l, i);
  poll_start >= 0 && action_idx >= poll_start && action_idx <= i
}

pub open spec fn has_defer_in_current_poll(l: Log, i: int) -> bool {
  exists |j: int|
    #![trigger l[j]]
    in_current_poll_cycle(l, j, i) &&
    is_defer(l[j])
}

pub open spec fn has_pass_waker_in_current_poll(l: Log, i: int) -> bool {
  exists |j: int|
    #![trigger l[j]]
    in_current_poll_cycle(l, j, i) &&
    is_pass_waker(l[j])
}

// NOTE (boundary): dereg AT the endpoint counts here (k <= end), unlike is_timer_active's strict < i; at call sites the endpoint is a PollEnd so no dereg can occupy it.
pub open spec fn timer_deregistered_after_in_poll(l: Log, rid: RID, reg_idx: int, end: int) -> bool {
  exists |k: int|
    #![trigger l[k]]
    reg_idx < k <= end &&
    is_deregister_timer(l[k]) &&
    get_resource_id(l[k]) == Some(rid)
}

pub open spec fn has_active_timer_with_waker(l: Log, i: int) -> bool {
  exists |t: int| #[trigger] waits_for_timer(l, t, i)
}

/// `reading` says which direction: reading or writing.
pub open spec fn covers(interest: Interest, reading: bool) -> bool {
  match interest {
    Interest::Readable => reading,
    Interest::Writable => !reading,
    Interest::ReadableWritable => true,
  }
}

/// At t the task set a waker for a socket in this direction, successfully.
pub open spec fn sets_waker(e: UtilityEvent, rid: RID, reading: bool) -> bool {
  match e {
    UtilityEvent::Outbound(OutboundCall::SetWaker { resource_id, interest, result: Some(()) }) =>
      resource_id == rid && covers(interest, reading),
    _ => false,
  }
}

/// At i, the task still waits for what it asked for at t, in the same poll: that the socket can be read, or written. Since t it
/// did not set another waker for that, and did not drop the socket. It does not matter who opened the socket.
pub open spec fn waits_for_socket(l: Log, t: int, reading: bool, i: int) -> bool {
  &&& 0 <= t < l.len() && in_current_poll_cycle(l, t, i)
  &&& is_succ_set_waker(l[t]) && sets_waker(l[t], get_resource_id(l[t]).unwrap(), reading)
  &&& forall |k: int| t < k <= i ==> !sets_waker(#[trigger] l[k], get_resource_id(l[t]).unwrap(), reading)
        && !(is_deregister_io(l[k]) && get_resource_id(l[k]) == get_resource_id(l[t]))
}

/// The same for the timer that it set at t.
pub open spec fn waits_for_timer(l: Log, t: int, i: int) -> bool {
  &&& 0 <= t < l.len() && in_current_poll_cycle(l, t, i)
  &&& is_register_timer(l[t])
  &&& !timer_deregistered_after_in_poll(l, get_resource_id(l[t]).unwrap(), t, i)
}

pub open spec fn has_active_io_with_waker(l: Log, i: int) -> bool {
  exists |t: int, reading: bool| #[trigger] waits_for_socket(l, t, reading, i)
}

pub open spec fn has_active_wakeup_source(l: Log, i: int) -> bool {
  has_active_timer_with_waker(l, i) ||
  has_active_io_with_waker(l, i) ||
  has_defer_in_current_poll(l, i) ||
  has_pass_waker_in_current_poll(l, i)
}

// === Small logs that show what the definitions say at their borders ===

proof fn empty_log_waits_for_nothing()
  ensures
    !has_active_wakeup_source(Seq::<UtilityEvent>::empty(), 0),
{
  reveal_with_fuel(find_last_poll_begin, 3);
}

spec fn seven() -> RID { ResourceId { worker: 0, number: 7 } }

spec fn begins() -> UtilityEvent { UtilityEvent::Inbound(InboundCall::Poll { result: None }) }

spec fn pending() -> UtilityEvent { UtilityEvent::Inbound(InboundCall::Poll { result: Some(PollResult::Pending) }) }

spec fn sets(interest: Interest) -> UtilityEvent {
  UtilityEvent::Outbound(OutboundCall::SetWaker { resource_id: seven(), interest, result: Some(()) })
}

/// A second waker for writing leaves the one for reading alone. A second one for reading, or a drop of the socket, does not.
proof fn what_ends_the_wait_for_a_socket()
  ensures
    ({
      let l = seq![begins(), sets(Interest::Readable), sets(Interest::Writable), pending()];
      waits_for_socket(l, 1, true, 3) && waits_for_socket(l, 2, false, 3) && !waits_for_socket(l, 1, false, 3)
    }),
    ({
      let l = seq![begins(), sets(Interest::Readable), sets(Interest::ReadableWritable), pending()];
      !waits_for_socket(l, 1, true, 3) && waits_for_socket(l, 2, true, 3)
    }),
    ({
      let l = seq![
        begins(), sets(Interest::Readable), UtilityEvent::Outbound(OutboundCall::DeregisterIo { resource_id: seven() }), pending(),
      ];
      !has_active_wakeup_source(l, 3)
    }),
{
  reveal_with_fuel(find_last_poll_begin, 5);
  let l = seq![begins(), sets(Interest::Readable), sets(Interest::ReadableWritable), pending()];
  assert(sets_waker(l[2], seven(), true));
  let l3 = seq![
    begins(), sets(Interest::Readable), UtilityEvent::Outbound(OutboundCall::DeregisterIo { resource_id: seven() }), pending(),
  ];
  assert(is_deregister_io(l3[2]));
  assert forall |t: int, reading: bool| !#[trigger] waits_for_socket(l3, t, reading, 3) by {
    if t == 1 { assert(!waits_for_socket(l3, 1, reading, 3)); }
  }
}

/// Only the latest poll counts, and a timer that was dropped in it does not, even if the drop came too late.
proof fn what_ends_the_wait_for_a_timer()
  ensures
    ({
      let timer = UtilityEvent::Outbound(OutboundCall::RegisterTimer { resource_id: seven(), deadline: 10 });
      let drops = UtilityEvent::Outbound(OutboundCall::DeregisterTimer { resource_id: seven(), result: false });
      &&& waits_for_timer(seq![begins(), timer, pending()], 1, 2)
      &&& !waits_for_timer(seq![begins(), timer, drops, pending()], 1, 3)
      &&& !waits_for_timer(seq![begins(), timer, pending(), begins(), pending()], 1, 4)
      &&& !waits_for_timer(seq![timer], 0, 0)
    }),
{
  reveal_with_fuel(find_last_poll_begin, 6);
  let timer = UtilityEvent::Outbound(OutboundCall::RegisterTimer { resource_id: seven(), deadline: 10 });
  let drops = UtilityEvent::Outbound(OutboundCall::DeregisterTimer { resource_id: seven(), result: false });
  let l = seq![begins(), timer, drops, pending()];
  assert(is_deregister_timer(l[2]) && get_resource_id(l[2]) == Some(seven()));
}

}
