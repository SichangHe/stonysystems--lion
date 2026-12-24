use crate::reactor::Reactor;
use crate::io_resource::{IoResource, Marked};
use crate::spec::log::*;
use crate::spec::types::ResourceIdView;
use std::sync::Arc;
use crate::types::{
  Duration, Instant, Interest, IoEvent, IoResult, ResourceId, Source, Waker,
};
use vstd::prelude::*;

// Ghost-log action macro: the ONE definition of the "ghost-log shape" trusted
// on the reactor side. Every expansion is an external_body method whose whole
// contract is (a) append exactly the given event to the log and (b) leave every
// other Reactor field (next_resource_id / wheel / resources / free_rids)
// unchanged. Auditing the frame clauses of all begin/end log actions reduces
// to auditing this macro body once.
//
// macro_rules! cannot live inside verus! (proc macro), so each expansion emits
// its own `verus! { impl Reactor { .. } }` block; the event is captured as raw
// token trees because verus spec syntax (`@`, deep_view) is not plain rust expr.
macro_rules! reactor_log_action {
  ($(#[$attr:meta])* $vis:vis fn $name:ident(&mut self $(, $arg:ident: $ty:ty)* $(,)?) => $($event:tt)*) => {
    verus! {
      impl Reactor {
        $(#[$attr])*
        #[verifier::external_body]
        $vis fn $name(&mut self $(, $arg: $ty)*)
          ensures
            final(self).log@ == old(self).log@.push($($event)*),
            final(self).next_resource_id == old(self).next_resource_id,
            final(self).wheel == old(self).wheel,
            final(self).resources == old(self).resources,
            final(self).free_rids == old(self).free_rids,
            final(self).registrations == old(self).registrations,
            final(self).io_wakers == old(self).io_wakers,
            final(self).pending_deregister == old(self).pending_deregister,
        { }
      }
    }
  };
}

reactor_log_action! {
  pub fn park_begin_action(&mut self, timeout: Option<Duration>) =>
    ReactorEvent::Inbound(InboundCall::Park {
      timeout: timeout.deep_view(), result: None,
    })
}

reactor_log_action! {
  pub fn park_end_action(&mut self, timeout: Option<Duration>, result: &IoResult<()>) =>
    ReactorEvent::Inbound(InboundCall::Park {
      timeout: timeout.deep_view(), result: Some(result@),
    })
}

reactor_log_action! {
  pub fn register_io_begin_action(&mut self, source: &Source, interest: Interest) =>
    ReactorEvent::Inbound(InboundCall::RegisterIoResource {
      source: source@, interest: interest@, result: None,
    })
}

reactor_log_action! {
  pub fn register_io_end_action(&mut self, source: &Source, interest: Interest, result: &IoResult<Arc<IoResource>>) =>
    ReactorEvent::Inbound(InboundCall::RegisterIoResource {
      source: source@, interest: interest@, result: Some(result@),
    })
}

reactor_log_action! {
  pub fn deregister_io_begin_action(&mut self, resource_id: ResourceId) =>
    ReactorEvent::Inbound(InboundCall::DeregisterIoResource {
      resource_id: resource_id@, result: None,
    })
}

reactor_log_action! {
  pub fn deregister_io_end_action(&mut self, resource_id: ResourceId, result: &IoResult<()>) =>
    ReactorEvent::Inbound(InboundCall::DeregisterIoResource {
      resource_id: resource_id@, result: Some(result@),
    })
}

reactor_log_action! {
  pub fn set_waker_begin_action(&mut self, resource_id: ResourceId, interest: Interest, waker: &Waker) =>
    ReactorEvent::Inbound(InboundCall::SetWaker {
      resource_id: resource_id@, interest: interest@, waker: waker@, result: None,
    })
}

reactor_log_action! {
  pub fn set_waker_end_action(&mut self, resource_id: ResourceId, interest: Interest, waker: &Waker) =>
    ReactorEvent::Inbound(InboundCall::SetWaker {
      resource_id: resource_id@, interest: interest@, waker: waker@,
      result: Some(crate::spec::types::IoResultView::Ok(())),
    })
}

reactor_log_action! {
  #[inline]
  pub fn register_timer_begin_action(&mut self, deadline: Instant, waker: &Waker) =>
    ReactorEvent::Inbound(InboundCall::RegisterTimer {
      deadline: deadline@, waker: waker@, result: None,
    })
}

reactor_log_action! {
  #[inline]
  pub fn register_timer_end_action(&mut self, deadline: Instant, waker: &Waker, result: &IoResult<ResourceId>) =>
    ReactorEvent::Inbound(InboundCall::RegisterTimer {
      deadline: deadline@, waker: waker@, result: Some(result@),
    })
}

reactor_log_action! {
  #[inline]
  pub fn deregister_timer_begin_action(&mut self, resource_id: ResourceId, result: Ghost<bool>) =>
    ReactorEvent::Inbound(InboundCall::DeregisterTimer {
      resource_id: resource_id@,
      result: result@,
    })
}

// Ghost-log shape trust only: appends the GetCurrentTime event recording `t`,
// touches nothing else. No semantic claim about the timestamp value.
reactor_log_action! {
  fn log_get_current_time_action(&mut self, t: Instant) =>
    ReactorEvent::Outbound(OutboundCall::GetCurrentTime {
      timestamp: t@,
    })
}

verus! {

impl Reactor {
  #[verifier::external_body]
  pub(crate) fn register_io_source_action(
    &mut self,
    source: &mut Source,
    resource: &Arc<IoResource>,
    interest: Interest,
  ) -> (result: IoResult<()>)
    requires
      // `poll_events_action` tells resources apart by ID.
      !old(self).registrations.resources().contains_key(resource@),
    ensures
      final(self).registrations.resources() == if result is Ok {
        old(self).registrations.resources().insert(resource@, **resource)
      } else {
        old(self).registrations.resources()
      },
      final(self).registrations.sources() == if result is Ok {
        old(self).registrations.sources().insert(resource@, old(source)@)
      } else {
        old(self).registrations.sources()
      },
      final(source)@ == old(source)@,
      final(self).log@ == old(self).log@.push(ReactorEvent::Outbound(OutboundCall::RegisterIoResource {
        source: final(source)@, resource_id: resource@, interest: interest@, result: result@,
      })),
      final(self).next_resource_id == old(self).next_resource_id,
      final(self).wheel == old(self).wheel,
      final(self).resources == old(self).resources,
      final(self).free_rids == old(self).free_rids,
      final(self).io_wakers == old(self).io_wakers,
      final(self).pending_deregister == old(self).pending_deregister,
  {
    self.registrations.driver().register(resource, source, interest)
  }

  #[verifier::external_body]
  pub(crate) fn deregister_io_source_action(
    &mut self,
    source: &mut Source,
    resource: &Arc<IoResource>,
  ) -> (result: IoResult<()>)
    requires
      old(self).is_registered(**resource),
      old(self).registrations.sources()[resource@] == old(source)@,
    ensures
      final(self).registrations.resources() == old(self).registrations.resources(),
      final(self).registrations.sources() == old(self).registrations.sources().remove(resource@),
      final(source)@ == old(source)@,
      final(self).log@ == old(self).log@.push(ReactorEvent::Outbound(OutboundCall::DeregisterIoResource {
        source: final(source)@, resource_id: resource@, result: result@,
      })),
      final(self).next_resource_id == old(self).next_resource_id,
      final(self).wheel == old(self).wheel,
      final(self).resources == old(self).resources,
      final(self).free_rids == old(self).free_rids,
      final(self).io_wakers == old(self).io_wakers,
      final(self).pending_deregister == old(self).pending_deregister,
  {
    self.registrations.driver().deregister(resource, source)
  }

  #[verifier::external_body]
  pub(crate) fn poll_events_action(&mut self, timeout: Option<Duration>)
    -> (result: IoResult<Vec<IoEvent>>)
    requires old(self).registrations.has_freed(),
    ensures
      final(self).registrations.polled() == match result { IoResult::Ok(events) => events@, IoResult::Err(_) => Seq::empty() },
      result matches IoResult::Ok(events) ==> forall |i: int| 0 <= i < events@.len() ==>
        final(self).registrations.has((#[trigger] events@[i]).resource),
      final(self).log@ == old(self).log@.push(ReactorEvent::Outbound(OutboundCall::PollEvents {
        timeout: timeout.deep_view(),
        result: match result@ {
          crate::spec::types::IoResultView::Ok(_) => crate::spec::types::IoResultView::Ok(
            match result {
              IoResult::Ok(ref evs) => evs@.len() as nat,
              IoResult::Err(_) => 0nat,
            }
          ),
          crate::spec::types::IoResultView::Err(e) => crate::spec::types::IoResultView::Err(e),
        },
      })),
      final(self).next_resource_id == old(self).next_resource_id,
      final(self).wheel == old(self).wheel,
      final(self).resources == old(self).resources,
      final(self).free_rids == old(self).free_rids,
      final(self).registrations.resources() == old(self).registrations.resources(),
      final(self).registrations.sources() == old(self).registrations.sources(),
      final(self).io_wakers == old(self).io_wakers,
      final(self).pending_deregister == old(self).pending_deregister,
  {
    self.registrations.poll(timeout)
  }

  /// Logs that a polled event was handled, once its resource is marked ready. Also wakes the waker
  /// that was set elsewhere, which has no place in this log.
  #[verifier::external_body]
  pub(crate) fn io_event_ready_action(&mut self, event: &IoEvent, elsewhere: Option<Waker>, marked: Tracked<Marked>)
    requires
      marked@.event() == *event,
      marked@.elsewhere() == crate::io_resource::waker_view(elsewhere),
      old(self).registrations.polled().contains(*event),
    ensures
      final(self).log@ == old(self).log@.push(ReactorEvent::Outbound(OutboundCall::IoEventReady {
        event: event@,
      })),
      final(self).next_resource_id == old(self).next_resource_id,
      final(self).wheel == old(self).wheel,
      final(self).resources == old(self).resources,
      final(self).free_rids == old(self).free_rids,
      final(self).registrations == old(self).registrations,
      final(self).io_wakers == old(self).io_wakers,
      final(self).pending_deregister == old(self).pending_deregister,
  {
    if let Some(waker) = elsewhere {
      crate::types::waker::wake_in_park(waker);
    }
  }

  // Publishes the park-cycle clock observation to the thread-local cache in
  // the trusted handle layer (see handle.rs CACHED_NOW). No claims: the cache
  // lives entirely outside the verified state; readers treat it as an
  // optimization hint with a real-clock fallback.
  #[inline]
  #[verifier::external_body]
  fn publish_cached_now(now: Instant) {
    crate::handle::store_cached_now(now.inner);
  }

  // VERIFIED monotonicity by construction: the raw clock reading is clamped to
  // wheel.elapsed, so `result.inner >= wheel.elapsed` is proven, not trusted.
  // On a well-behaved platform clock (std::time::Instant is monotonic) the
  // clamp branch is dead and behavior is bit-identical to returning now();
  // if the clock ever regressed, time holds at `elapsed` (conservative for
  // timer liveness: never fires a timer early, never moves time backward).
  pub fn get_current_time_action(&mut self) -> (result: Instant)
    ensures
      final(self).log@ == old(self).log@.push(ReactorEvent::Outbound(OutboundCall::GetCurrentTime {
        timestamp: result@,
      })),
      final(self).next_resource_id == old(self).next_resource_id,
      final(self).wheel == old(self).wheel,
      final(self).resources == old(self).resources,
      final(self).free_rids == old(self).free_rids,
      final(self).registrations == old(self).registrations,
      final(self).io_wakers == old(self).io_wakers,
      final(self).pending_deregister == old(self).pending_deregister,
      result.inner >= old(self).wheel.elapsed,
  {
    let raw = Instant::now();
    let now = if raw.inner >= self.wheel.elapsed {
      raw
    } else {
      Instant { inner: self.wheel.elapsed }
    };
    Self::publish_cached_now(now);
    self.log_get_current_time_action(now);
    now
  }

  #[inline]
  #[verifier::external_body]
  pub fn wake_task_action(&mut self, waker: Waker, source_rid: Ghost<ResourceIdView>)
    ensures
      final(self).log@ == old(self).log@.push(ReactorEvent::Outbound(OutboundCall::WakeTask {
        waker: waker@, source_rid: source_rid@,
      })),
      final(self).next_resource_id == old(self).next_resource_id,
      final(self).wheel == old(self).wheel,
      final(self).resources == old(self).resources,
      final(self).free_rids == old(self).free_rids,
      final(self).registrations == old(self).registrations,
      final(self).io_wakers == old(self).io_wakers,
      final(self).pending_deregister == old(self).pending_deregister,
  {
    crate::types::waker::wake_in_park(waker);
  }
}

} // end verus!
