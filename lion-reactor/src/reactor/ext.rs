use crate::reactor::Reactor;
use crate::io_resource::{IoResource, IoResourcePtr};
use crate::spec::log::*;
use crate::spec::types::ResourceIdView;
use std::sync::Arc;
use crate::types::{
  Duration, Instant, Interest, IoEvent, IoMode, IoResult,
  IoError, ResourceId, Source, Waker,
};
use vstd::prelude::*;

pub(crate) fn interest_to_mio(interest: Interest) -> mio::Interest {
  match (interest.readable, interest.writable) {
    (true, true) => mio::Interest::READABLE.add(mio::Interest::WRITABLE),
    (true, false) => mio::Interest::READABLE,
    (false, true) => mio::Interest::WRITABLE,
    (false, false) => mio::Interest::READABLE,
  }
}

/// Not the address of any resource.
pub(crate) const INTERRUPT: mio::Token = mio::Token(0);

fn collect_io_events(mio_events: &mio::event::Events) -> Vec<IoEvent> {
  let mut events = Vec::with_capacity(64);
  for e in mio_events.iter() {
    if e.token() == INTERRUPT {
      continue;
    }
    let resource = || IoResourcePtr::from_token(e.token());
    let error = e.is_error();
    let read_closed = e.is_read_closed();
    let write_closed = e.is_write_closed();
    if e.is_readable() {
      events.push(IoEvent {
        resource: resource(),
        mode: IoMode::Readable,
        error,
        read_closed,
        write_closed,
      });
    }
    if e.is_writable() {
      events.push(IoEvent {
        resource: resource(),
        mode: IoMode::Writable,
        error,
        read_closed,
        write_closed,
      });
    }
  }
  events
}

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
  pub fn deregister_timer_begin_action(&mut self, resource_id: ResourceId) =>
    ReactorEvent::Inbound(InboundCall::DeregisterTimer {
      resource_id: resource_id@,
      result: true,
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
  pub fn new_io_resource(&self, id: ResourceId) -> (result: Arc<IoResource>)
    ensures result@ == id@,
  {
    IoResource::new(id, self.io.clone())
  }

  #[verifier::external_body]
  pub fn register_io_source_action(
    &mut self,
    source: &mut Source,
    resource: &Arc<IoResource>,
    interest: Interest,
  ) -> (result: IoResult<()>)
    ensures
      final(source)@ == old(source)@,
      final(self).log@ == old(self).log@.push(ReactorEvent::Outbound(OutboundCall::RegisterIoResource {
        source: final(source)@, resource_id: resource@, interest: interest@, result: result@,
      })),
      final(self).next_resource_id == old(self).next_resource_id,
      final(self).wheel == old(self).wheel,
      final(self).resources == old(self).resources,
      final(self).free_rids == old(self).free_rids,
  {
    resource.register(source, interest)
  }

  #[verifier::external_body]
  pub fn deregister_io_source_action(
    &mut self,
    source: &mut Source,
    resource: &Arc<IoResource>,
  ) -> (result: IoResult<()>)
    ensures
      final(source)@ == old(source)@,
      final(self).log@ == old(self).log@.push(ReactorEvent::Outbound(OutboundCall::DeregisterIoResource {
        source: final(source)@, resource_id: resource@, result: result@,
      })),
      final(self).next_resource_id == old(self).next_resource_id,
      final(self).wheel == old(self).wheel,
      final(self).resources == old(self).resources,
      final(self).free_rids == old(self).free_rids,
  {
    // SAFETY: as the callers of `ReactorHandle::deregister_io_resource` promise.
    unsafe { resource.deregister(source) }
  }

  #[verifier::external_body]
  pub fn poll_events_action(&mut self, timeout: Option<Duration>)
    -> (result: IoResult<Vec<IoEvent>>)
    ensures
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
  {
    // The events of the last poll are done with.
    self.io.free_released();
    let std_timeout = timeout.map(|d| std::time::Duration::from_millis(d.as_millis()));
    match self.poll.inner.poll(&mut self.events.inner, std_timeout) {
      Ok(()) => {
        let lion_events: Vec<IoEvent> = collect_io_events(&self.events.inner);
        IoResult::Ok(lion_events)
      }
      Err(e) => IoResult::Err(IoError { inner: e }),
    }
  }

  #[verifier::external_body]
  pub fn io_event_ready_action(&mut self, event: &IoEvent)
    ensures
      final(self).log@ == old(self).log@.push(ReactorEvent::Outbound(OutboundCall::IoEventReady {
        event: event@,
      })),
      final(self).next_resource_id == old(self).next_resource_id,
      final(self).wheel == old(self).wheel,
      final(self).resources == old(self).resources,
      final(self).free_rids == old(self).free_rids,
  { }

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
  {
    waker.inner.wake();
  }
}

} // end verus!
