use crate::layer::*;
use lion_liveness::utilities::spec::events::*;
use vstd::prelude::*;

// A second library in the same program, with events of its own.

verus! {

pub enum Event {
  Missed { key: u64 },
}

pub open spec fn written(e: Event) -> NonRuntimeEvent {
  NonRuntimeEvent {
    path: "lion_user_program::cache::Event"@,
    fields: match e { Event::Missed { key } => map![0nat => 0int, 1nat => key as int] },
  }
}

/// It never finds anything.
pub fn look_up(key: u64, Tracked(log): Tracked<&mut TaskLog>) -> (r: Option<u64>)
  ensures
    r is None,
    old(log).grows_to(*final(log), seq![UtilityEvent::NonRuntime(written(Event::Missed { key }))]),
{
  proof { log.add(written(Event::Missed { key })); }
  None
}

}
