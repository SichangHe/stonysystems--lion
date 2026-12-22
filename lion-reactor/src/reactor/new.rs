use crate::reactor::Reactor;
use crate::resource_slab::ResourceSlab;
use crate::io_driver::IoDriver;
use crate::io_resource::Registrations;
use lion_timer_wheel::TimerWheel;
use std::sync::Arc;
use crate::types::{InterruptHandle, InterruptHandleInner, IoError, IoEventQueue, IoResult, Poll};
use crate::invariants::*;
use crate::invariants::data_inv::*;
use crate::spec::predicates::*;
use vstd::prelude::*;

verus! {

impl Reactor {
  // The only remaining trust in construction: creating the OS handles (mio
  // poll / event queue / cross-thread waker). No semantic ensures — an opaque
  // effect. Everything downstream of these handles is assembled and PROVEN in
  // `new` below.
  #[verifier::external_body]
  fn mio_setup() -> (result: IoResult<(Poll, Arc<IoDriver>, IoEventQueue, InterruptHandle)>)
  {
    let poll = match mio::Poll::new() {
      Ok(p) => p,
      Err(e) => return IoResult::Err(IoError { inner: e }),
    };

    let io = match IoDriver::new(&poll) {
      Ok(io) => io,
      Err(e) => return IoResult::Err(IoError { inner: e }),
    };

    let events = mio::Events::with_capacity(1024);

    let waker = match mio::Waker::new(poll.registry(), crate::reactor::ext::INTERRUPT) {
      Ok(w) => w,
      Err(e) => return IoResult::Err(IoError { inner: e }),
    };

    let interrupt_handle = InterruptHandle {
      inner: InterruptHandleInner::new(waker),
    };

    IoResult::Ok((
      Poll { inner: poll },
      io,
      IoEventQueue { inner: events },
      interrupt_handle,
    ))
  }

  // VERIFIED base case: all 8 initialization invariants are PROVEN of the
  // freshly assembled reactor (empty ghost log, empty wheel/slab, next_rid = 1)
  // — formerly this whole function was external_body and the ensures were
  // assumed wholesale (the old "largest single trust point").
  pub fn new() -> (result: IoResult<(Self, InterruptHandle)>)
    ensures
      match result {
        IoResult::Ok((reactor, _)) => {
          reactor_wf(reactor.log@, reactor.next_resource_id as nat) &&
          timer_impl_inv(reactor.resources.timer_set_view(), reactor.resources.timer_map_view(), reactor.next_resource_id as nat) &&
          slab_alloc_inv(reactor.resources@, reactor.next_resource_id as nat) &&
          free_rids_wf(reactor.free_rids@, reactor.log@, reactor.resources@, reactor.next_resource_id as nat) &&
          data_inv(
            reactor.resources.timer_set_view(), reactor.resources.timer_map_view(),
            reactor.resources.timer_wakers_view(), reactor.resources.read_wakers_view(), reactor.resources.write_wakers_view(),
            reactor.log@,
          ) &&
          wheel_slab_consistent(reactor.wheel@, reactor.resources.timer_map_view()) &&
          reactor.wakers_held() &&
          reactor.wheel.full_wf() &&
          reactor.resources.slab_wf()
        },
        IoResult::Err(_) => true,
      }
  {
    let handles = match Self::mio_setup() {
      IoResult::Ok(t) => t,
      IoResult::Err(e) => return IoResult::Err(e),
    };
    let (poll, io, events, interrupt_handle) = handles;

    let wheel = TimerWheel::new();
    let resources = ResourceSlab::new();

    let reactor = Reactor {
      next_resource_id: 1,
      poll,
      events,
      wheel,
      resources,
      io,
      log: Ghost(Seq::empty()),
      free_rids: Vec::new(),
      pending_deregister: None,
      registrations: Tracked(Registrations { refs: Map::tracked_empty(), keys: Map::tracked_empty() }),
    };

    proof {
      let l = reactor.log@;
      let nrid = reactor.next_resource_id as nat;
      reactor.wheel.ids();
      assert(l.len() == 0);
      assert(reactor.free_rids@ =~= Seq::<u64>::empty());

      // reactor_wf: reactor_inv + reactor_ext_inv + alloc_inv — every clause is
      // an index-guarded forall over the (empty) log, hence vacuous; plus
      // next_rid = 1 >= 1.
      assert(reactor_wf(l, nrid));

      // timer_impl_inv over the empty timer set/map (ResourceSlab::new ensures).
      assert(reactor.resources.timer_set_view().finite());
      assert(timer_impl_inv(reactor.resources.timer_set_view(), reactor.resources.timer_map_view(), nrid));

      // slab_alloc_inv over the empty slab view.
      assert(reactor.resources@ =~= IMap::<nat, crate::spec::types::ResourceSlotView>::empty());
      assert(slab_alloc_inv(reactor.resources@, nrid));

      // free_rids_wf is closed — discharged by its dedicated empty lemma.
      free_rids_wf_empty(l, reactor.resources@, nrid);

      // data_inv over empty views and the empty log.
      assert(data_inv(
        reactor.resources.timer_set_view(), reactor.resources.timer_map_view(),
        reactor.resources.timer_wakers_view(), reactor.resources.read_wakers_view(), reactor.resources.write_wakers_view(),
        l,
      ));

      // wheel_slab_consistent: both maps are empty (TimerWheel::new /
      // ResourceSlab::new ensures).
      assert(wheel_slab_consistent(reactor.wheel@, reactor.resources.timer_map_view()));
    }

    IoResult::Ok((reactor, interrupt_handle))
  }
}

}
