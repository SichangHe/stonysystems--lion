use vstd::prelude::*;
use lion_utility_spec::view_types::*;
use crate::net::tcp::method::IoMethod;
use crate::net::tcp::proof::*;

verus! {

// The verified io kernel. `rid` is the reactor io-resource token (set when the
// socket is registered, cleared on drop); `log` is the ghost logical event log. The glue
// performs the real reactor effects (register/set_waker/deregister) and the real
// socket syscalls; the kernel records them and maintains the universal invariant.
pub struct IoKernel {
  pub rid: Option<u64>,
  pub log: Ghost<IoLog>,
}

pub open spec fn opt_rid_view(rid: Option<u64>) -> Option<ResourceIdView> {
  match rid {
    Some(x) => Some(x as nat),
    None => None,
  }
}

pub open spec fn well_formed(k: IoKernel) -> bool {
  wf(k.log@, opt_rid_view(k.rid))
}

// The kernel's decision for one io poll, returned to the glue: Arm means "this
// poll suspends — return Pending and set the waker"; Complete means "return
// Ready". The glue must follow this decision (it no longer decides on its own).
pub enum IoAction {
  Complete,
  Arm,
}

/// `after` is `before` and one poll, by some waker.
pub open spec fn logs_poll(before: IoLog, after: IoLog, rid: ResourceIdView, m: IoMethod, out: IoOutcome) -> bool {
  exists |w: WakerView| after == before + #[trigger] io_step_segment(rid, w, m, out)
}

impl IoKernel {
  // No reactor knows the socket yet, so no poll may suspend.
  pub fn new() -> (s: IoKernel)
    ensures
      well_formed(s),
      s.rid is None && s.log@ == IoLog::empty() && never_deregistered(s.log@),
  {
    let s = IoKernel { rid: None, log: Ghost(IoLog::empty()) };
    proof { lemma_io_empty(); }
    s
  }

  // Record that a reactor registered the socket, under this token. Only once.
  pub fn register_step(&mut self, reg_rid: u64)
    requires well_formed(*old(self)), old(self).rid is None, never_deregistered(old(self).log@),
    ensures
      well_formed(*final(self)),
      final(self).rid == Some(reg_rid),
      final(self).log@ == old(self).log@ + register_segment(reg_rid as nat),
  {
    let ghost old_log = self.log@;
    self.rid = Some(reg_rid);
    proof {
      lemma_io_register_preserves(old_log, reg_rid as nat);
      self.log@ = old_log + register_segment(reg_rid as nat);
    }
  }

  // Decide and record one io poll cycle from the raw observations the glue made:
  // `was_ready` (reactor said the resource was ready) and `would_block` (the real
  // syscall returned WouldBlock). The kernel DECIDES to suspend exactly when the
  // resource was not ready or the op would block — and in that (and only that)
  // case the recorded segment arms a waker. The decision is returned so the glue
  // cannot suspend without the kernel having recorded the arm. (The waker token
  // is still an internal ghost; its identity with the real cx.waker() remains a
  // trusted glue detail.)
  pub fn poll_step(&mut self, m: IoMethod, was_ready: bool, would_block: bool) -> (a: IoAction)
    requires
      well_formed(*old(self)),
      old(self).rid is Some || (was_ready && !would_block),
    ensures
      well_formed(*final(self)),
      (a is Arm) <==> (!was_ready || would_block),
      final(self).rid == old(self).rid,
      never_deregistered(old(self).log@) ==> never_deregistered(final(self).log@),
      logs_poll(old(self).log@, final(self).log@, old(self).rid.unwrap() as nat, m,
        if a is Arm { IoOutcome::WouldBlock } else { IoOutcome::Ready }),
  {
    let arm = !was_ready || would_block;
    let ghost w: WakerView = arbitrary();
    let ghost old_log = self.log@;
    let ghost rid_v = self.rid.unwrap() as nat;
    let ghost out = if arm { IoOutcome::WouldBlock } else { IoOutcome::Ready };
    proof {
      lemma_io_poll_preserves(old_log, rid_v, opt_rid_view(self.rid), w, m, out);
      if never_deregistered(old_log) { lemma_poll_deregisters_nothing(old_log, rid_v, w, m, out); }
      self.log@ = old_log + io_step_segment(rid_v, w, m, out);
    }
    if arm { IoAction::Arm } else { IoAction::Complete }
  }

  // Record dropping the resource (deregister), preserving the invariant.
  pub fn drop_step(&mut self)
    requires well_formed(*old(self)),
    ensures
      well_formed(*final(self)),
      final(self).rid is None,
      final(self).log@ == old(self).log@
        + if old(self).rid is Some { drop_segment(old(self).rid.unwrap() as nat) } else { Seq::empty() },
  {
    if let Some(r) = self.rid {
      let ghost old_log = self.log@;
      let ghost rid_v = r as nat;
      self.rid = None;
      proof {
        lemma_io_drop_preserves(old_log, rid_v);
        self.log@ = old_log + drop_segment(rid_v);
      }
    }
  }
}

}
