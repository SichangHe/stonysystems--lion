use vstd::prelude::*;

verus! {

// Hands out ghost IDs that are never reused. Ghost-only: it is held in a
// `Tracked<..>` field, so it costs nothing at runtime.
pub tracked struct GhostIdAllocator {
  ghost next: nat,
}

impl GhostIdAllocator {
  // The next unused ghost ID. Every ghost ID handed out so far is below it.
  pub closed spec fn next(&self) -> nat {
    self.next
  }

  pub proof fn new() -> (tracked a: GhostIdAllocator)
    ensures a.next() == 0,
  {
    GhostIdAllocator { next: 0 }
  }

  // Take the next ghost ID: returns the old `next`, and `next` goes up by one.
  pub proof fn take(tracked &mut self) -> (id: nat)
    ensures
      id == old(self).next(),
      final(self).next() == old(self).next() + 1,
  {
    let id = self.next;
    self.next = (self.next + 1) as nat;
    id
  }
}

}
