use super::Executor;
use super::inv::*;
use crate::spec::log::*;
use crate::spec::fifo_queue::*;
use crate::proof::invariants::*;
use crate::proof::preservation::*;
use crate::proof::log_steps::*;
use vstd::prelude::*;

verus! {

/// `l0` to `l5`: the log after each step of a tick.
#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn after_tick(
  l0: Log, l1: Log, l2: Log, l3: Log, l4: Log, l5: Log, l6: Log, every: nat, per_tick: nat, polled: bool,
)
  requires
    executor_inv(l0, every, per_tick),
    steps_ok(l6, every),
    l1 == l0.push(l1.last()) && is_tick_begin(l1.last()),
    grows_by(l1, l2, is_prep()),
    grows_by(l2, l3, in_loop()),
    l4.len() > l3.len() && grows_by(l3, l4.drop_last(), is_prep()) && is_park(l4.last()),
    grows_by(l4, l5, in_loop()),
    l6 == l5.push(l6.last()) && is_tick_end(l6.last()),
    n_polls(l5) - n_polls(l4) + n_polls(l3) - n_polls(l2) >= per_tick
      || looks_in_vain_between(l5, l4.len() as int, l5.len() as int),
    polled ==> n_polls(l3) > n_polls(l2),
    has_live_entry(l0, l0.len() as int) ==> polled,
  ensures
    executor_inv(l6, every, per_tick),
{
  let (start, park, end) = (l0.len() as int, l4.len() - 1, l5.len() as int);
  let l3p = l4.drop_last();
  assert(grows_by(l4, l5, in_loop()) && grows_by(l2, l3, in_loop()));
  assert(l4 =~= l3p.push(l4.last()));
  assert forall |k: int| 0 <= k < l1.len() implies l2[k] == l1[k] by { assert(l1 =~= l2.subrange(0, l1.len() as int)); }
  assert forall |k: int| 0 <= k < l2.len() implies l3[k] == l2[k] by { assert(l2 =~= l3.subrange(0, l2.len() as int)); }
  assert forall |k: int| 0 <= k < l3.len() implies l4[k] == l3[k] by {
    assert(l3 =~= l3p.subrange(0, l3.len() as int));
    assert(l3p[k] == l4[k]);
  }
  assert forall |k: int| 0 <= k < l4.len() implies l5[k] == l4[k] by { assert(l4 =~= l5.subrange(0, l4.len() as int)); }
  assert forall |k: int| 0 <= k < l5.len() implies l6[k] == l5[k] by { }
  assert(l0 =~= l6.subrange(0, start));
  assert forall |k: int| start <= k < end && k != start && k != park implies !is_tick_begin(#[trigger] l6[k]) && !is_tick_end(l6[k]) && !is_park(l6[k]) by {
    if k < l2.len() { assert(is_prep()(l2[k])); }
    else if k < l3.len() { assert(in_loop()(l3[k])); }
    else if k < l4.len() { assert(is_prep()(l3p[k])); assert(l3p[k] == l4[k]); }
    else { assert(in_loop()(l5[k])); }
  }
  assert(is_tick_begin_at(l6, start));
  assert(is_park_at(l6, park));
  assert(well_formed_tick_segment(l6, start, park, end));

  // The polls of this tick.
  after_push(l0, l1.last());
  queue_grows(l1, l2, is_prep());
  queue_grows(l3, l3p, is_prep());
  after_push(l3p, l4.last());
  assert(l6.take(start) =~= l0);
  assert(l6.take(end) =~= l5);
  count_polls(l6, start, end);
  if n_polls(l5) - n_polls(l0) < per_tick {
    let q = choose |q: int| l4.len() <= q < l5.len() && #[trigger] is_take_global_at(l5, q)
      && fifo_queue_at(l5, q + 1).len() == 0;
    fifo_queue_prefix_preserved(l5, l6, q + 1);
    assert(is_take_global_at(l6, q));
  }
  if has_live_entry(l6, start) {
    fifo_queue_prefix_preserved(l0, l6, start);
    assert(polled);
    assert(l6.take(start) =~= l0);
    n_polls_grows(l5, l0.len() as int);
    assert(l5.take(start) =~= l0);
    n_polls_grows(l5, l4.len() as int);
    assert(l5.take(l4.len() as int) =~= l4);
    let q = n_polls_witness(l5, start);
    assert(is_poll_task_at(l6, q));
    assert(q != start);
  }
  executor_inv_after_tick(
    l0, l6, every, per_tick, start, park, end);
}

proof fn parts_of_inv(e: Executor)
  requires e.inv(),
  ensures
    steps_ok(e.log@, e.look_interval as nat),
    e.event_interval >= 1,
{
}

impl Executor {
  /// Polls until this tick had all its turns, or nothing is left to poll.
  fn poll_loop(&mut self, count: &mut usize)
    requires
      *old(count) <= old(self).event_interval,
      old(self).inv(),
    ensures
      final(self).inv(),
      final(self).same_numbers(*old(self)),
      *old(count) <= *final(count) <= final(self).event_interval,
      grows_by(old(self).log@, final(self).log@, in_loop()),
      n_polls(final(self).log@) - n_polls(old(self).log@) == *final(count) - *old(count),
      *final(count) == final(self).event_interval
        || looks_in_vain_between(final(self).log@, old(self).log@.len() as int, final(self).log@.len() as int),
      old(self).queue().len() > 0 && *old(count) < old(self).event_interval ==> *final(count) > *old(count),
  {
    while *count < self.event_interval
      invariant
        self.inv(),
        self.same_numbers(*old(self)),
        *old(count) <= *count <= self.event_interval,
        grows_by(old(self).log@, self.log@, in_loop()),
        n_polls(self.log@) - n_polls(old(self).log@) == *count - *old(count),
        *count == *old(count) ==> self.queue() == old(self).queue(),
      decreases self.event_interval - *count,
    {
      let ghost pre = self.log@;
      let next = self.next_task();
      let ghost mid = self.log@;
      proof {
        grows_trans(pre, mid, mid, is_prep(), in_loop());
        grows_trans(old(self).log@, pre, mid, in_loop(), in_loop());
        queue_grows(pre, mid, is_prep());
      }
      let Some(p) = next else {
        proof {
          let q = choose |q: int| pre.len() <= q < mid.len() && #[trigger] is_take_global_at(mid, q)
            && fifo_queue_at(mid, q + 1).len() == 0;
          assert(is_take_global_at(mid, q));
        }
        return;
      };
      self.poll_task(p);
      proof {
        after_push(mid, self.log@.last());
        grows_trans(old(self).log@, mid, self.log@, in_loop(), in_loop());
      }
      *count += 1;
    }
  }

  #[verifier::spinoff_prover]
  pub fn tick(&mut self)
    requires
      old(self).inv(),
      executor_inv(old(self).log@, old(self).look_interval as nat, old(self).event_interval as nat),
    ensures
      final(self).inv(),
      final(self).same_numbers(*old(self)),
      executor_inv(final(self).log@, final(self).look_interval as nat, final(self).event_interval as nat),
  {
    hide(executor_inv);
    hide(Executor::log_ok);
    hide(Executor::queue_ok);
    let ghost l0 = self.log@;
    self.tick_begin_action();
    let ghost l1 = self.log@;
    proof { inv_after_quiet_event(*old(self), *self, l1.last()); }

    // What ran since the last tick may have woken tasks.
    self.log_wakes();
    let ghost l2 = self.log@;

    let mut count: usize = 0;
    self.poll_loop(&mut count);
    let ghost l3 = self.log@;
    let ghost polled = count > 0;
    proof {
      after_push(l0, l1.last());
      queue_grows(l1, l2, is_prep());
    }

    self.park();
    let ghost l4 = self.log@;

    self.poll_loop(&mut count);
    let ghost l5 = self.log@;
    let ghost pre_end = *self;

    self.tick_end_action();
    proof {
      inv_after_quiet_event(pre_end, *self, self.log@.last());
      parts_of_inv(*self);
      after_tick(l0, l1, l2, l3, l4, l5, self.log@, self.look_interval as nat, self.event_interval as nat, polled);
    }
  }
}

} // end verus!
