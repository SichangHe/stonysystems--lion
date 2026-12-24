use super::Executor;
use super::inv::*;
use crate::types::{Polled, QueueSm};
use crate::spec::log::*;
use crate::spec::fifo_queue::*;
use crate::proof::invariants::*;
use crate::proof::preservation::*;
use crate::proof::log_steps::*;
#[cfg(verus_keep_ghost)]
use lion_executor_spec::progress::executor_progress;
use vstd::prelude::*;

verus! {

/// `l0` to `l6`: the log after each step of a tick.
#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
proof fn after_tick(l0: Log, l1: Log, l3: Log, l4: Log, l5: Log, l6: Log, per_tick: nat, polled: bool)
  requires
    executor_inv(l0, per_tick),
    steps_ok(l6),
    l1 == l0.push(l1.last()) && is_tick_begin(l1.last()),
    grows_by(l1, l3, in_loop()),
    l4.len() > l3.len() && is_park(l4[l3.len() as int]),
    grows_by(l3.push(l4[l3.len() as int]), l4, is_prep()),
    grows_by(l4, l5, in_loop()),
    l6 == l5.push(l6.last()) && is_tick_end(l6.last()),
    n_polls(l5) - n_polls(l4) + n_polls(l3) - n_polls(l1) >= per_tick
      || finds_empty_between(l5, l4.len() as int, l5.len() as int),
    polled ==> n_polls(l3) > n_polls(l1),
    has_live_entry(l0, l0.len() as int) ==> polled,
  ensures
    executor_inv(l6, per_tick),
    executor_progress(l0, l6, per_tick),
{
  let (start, park, end) = (l0.len() as int, l3.len() as int, l5.len() as int);
  let l3p = l3.push(l4[park]);
  assert forall |k: int| 0 <= k < l1.len() implies l3[k] == l1[k] by { assert(l1 =~= l3.subrange(0, l1.len() as int)); }
  assert forall |k: int| 0 <= k < l3p.len() implies l4[k] == l3p[k] by { assert(l3p =~= l4.subrange(0, l3p.len() as int)); }
  assert forall |k: int| 0 <= k < l4.len() implies l5[k] == l4[k] by { assert(l4 =~= l5.subrange(0, l4.len() as int)); }
  assert forall |k: int| 0 <= k < l5.len() implies l6[k] == l5[k] by { }
  assert(l0 =~= l6.subrange(0, start));
  assert forall |k: int| start <= k < end && k != start && k != park implies !is_tick_begin(#[trigger] l6[k]) && !is_tick_end(l6[k]) && !is_park(l6[k]) by {
    if k < l3.len() { assert(in_loop()(l3[k])); }
    else if k < l4.len() { assert(is_prep()(l4[k])); }
    else { assert(in_loop()(l5[k])); }
  }
  assert(is_tick_begin_at(l6, start));
  assert(is_park_at(l6, park));
  assert(well_formed_tick_segment(l6, start, park, end));

  // The polls of this tick.
  after_push(l0, l1.last());
  after_push(l3, l4[park]);
  queue_grows(l3p, l4, is_prep());
  assert(l6.take(start) =~= l0);
  assert(l6.take(end) =~= l5);
  count_polls(l6, start, end);
  if n_polls(l5) - n_polls(l0) < per_tick {
    let q = choose |q: int| l4.len() <= q < l5.len() && #[trigger] is_found_empty_at(l5, q);
    assert(is_found_empty_at(l6, q));
  }
  if has_live_entry(l6, start) {
    fifo_queue_prefix_preserved(l0, l6, start);
    has_live_entry_prefix(l0, l6, start);
    assert(polled);
    n_polls_grows(l5, l4.len() as int);
    assert(l5.take(l4.len() as int) =~= l4);
    assert(l5.take(start) =~= l0);
    let q = n_polls_witness(l5, start);
    assert(is_poll_task_at(l6, q));
    assert(q != start);
  }
  executor_inv_after_tick(l0, l6, per_tick, start, park, end);
}

proof fn parts_of_inv(e: Executor)
  requires e.inv(),
  ensures
    steps_ok(e.log@),
    e.event_interval >= 1,
{
}

impl Executor {
  /// Polls until this tick had all its turns, or nothing is left to poll.
  fn poll_loop(&mut self, count: &mut usize, Ghost(from): Ghost<int>, Tracked(polls): Tracked<&mut Map<int, Polled>>)
    requires
      from <= old(self).log@.len(),
      has_receipts(old(self).log@, from, *old(polls)),
      *old(count) <= old(self).event_interval,
      old(self).inv(),
    ensures
      final(self).inv(),
      final(self).event_interval == old(self).event_interval,
      final(self).wake_ctx.ids() == old(self).wake_ctx.ids(),
      *old(count) <= *final(count) <= final(self).event_interval,
      grows_by(old(self).log@, final(self).log@, in_loop()),
      n_polls(final(self).log@) - n_polls(old(self).log@) == *final(count) - *old(count),
      *final(count) == final(self).event_interval
        || finds_empty_between(final(self).log@, old(self).log@.len() as int, final(self).log@.len() as int),
      old(self).queue().len() > 0 && *old(count) < old(self).event_interval ==> *final(count) > *old(count),
      has_receipts(final(self).log@, from, *final(polls)),
  {
    while *count < self.event_interval
      invariant
        self.inv(),
        self.event_interval == old(self).event_interval,
        self.wake_ctx.ids() == old(self).wake_ctx.ids(),
        *old(count) <= *count <= self.event_interval,
        grows_by(old(self).log@, self.log@, in_loop()),
        n_polls(self.log@) - n_polls(old(self).log@) == *count - *old(count),
        *count == *old(count) ==> self.queue() == old(self).queue(),
        from <= self.log@.len(),
        has_receipts(self.log@, from, *polls),
      decreases self.event_interval - *count,
    {
      let ghost pre = self.log@;
      let next = self.next_task();
      let ghost mid = self.log@;
      let Some(p) = next else {
        proof {
          let l = mid.drop_last();
          after_push(l, mid.last());
          assert(l.push(mid.last()) =~= mid);
          queue_grows(pre, l, is_prep());
          assert(grows_by(l, mid, in_loop()));
          grows_trans(pre, l, mid, is_prep(), in_loop());
          grows_trans(old(self).log@, pre, mid, in_loop(), in_loop());
          assert(is_found_empty_at(mid, mid.len() - 1));
          assert(pre =~= mid.subrange(0, pre.len() as int)) by { assert(pre =~= l.subrange(0, pre.len() as int)); }
          assert forall |k: int| pre.len() <= k < mid.len() implies !is_poll_task(#[trigger] mid[k]) by {
            if k < l.len() { assert(is_prep()(l[k])); }
          }
          receipts_kept(pre, mid, from, *polls);
        }
        return;
      };
      proof {
        grows_trans(pre, mid, mid, is_prep(), in_loop());
        grows_trans(old(self).log@, pre, mid, in_loop(), in_loop());
        queue_grows(pre, mid, is_prep());
        assert forall |k: int| pre.len() <= k < mid.len() implies !is_poll_task(#[trigger] mid[k]) by {
          assert(is_prep()(mid[k]));
        }
        receipts_kept(pre, mid, from, *polls);
      }
      let Tracked(polled) = self.poll_task(p);
      proof {
        let ghost before = *polls;
        polls.tracked_insert(mid.len() as int, polled);
        assert forall |i: int| from <= i && #[trigger] is_poll_task_at(self.log@, i) implies polls.contains_key(i) by {
          if i < mid.len() { assert(is_poll_task_at(mid, i)); assert(before.contains_key(i)); }
        }
        after_push(mid, self.log@.last());
        grows_trans(old(self).log@, mid, self.log@, in_loop(), in_loop());
      }
      *count += 1;
    }
  }

  /// `earlier`: what was in the queue's log at some time before the tick. The worker's log has all of it afterwards.
  /// Returns the receipts of the polls.
  #[verifier::spinoff_prover]
  pub fn tick(&mut self, earlier: Tracked<QueueSm::logged>) -> (polls: Tracked<Map<int, Polled>>)
    requires
      old(self).inv(),
      earlier@.instance_id() == old(self).wake_ctx.ids().queue.sm,
      executor_inv(old(self).log@, old(self).event_interval as nat),
    ensures
      final(self).inv(),
      final(self).event_interval == old(self).event_interval,
      final(self).wake_ctx.ids() == old(self).wake_ctx.ids(),
      executor_inv(final(self).log@, final(self).event_interval as nat),
      // The step that lion-liveness assumes: the log grew by one whole tick.
      executor_progress(old(self).log@, final(self).log@, final(self).event_interval as nat),
      // And each poll in it was a real one.
      has_receipts(final(self).log@, old(self).log@.len() as int, polls@),
      earlier@.element().is_prefix_of(queue_log(final(self).log@)),
  {
    hide(executor_inv);
    hide(Executor::state_ok);
    let ghost l0 = self.log@;
    self.tick_begin_action();
    let ghost l1 = self.log@;
    proof {
      inv_after_quiet_event(*old(self), *self, l1.last());
      after_push(l0, l1.last());
    }

    let mut count: usize = 0;
    let ghost from = l0.len() as int;
    let tracked mut polls = Map::tracked_empty();
    self.poll_loop(&mut count, Ghost(from), Tracked(&mut polls));
    let ghost l3 = self.log@;
    let ghost polled = count > 0;

    self.park(Tracked(earlier.borrow()));
    let ghost l4 = self.log@;
    proof {
      let l3p = l3.push(l4[l3.len() as int]);
      assert(l3 =~= l4.subrange(0, l3.len() as int)) by {
        assert forall |k: int| 0 <= k < l3.len() implies l3[k] == l4[k] by {
          assert(l3p[k] == l4.subrange(0, l3p.len() as int)[k]);
        }
      }
      assert forall |k: int| l3.len() <= k < l4.len() implies !is_poll_task(#[trigger] l4[k]) by {
        if k > l3.len() { assert(is_prep()(l4[k])); }
      }
      receipts_kept(l3, l4, from, polls);
    }

    self.poll_loop(&mut count, Ghost(from), Tracked(&mut polls));
    let ghost l5 = self.log@;
    let ghost pre_end = *self;

    self.tick_end_action();
    proof {
      inv_after_quiet_event(pre_end, *self, self.log@.last());
      parts_of_inv(*self);
      queue_log_grows(l4, l5);
      after_push(l5, self.log@.last());
      after_tick(l0, l1, l3, l4, l5, self.log@, self.event_interval as nat, polled);
      receipts_kept(l5, self.log@, from, polls);
    }
    Tracked(polls)
  }
}

} // end verus!
