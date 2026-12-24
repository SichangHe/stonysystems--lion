use super::Executor;
use super::inv::*;
#[cfg(verus_keep_ghost)]
use super::next_task::with_ended;
use crate::types::QueueSm;
use crate::spec::log::*;
use crate::spec::fifo_queue::*;
use crate::proof::invariants::*;
use crate::proof::preservation::*;
use crate::proof::log_steps::*;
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
    has_live_entry(l0, l0.len() as int) ==> polled || stolen_between(l3, l1.len() as int, l3.len() as int),
  ensures
    executor_inv(l6, per_tick),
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
    if !polled {
      let q = choose |q: int| l1.len() <= q < l3.len() && #[trigger] is_stolen_at(l3, q);
      assert(is_stolen_at(l6, q));
    } else {
      n_polls_grows(l5, l4.len() as int);
      assert(l5.take(l4.len() as int) =~= l4);
      assert(l5.take(start) =~= l0);
      let q = n_polls_witness(l5, start);
      assert(is_poll_task_at(l6, q));
      assert(q != start);
    }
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

/// `l2` is `l`, then what joined, and then that the queue was found empty.
proof fn found_empty_ends(l0: Log, l: Log, l2: Log)
  requires
    grows_by(l0, l, in_loop()),
    l2.len() > l.len(),
    grows_by(l, l2.drop_last(), is_prep()),
    is_found_empty(l2.last()),
  ensures
    grows_by(l0, l2, in_loop()),
    n_polls(l2) == n_polls(l),
    finds_empty_between(l2, l0.len() as int, l2.len() as int),
{
  let m = l2.drop_last();
  after_push(m, l2.last());
  assert(m.push(l2.last()) =~= l2);
  queue_grows(l, m, is_prep());
  assert(grows_by(m, l2, in_loop()));
  grows_trans(l, m, l2, is_prep(), in_loop());
  grows_trans(l0, l, l2, in_loop(), in_loop());
  assert(is_found_empty_at(l2, l2.len() - 1));
}

impl Executor {
  /// Polls until this tick had all its turns, or nothing is left to poll.
  fn poll_loop(&mut self, count: &mut usize)
    requires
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
      old(self).queue().len() > 0 && *old(count) < old(self).event_interval ==> *final(count) > *old(count)
        || stolen_between(final(self).log@, old(self).log@.len() as int, final(self).log@.len() as int),
  {
    if *count == self.event_interval {
      return;
    }
    let mut next = self.next_task(None, true);
    let ghost l0 = old(self).log@;
    proof {
      let l = self.log@;
      if next is Some {
        grows_trans(l0, l, l, is_prep(), in_loop());
        queue_grows(l0, l, is_prep());
      } else {
        found_empty_ends(l0, l0, l);
      }
    }
    loop
      invariant
        self.event_interval == old(self).event_interval,
        self.wake_ctx.ids() == old(self).wake_ctx.ids(),
        *old(count) <= *count <= self.event_interval,
        l0 == old(self).log@,
        grows_by(l0, self.log@, in_loop()),
        n_polls(self.log@) - n_polls(l0) == *count - *old(count),
        match next {
          Some(turn) => self.is_open(turn) && turn.pollable() && *count < self.event_interval,
          None => {
            &&& self.inv()
            &&& *count == self.event_interval
              || finds_empty_between(self.log@, l0.len() as int, self.log@.len() as int)
            &&& *count > *old(count) || old(self).queue().len() == 0
              || stolen_between(self.log@, l0.len() as int, self.log@.len() as int)
          },
        },
      decreases self.event_interval - *count,
    {
      let Some(turn) = next else { return };
      let ghost pre = self.log@;
      let ended = turn.poll();
      *count += 1;
      let ghost l = with_ended(pre, Some(ended));
      next = self.next_task(Some(ended), *count < self.event_interval);
      proof {
        after_push(pre, l.last());
        assert(l.drop_last() =~= pre);
        assert(grows_by(pre, l, in_loop()));
        grows_trans(l0, pre, l, in_loop(), in_loop());
        let l2 = self.log@;
        if next is Some {
          queue_grows(l, l2, is_prep());
          grows_trans(l0, l, l2, in_loop(), in_loop());
        } else if *count < self.event_interval {
          found_empty_ends(l0, l, l2);
        }
      }
    }
  }

  /// `earlier`: what was in the queue's log at some time before the tick. The worker's log has all of it afterwards.
  #[verifier::spinoff_prover]
  pub fn tick(&mut self, earlier: Tracked<QueueSm::logged>)
    requires
      old(self).inv(),
      earlier@.instance_id() == old(self).wake_ctx.ids().queue.sm,
      executor_inv(old(self).log@, old(self).event_interval as nat),
    ensures
      final(self).inv(),
      final(self).event_interval == old(self).event_interval,
      final(self).wake_ctx.ids() == old(self).wake_ctx.ids(),
      executor_inv(final(self).log@, final(self).event_interval as nat),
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
    self.poll_loop(&mut count);
    let ghost l3 = self.log@;
    let ghost polled = count > 0;

    self.park(Tracked(earlier.borrow()));
    let ghost l4 = self.log@;

    self.poll_loop(&mut count);
    let ghost l5 = self.log@;
    let ghost pre_end = *self;

    self.tick_end_action();
    proof {
      inv_after_quiet_event(pre_end, *self, self.log@.last());
      parts_of_inv(*self);
      queue_log_grows(l4, l5);
      after_push(l5, self.log@.last());
      after_tick(l0, l1, l3, l4, l5, self.log@, self.event_interval as nat, polled);
    }
  }
}

} // end verus!
