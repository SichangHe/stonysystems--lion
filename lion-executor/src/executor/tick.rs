use super::Executor;
use super::inv::*;
use crate::spec::log::*;
use crate::spec::fifo_queue::*;
use crate::proof::invariants::*;
use crate::proof::preservation::*;
use crate::proof::helpers::*;
use crate::proof::fifo_helpers::*;
use crate::types::PollResult;
use vstd::prelude::*;

verus! {

impl Executor {
  // TERMINATION (unproven — the only exec loop in the repo exempted from the
  // decreases check; disclosed in TCB_and_limitations.md §2): the drain loop
  // below runs until the injection channel is empty. Termination rests on the
  // arrival set at each tick being finite — the same finite-arrival modeling
  // the liveness proof's injection schedule makes explicit. An unbounded
  // producer that outpaces the drain forever could starve this loop.
  #[verifier::exec_allows_no_decreases_clause]
  pub fn pop_injection(&mut self)
    requires
      old(self).inv(),
    ensures
      final(self).log@.len() >= old(self).log@.len() + 1,
      old(self).log@ =~= final(self).log@.subrange(0, old(self).log@.len() as int),
      forall |k: int| old(self).log@.len() as int <= k < final(self).log@.len() as int ==>
        is_pop_injection(final(self).log@[k]) &&
        !is_tick_begin(final(self).log@[k]) && !is_tick_end(final(self).log@[k]) &&
        !is_park(final(self).log@[k]),
      final(self).queue().len() >= old(self).queue().len(),
      final(self).queue().len() == old(self).queue().len() ==>
        forall |k: int| old(self).log@.len() as int <= k < final(self).log@.len() as int &&
          is_pop_injection_at(final(self).log@, k) ==> !get_pop_injection_task(final(self).log@[k]).is_some(),
      final(self).inv(),
  {
    let ghost entry_log = self.log@;
    let ghost entry_len = self.log@.len();
    loop
      invariant
        entry_len <= self.log@.len(),
        entry_log =~= self.log@.subrange(0, entry_len as int),
        forall |k: int| entry_len as int <= k < self.log@.len() as int ==>
          is_pop_injection(self.log@[k]) &&
          !is_tick_begin(self.log@[k]) && !is_tick_end(self.log@[k]) &&
          !is_park(self.log@[k]),
        self.queue().len() >= old(self).queue().len(),
        self.queue().len() == old(self).queue().len() ==>
          forall |k: int| entry_len as int <= k < self.log@.len() as int ==>
            !get_pop_injection_task(self.log@[k]).is_some(),
        self.inv(),
      ensures
        self.log@.len() >= entry_len + 1,
    {
      if !self.pop_injection_action() {
        break;
      }
    }
  }

  #[verifier::rlimit(30)]
  fn poll_loop(&mut self, event_interval: usize, count: &mut usize)
    requires
      *old(count) <= event_interval,
      old(self).inv(),
    ensures
      *final(count) <= event_interval,
      old(self).log@.len() <= final(self).log@.len(),
      old(self).log@ =~= final(self).log@.subrange(0, old(self).log@.len() as int),
      forall |k: int| old(self).log@.len() as int <= k < final(self).log@.len() as int ==>
        !is_tick_begin(final(self).log@[k]) && !is_tick_end(final(self).log@[k]) &&
        !is_park(final(self).log@[k]),
      final(self).inv(),
      forall |i: int| old(self).log@.len() as int <= i < final(self).log@.len() as int &&
        is_poll_task_at(final(self).log@, i) ==> {
        let tid = get_poll_task_id(final(self).log@[i]);
        let result = get_poll_result(final(self).log@[i]);
        tid_was_injected_before(final(self).log@, i, tid) &&
        (result == PollResult::<()>::Invalid <==> tid_is_invalid(final(self).log@, i, tid))
      },
      forall |i: int| old(self).log@.len() as int <= i < final(self).log@.len() as int &&
        is_poll_task_at(final(self).log@, i) ==>
        poll_ok_at(final(self).log@, i, get_poll_task_id(final(self).log@[i]), get_poll_consumed(final(self).log@[i])),
      has_live_entry(old(self).log@, old(self).log@.len() as int) && *old(count) < event_interval ==>
        (exists |q: int| #![auto] old(self).log@.len() as int <= q < final(self).log@.len() as int &&
          is_poll_task_at(final(self).log@, q)),
      forall |p: int| old(self).log@.len() as int <= p < final(self).log@.len() as int &&
        is_pop_injection_at(final(self).log@, p) && get_pop_injection_task(final(self).log@[p]).is_some() ==>
        (exists |q: int| #![auto] old(self).log@.len() as int <= q < final(self).log@.len() as int &&
          is_poll_task_at(final(self).log@, q)),
  {
    let ghost entry_log = self.log@;
    let ghost entry_len = self.log@.len();
    let ghost mut poll_witness: int = 0;

    if *count >= event_interval {
      return;
    }

    let ghost pre_first = self.log@;
    let ghost mut first_mid: Log = self.log@;
    let ghost mut first_poll_pos: int = 0;
    match self.next_task() {
      Some((task_id, c)) => {
        proof {
          first_mid = self.log@;
          first_poll_pos = self.log@.len() as int;
        }
        let ghost mid = self.log@;
        let ghost poll_pos = mid.len() as int;
        let ghost task_tid = task_id.ghost_id@;

        self.poll_task(task_id, c);
        proof {
          prefix_transitive(entry_log, pre_first, mid);
          prefix_transitive(entry_log, mid, self.log@);
          poll_witness = poll_pos;
          assert(is_poll_task_at(self.log@, poll_witness));
          assert(get_poll_task_id(self.log@[poll_pos]) == task_tid);
          e4_witness_survives_extension(mid, self.log@, poll_pos, task_tid);

          fifo_queue_prefix_preserved(mid, self.log@, poll_pos);
          poll_ok_prefix(mid, self.log@, poll_pos, task_tid, c@);
        }
        *count += 1;
      }
      None => {
        return;
      }
    }

    proof {
      assert forall |k: int| entry_len as int <= k < self.log@.len() as int implies
        !is_tick_begin(self.log@[k]) && !is_tick_end(self.log@[k]) && !is_park(self.log@[k])
      by {
        if k < first_mid.len() as int {
          prefix_preserves_at(first_mid, self.log@, k);
        }
      }
      assert forall |i: int| entry_len as int <= i < self.log@.len() as int &&
        is_poll_task_at(self.log@, i) implies ({
          let tid = get_poll_task_id(self.log@[i]);
          let result = get_poll_result(self.log@[i]);
          tid_was_injected_before(self.log@, i, tid) &&
          (result == PollResult::<()>::Invalid <==> tid_is_invalid(self.log@, i, tid))
        })
      by {
        if i < first_mid.len() as int {
          prefix_preserves_at(first_mid, self.log@, i);
        } else {
          assert(i == first_poll_pos);
        }
      }
      assert forall |i: int| entry_len as int <= i < self.log@.len() as int &&
        is_poll_task_at(self.log@, i) implies
        poll_ok_at(self.log@, i, get_poll_task_id(self.log@[i]), get_poll_consumed(self.log@[i]))
      by {
        if i < first_mid.len() as int {
          prefix_preserves_at(first_mid, self.log@, i);
        } else {
          assert(i == first_poll_pos);
        }
      }
    }

    while *count < event_interval
      invariant
        *count <= event_interval,
        self.log@.len() >= entry_len,
        entry_log =~= self.log@.subrange(0, entry_len as int),
        forall |k: int| entry_len as int <= k < self.log@.len() as int ==>
          !is_tick_begin(self.log@[k]) && !is_tick_end(self.log@[k]) &&
          !is_park(self.log@[k]),
        self.inv(),
        forall |i: int| entry_len as int <= i < self.log@.len() as int &&
          is_poll_task_at(self.log@, i) ==> {
          let tid = get_poll_task_id(self.log@[i]);
          let result = get_poll_result(self.log@[i]);
          tid_was_injected_before(self.log@, i, tid) &&
          (result == PollResult::<()>::Invalid <==> tid_is_invalid(self.log@, i, tid))
        },
        forall |i: int| entry_len as int <= i < self.log@.len() as int &&
          is_poll_task_at(self.log@, i) ==>
          poll_ok_at(self.log@, i, get_poll_task_id(self.log@[i]), get_poll_consumed(self.log@[i])),
        entry_len as int <= poll_witness && poll_witness < self.log@.len() as int,
        is_poll_task_at(self.log@, poll_witness),
      decreases event_interval - *count,
    {
      let ghost pre = self.log@;
      proof {
        // Capture invariant facts while pre == self.log@
        assert forall |i: int| entry_len as int <= i < pre.len() as int &&
          is_poll_task_at(pre, i) implies
          poll_ok_at(pre, i, get_poll_task_id(pre[i]), get_poll_consumed(pre[i]))
        by {
          assert(is_poll_task_at(self.log@, i));
          assert(poll_ok_at(self.log@, i, get_poll_task_id(self.log@[i]), get_poll_consumed(self.log@[i])));
        }
      }
      match self.next_task() {
        Some((task_id, c)) => {
          let ghost mid = self.log@;
          let ghost poll_pos = mid.len() as int;
          let ghost task_tid = task_id.ghost_id@;

          self.poll_task(task_id, c);
          proof {
            prefix_transitive(entry_log, pre, mid);
            prefix_transitive(entry_log, mid, self.log@);

            assert forall |k: int| entry_len as int <= k < self.log@.len() as int implies
              !is_tick_begin(self.log@[k]) && !is_tick_end(self.log@[k]) && !is_park(self.log@[k])
            by {
              if k < pre.len() as int { prefix_preserves_at(pre, self.log@, k); }
              else if k < mid.len() as int { prefix_preserves_at(mid, self.log@, k); }
            }

            assert(get_poll_task_id(self.log@[poll_pos]) == task_tid);
            e4_witness_survives_extension(mid, self.log@, poll_pos, task_tid);

            fifo_queue_prefix_preserved(mid, self.log@, poll_pos);
            poll_ok_prefix(mid, self.log@, poll_pos, task_tid, c@);

            assert forall |i: int| entry_len as int <= i < self.log@.len() as int &&
              is_poll_task_at(self.log@, i) implies ({
                let tid = get_poll_task_id(self.log@[i]);
                let result = get_poll_result(self.log@[i]);
                tid_was_injected_before(self.log@, i, tid) &&
                (result == PollResult::<()>::Invalid <==> tid_is_invalid(self.log@, i, tid))
              })
            by {
              if i < pre.len() as int {
                prefix_preserves_at(pre, self.log@, i);
                assert(is_poll_task_at(pre, i));
                e4_enhanced_survives_extension(pre, self.log@, i, get_poll_task_id(pre[i]));
              } else if i < mid.len() as int {
                prefix_preserves_at(mid, self.log@, i);
              } else {
                assert(i == poll_pos);
              }
            }

            fifo_head_preserved_after_poll(pre, mid, self.log@, entry_len as int, poll_pos, task_tid);

            prefix_preserves_at(pre, self.log@, poll_witness);
            poll_witness = poll_pos;
          }
        }
        None => {
          proof {
            prefix_transitive(entry_log, pre, self.log@);
            assert forall |k: int| entry_len as int <= k < self.log@.len() as int implies
              !is_tick_begin(self.log@[k]) && !is_tick_end(self.log@[k]) && !is_park(self.log@[k])
            by {
              if k < pre.len() as int { prefix_preserves_at(pre, self.log@, k); }
            }
            assert forall |i: int| entry_len as int <= i < self.log@.len() as int &&
              is_poll_task_at(self.log@, i) implies ({
                let tid = get_poll_task_id(self.log@[i]);
                let result = get_poll_result(self.log@[i]);
                tid_was_injected_before(self.log@, i, tid) &&
                (result == PollResult::<()>::Invalid <==> tid_is_invalid(self.log@, i, tid))
              })
            by {
              if i < pre.len() as int {
                prefix_preserves_at(pre, self.log@, i);
                assert(is_poll_task_at(pre, i));
                e4_enhanced_survives_extension(pre, self.log@, i, get_poll_task_id(pre[i]));
              }
            }
            fifo_head_preserved_no_new_polls(pre, self.log@, entry_len as int);
            prefix_preserves_at(pre, self.log@, poll_witness);
          }
          break;
        }
      }
      *count += 1;
    }
  }

  pub fn tick(&mut self)
    requires
      executor_inv(old(self).log@),
      old(self).event_interval >= 1,
      old(self).inv(),
    ensures
      executor_inv(final(self).log@),
      final(self).inv(),
  {
    let ghost old_log = self.log@;
    let ghost tick_start = old_log.len() as int;
    let event_interval = self.event_interval;

    proof {
      eq_valid_task_polling(old_log);
    }

    self.tick_begin_action();
    proof {
      inv_after_event(*old(self), *self, self.log@.last(), old(self).queue());
    }

    let ghost after_tick_begin = self.log@;

    self.wake_deferred();

    let ghost after_deferred = self.log@;
    proof {
      prefix_transitive(old_log, old_log.push(
        ExecutorEvent::Inbound(InboundCall::Tick { result: None })
      ), after_deferred);
    }

    self.pop_injection();
    let ghost after_pop = self.log@;
    proof { prefix_transitive(old_log, after_deferred, after_pop); }

    let mut count: usize = 0;

    self.poll_loop(event_interval, &mut count);
    let ghost after_loop1 = self.log@;
    proof { prefix_transitive(old_log, after_pop, after_loop1); }

    self.park();
    let ghost after_park = self.log@;
    let ghost park_pos = after_loop1.len() as int;
    let ghost drain_reactor_pos = after_loop1.len() as int + 1;
    let ghost drain_task_pos = after_loop1.len() as int + 2;
    proof {
      prefix_transitive(old_log, after_loop1, after_park);
    }

    self.poll_loop(event_interval, &mut count);
    let ghost after_loop2 = self.log@;
    let ghost pre_end = *self;
    proof { prefix_transitive(old_log, after_park, after_loop2); }

    self.tick_end_action();
    let ghost tick_end_pos = after_loop2.len() as int;
    proof {
      prefix_transitive(old_log, after_loop2, self.log@);
      inv_after_event(pre_end, *self, self.log@.last(), pre_end.queue());

      let deferred_pos = tick_start + 1;
      let first_pop_pos = tick_start + 2;

      prefix_preserves_at(after_tick_begin, after_deferred, tick_start);
      prefix_preserves_at(after_deferred, self.log@, tick_start);
      assert(is_tick_begin(self.log@[tick_start]));

      prefix_preserves_at(after_deferred, self.log@, deferred_pos);
      prefix_preserves_at(after_pop, self.log@, first_pop_pos);
      prefix_preserves_at(after_park, self.log@, park_pos);
      prefix_preserves_at(after_park, self.log@, drain_reactor_pos);
      prefix_preserves_at(after_park, self.log@, drain_task_pos);

      assert forall |k: int| tick_start < k < tick_end_pos implies
        !is_tick_begin_at(self.log@, k) && !is_tick_end_at(self.log@, k)
      by {
        if k < after_deferred.len() as int {
          prefix_preserves_at(after_deferred, self.log@, k);
        } else if k < after_pop.len() as int {
          prefix_preserves_at(after_pop, self.log@, k);
        } else if k < after_loop1.len() as int {
          prefix_preserves_at(after_loop1, self.log@, k);
        } else if k < after_park.len() as int {
          prefix_preserves_at(after_park, self.log@, k);
        } else if k < after_loop2.len() as int {
          prefix_preserves_at(after_loop2, self.log@, k);
        }
      }

      assert forall |k: int| tick_start <= k <= tick_end_pos && k != park_pos implies
        !is_park_at(self.log@, k)
      by {
        if k == tick_start {
          prefix_preserves_at(after_deferred, self.log@, k);
          assert(is_tick_begin(self.log@[k]));
        } else if k < after_deferred.len() as int {
          prefix_preserves_at(after_deferred, self.log@, k);
          assert(is_drain_deferred_at(self.log@, k));
          drain_not_park(self.log@[k]);
        } else if k < after_pop.len() as int {
          prefix_preserves_at(after_pop, self.log@, k);
        } else if k < after_loop1.len() as int {
          prefix_preserves_at(after_loop1, self.log@, k);
        } else if k == park_pos {
        } else if k == drain_reactor_pos {
          prefix_preserves_at(after_park, self.log@, k);
          assert(is_drain_reactor_wake_at(self.log@, k));
          drain_not_park(self.log@[k]);
        } else if k == drain_task_pos {
          prefix_preserves_at(after_park, self.log@, k);
          assert(is_drain_task_wake_at(self.log@, k));
          drain_not_park(self.log@[k]);
        } else if k < after_loop2.len() as int {
          prefix_preserves_at(after_loop2, self.log@, k);
        } else {
          assert(k == tick_end_pos);
          assert(is_tick_end(self.log@[k]));
        }
      }

      assert(old_log_compatible(old_log, self.log@, tick_start));
      assert(well_formed_tick_segment(
        self.log@, tick_start, deferred_pos, first_pop_pos,
        park_pos, drain_reactor_pos, drain_task_pos, tick_end_pos,
      ));

      // E4: all new PollTask events have valid task polling
      assert forall |i: int| tick_start <= i <= tick_end_pos &&
        is_poll_task_at(self.log@, i) implies ({
          let tid = get_poll_task_id(self.log@[i]);
          let result = get_poll_result(self.log@[i]);
          tid_was_injected_before(self.log@, i, tid) &&
          (result == PollResult::<()>::Invalid <==> tid_is_invalid(self.log@, i, tid))
        })
      by {
        if i == tick_start {
          prefix_preserves_at(after_deferred, self.log@, i);
          assert(is_tick_begin(self.log@[i]));
        } else if i < after_deferred.len() as int {
          prefix_preserves_at(after_deferred, self.log@, i);
          assert(is_drain_deferred_at(self.log@, i));
          drain_not_poll_task(self.log@[i]);
        } else if i < after_pop.len() as int {
          prefix_preserves_at(after_pop, self.log@, i);
          assert(is_pop_injection(after_pop[i]));
          pop_injection_not_poll_task(after_pop[i]);
        } else if i < after_loop1.len() as int {
          prefix_preserves_at(after_loop1, self.log@, i);
          assert(is_poll_task_at(after_loop1, i));
          let tid_i = get_poll_task_id(after_loop1[i]);
          let result_i = get_poll_result(after_loop1[i]);
          assert(tid_was_injected_before(after_loop1, i, tid_i));
          assert(result_i == PollResult::<()>::Invalid <==> tid_is_invalid(after_loop1, i, tid_i));
          e4_enhanced_survives_extension(after_loop1, self.log@, i, tid_i);
        } else if i == park_pos {
          prefix_preserves_at(after_park, self.log@, i);
          assert(is_park(self.log@[i]));
        } else if i == drain_reactor_pos {
          prefix_preserves_at(after_park, self.log@, i);
          drain_not_poll_task(self.log@[i]);
        } else if i == drain_task_pos {
          prefix_preserves_at(after_park, self.log@, i);
          drain_not_poll_task(self.log@[i]);
        } else if i < after_loop2.len() as int {
          prefix_preserves_at(after_loop2, self.log@, i);
          assert(is_poll_task_at(after_loop2, i));
          let tid_i = get_poll_task_id(after_loop2[i]);
          let result_i = get_poll_result(after_loop2[i]);
          assert(tid_was_injected_before(after_loop2, i, tid_i));
          assert(result_i == PollResult::<()>::Invalid <==> tid_is_invalid(after_loop2, i, tid_i));
          e4_enhanced_survives_extension(after_loop2, self.log@, i, tid_i);
        } else {
          assert(i == tick_end_pos);
        }
      }

      // E9: all new PollTask events select FIFO head
      assert forall |i: int| tick_start <= i <= tick_end_pos &&
        is_poll_task_at(self.log@, i) implies ({
          let tid = get_poll_task_id(self.log@[i]);
          poll_ok_at(self.log@, i, tid, get_poll_consumed(self.log@[i]))
        })
      by {
        if i == tick_start {
          prefix_preserves_at(after_deferred, self.log@, i);
          assert(is_tick_begin(self.log@[i]));
        } else if i < after_deferred.len() as int {
          prefix_preserves_at(after_deferred, self.log@, i);
          drain_not_poll_task(self.log@[i]);
        } else if i < after_pop.len() as int {
          prefix_preserves_at(after_pop, self.log@, i);
          assert(is_pop_injection(after_pop[i]));
          pop_injection_not_poll_task(after_pop[i]);
        } else if i < after_loop1.len() as int {
          prefix_preserves_at(after_loop1, self.log@, i);
          assert(is_poll_task_at(after_loop1, i));
          assert(after_pop.len() as int <= i);
          poll_ok_prefix(after_loop1, self.log@, i, get_poll_task_id(after_loop1[i]), get_poll_consumed(after_loop1[i]));
        } else if i == park_pos {
          prefix_preserves_at(after_park, self.log@, i);
          assert(is_park(self.log@[i]));
        } else if i == drain_reactor_pos {
          prefix_preserves_at(after_park, self.log@, i);
          drain_not_poll_task(self.log@[i]);
        } else if i == drain_task_pos {
          prefix_preserves_at(after_park, self.log@, i);
          drain_not_poll_task(self.log@[i]);
        } else if i < after_loop2.len() as int {
          prefix_preserves_at(after_loop2, self.log@, i);
          assert(is_poll_task_at(after_loop2, i));
          assert(after_park.len() as int <= i);
          poll_ok_prefix(after_loop2, self.log@, i, get_poll_task_id(after_loop2[i]), get_poll_consumed(after_loop2[i]));
        } else {
          assert(i == tick_end_pos);
        }
      }

      // E2: tick_polls_if_runnable
      let ghost new_tick_has_poll: bool =
        exists |q: int| tick_start < q < tick_end_pos && is_poll_task_at(self.log@, q);

      assert(new_tick_has_poll || !has_live_entry(self.log@, tick_start)) by {
        if has_live_entry(self.log@, tick_start) {
          has_live_entry_prefix(after_pop, self.log@, tick_start);
          assert forall |k: int| tick_start <= k < after_pop.len() as int implies
            !is_poll_task(#[trigger] after_pop[k])
          by {
            prefix_preserves_at(after_pop, self.log@, k);
            assert(!is_poll_task_at(self.log@, k));
          }
          has_live_entry_no_poll(after_pop, tick_start, after_pop.len() as int);
          let q = choose |q: int| after_pop.len() as int <= q < after_loop1.len() as int &&
            is_poll_task_at(after_loop1, q);
          prefix_preserves_at(after_loop1, self.log@, q);
          assert(is_poll_task_at(self.log@, q));
          assert(tick_start < q && q < tick_end_pos);
        }
      }

      assert(new_tick_has_poll ==> exists |q: int| #![auto] tick_start < q < tick_end_pos &&
        is_poll_task_at(self.log@, q)) by {
        if new_tick_has_poll {
          let q = choose |q: int| tick_start < q < tick_end_pos && is_poll_task_at(self.log@, q);
          assert(tick_start < q && q < tick_end_pos && is_poll_task_at(self.log@, q));
        }
      }

      executor_inv_preserved(
        old_log, self.log@, tick_start, deferred_pos, first_pop_pos,
        park_pos, drain_reactor_pos, drain_task_pos, tick_end_pos,
        new_tick_has_poll,
      );
    }
  }
}

} // end verus!
