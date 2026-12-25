//! A steal takes two holds, one after the other, and never two locks at once: `Locked::steal_first` on the victim's queue, then
//! `Locked::put_stolen` on the thief's. In between, the thief carries the tasks (`Loot`).
//!
//! What a thief must keep, and how the types ask for it:
//! - **It is free, and carries one loot at a time.** The `Loot` holds the thief's `QueueSm::seen`. Without that the worker can
//!   neither look into its queue, poll, nor steal again. `put_stolen` gives it back.
//! - **No task gets lost.** So it cannot go on before it has put them down.
//! - **It found its own queue empty since its last steal**: `Seen::found_empty`, which `put_stolen` takes away.
//! - **It is another worker of the same runtime**, and the log names the right victim: `Loot` has the number from the victim's queue.

use super::*;
use crate::types::table::WorkerRef;

verus! {

/// Tasks on their way from the victim to the thief.
pub tracked struct Loot {
  tracked entries: Map<TID, Listed>,
  /// The thief's.
  tracked seen: QueueSm::seen,
  /// The victim's log names the same tasks.
  tracked receipt: Receipt,
  ghost thief: CtxIds,
}

impl Loot {
  /// In the order of the victim's queue.
  pub closed spec fn ids(self) -> Seq<TID> {
    self.receipt.ids()
  }

  pub closed spec fn thief(self) -> CtxIds {
    self.thief
  }

  pub closed spec fn victim(self) -> WorkerId {
    self.receipt.victim()
  }

  /// The thief's right to go on.
  pub closed spec fn token(self) -> QueueSm::seen {
    self.seen
  }

  /// `ptrs` are its tasks, in order.
  pub closed spec fn fits(self, ptrs: Seq<TaskPtr>) -> bool {
    &&& 1 <= self.ids().len() == ptrs.len()
    &&& self.ids().no_duplicates()
    &&& forall |i: int| 0 <= i < self.ids().len() ==> self.has(#[trigger] self.ids()[i], ptrs[i])
    &&& self.seen.instance_id() == self.thief.queue.sm
    &&& self.seen.value().polling is None && self.seen.value().found_empty
    &&& self.victim() != self.thief.worker
    &&& self.receipt.thief() == self.thief.worker && self.receipt.runtime() == self.thief.tasks
  }

  closed spec fn has(self, id: TID, ptr: TaskPtr) -> bool {
    &&& self.entries.contains_key(id) && self.entries[id].is_with(self.thief, id, true)
    &&& self.entries[id].flags.value() is Queued && self.entries[id].header.ptr() == ptr.ptr
  }
}

impl Guarded {
  /// The first i tasks of the queue have left the list. The ghost queue still has them.
  spec fn is_robbed(self, k: CtxIds, old: Guarded, i: int) -> bool {
    &&& self.tokens_ok(k) && self.list_ok()
    &&& self == (Guarded { tasks: self.tasks, ptrs: self.ptrs, names: self.names, entries: self.entries, list: self.list, ..old })
    &&& self.ptrs.value()@ == old.ptrs.value()@.skip(i)
    &&& forall |id: TID| #[trigger] self.entries.contains_key(id) <==>
          old.entries.contains_key(id) && !old.contents().take(i).contains(id)
    &&& forall |id: TID| #[trigger] self.entries.contains_key(id) ==> self.same_entry(old, id)
    &&& forall |h: HeaderPerm| #[trigger] self.names@.contains(h) <==>
          old.names@.contains(h) && self.entries.contains_key(id_of(h))
  }

  /// They are out of the ghost queue, too.
  proof fn lemma_robbed(k: CtxIds, old: Guarded, mid: Guarded, new: Guarded, i: int, thief: WorkerId)
    requires
      GuardedInv::inv(k, old),
      1 <= i <= old.contents().len(),
      mid.is_robbed(k, old, i),
      new == (Guarded { queue: new.queue, live: new.live, news: new.news, ..mid }),
      new.queue.instance_id() == old.queue.instance_id() && new.live.instance_id() == old.live.instance_id(),
      new.news.instance_id() == old.news.instance_id(),
      ({
        let e = QueueEvent::StolenBy { ids: old.contents().subrange(0, i), thief };
        &&& new.contents() == queue_after(old.contents(), e)
        &&& new.live.value() == live_after(old.live.value(), e)
        &&& new.news.value() == old.news.value().push(e)
      }),
    ensures
      GuardedInv::inv(k, new),
  {
    let (q0, q) = (old.contents(), new.contents());
    let gone = q0.subrange(0, i);
    let e = QueueEvent::StolenBy { ids: gone, thief };
    assert(gone =~= q0.take(i));
    assert(q =~= q0.skip(i));
    assert forall |id: TID| #[trigger] q0.contains(id) <==> gone.contains(id) || q.contains(id) by {
      if q0.contains(id) {
        let j = choose |j: int| 0 <= j < q0.len() && q0[j] == id;
        if j < i { assert(gone[j] == id); } else { assert(q[j - i] == id); }
      }
      if gone.contains(id) {
        let j = choose |j: int| 0 <= j < gone.len() && gone[j] == id;
        assert(q0[j] == id);
      }
      if q.contains(id) {
        let j = choose |j: int| 0 <= j < q.len() && q[j] == id;
        assert(q0[i + j] == id);
      }
    }
    assert forall |id: TID| !(#[trigger] gone.contains(id) && q.contains(id)) by {
      if gone.contains(id) && q.contains(id) {
        let a = choose |j: int| 0 <= j < gone.len() && gone[j] == id;
        let b = choose |j: int| 0 <= j < q.len() && q[j] == id;
        assert(q0[a] == q0[i + b]);
      }
    }
    assert forall |id: TID| #[trigger] new.entries.contains_key(id) implies new.entry_ok(k, id, None) by {
      assert(old.entry_ok(k, id, None));
      assert(new.same_entry(old, id));
      assert(q0.contains(id) <==> gone.contains(id) || q.contains(id));
    }
    assert(new.queue_ok()) by {
      assert forall |j: int| 0 <= j < q.len() implies ({
        let id = #[trigger] q[j];
        &&& new.entries.contains_key(id)
        &&& new.entries[id].header.ptr() == new.ptrs.value()@[j].ptr
      }) by {
        assert(q[j] == q0[i + j]);
        assert(old.entries.contains_key(q0[i + j]));
        assert(q.contains(q[j]) && !gone.contains(q[j]));
        assert(mid.entries.contains_key(q[j]));
        assert(new.same_entry(old, q[j]));
      }
    }
    assert forall |h: HeaderPerm| #[trigger] new.names@.contains(h) implies
      new.entries.contains_key(h.value().id@) && new.entries[h.value().id@].header == h by {
      assert(mid.names@.contains(h) && old.names@.contains(h));
      assert(mid.entries.contains_key(id_of(h)));
      assert(new.same_entry(old, h.value().id@));
    }
    if let Some(h) = new.polling.value() {
      let id = h.value().id@;
      assert(old.entry_ok(k, id, None));
      assert(!q0.contains(id));
      assert(!gone.contains(id));
      assert(mid.entries.contains_key(id));
      assert(new.same_entry(old, id));
    }
    assert(new.live.value() =~= new.entries.dom());
    assert forall |id: TID| #[trigger] new.fresh.set().contains(id) <==> spawned_in(new.news.value(), id) by {
      spawned_one_more(old.news.value(), e, id);
    }
  }

  /// All is well if `contents` waits in the queue. The ghost queue need not say so yet.
  spec fn is_ok_with(self, k: CtxIds, contents: Seq<TID>) -> bool {
    let ptrs = self.ptrs.value()@;
    &&& self.tokens_ok(k) && self.list_ok()
    &&& forall |id: TID| #[trigger] self.entries.contains_key(id) ==> self.entry_ok_with(k, id, contents)
    &&& forall |h: HeaderPerm| #[trigger] self.names@.contains(h) ==>
          self.entries.contains_key(id_of(h)) && self.entries[id_of(h)].header == h
    &&& ptrs.len() == contents.len() && contents.no_duplicates()
    &&& forall |i: int| 0 <= i < contents.len() ==>
          self.entries.contains_key(#[trigger] contents[i]) && self.entries[contents[i]].header.ptr() == ptrs[i].ptr
  }

  spec fn entry_ok_with(self, k: CtxIds, id: TID, contents: Seq<TID>) -> bool {
    let e = self.entries[id];
    &&& e.wf(k, id)
    &&& self.names@.contains(e.header)
    &&& e.flags.value().runs() <==> self.polling.value() == Some(e.header)
    &&& e.flags.value() is Queued <==> contents.contains(id)
  }
}

impl Locked<'_> {
  /// `me` takes half of what waits here, rounded up, but at most `limit` tasks, and always the first. `buf` gets them in order, and
  /// needs the space already, as this holds the lock. Gives `seen` back if nothing is here,
  /// or if the first task was stolen 2^45 - 1 times.
  pub fn steal_first(
    &mut self,
    me: &WorkerRef,
    limit: usize,
    buf: &mut Vec<TaskPtr>,
    Tracked(seen): Tracked<QueueSm::seen>,
  ) -> (r: Result<Tracked<Loot>, Tracked<QueueSm::seen>>)
    requires
      old(self).wf(),
      me.number() != old(self).key().worker,
      me.table_ids().of(old(self).key().worker) == Some(old(self).key()),
      me.table_ids().of(me.number()) matches Some(k) && seen.instance_id() == k.queue.sm,
      seen.value().polling is None && seen.value().found_empty,
      old(buf)@.len() == 0,
    ensures
      final(self).wf(),
      final(self).key() == old(self).key(),
      final(buf)@.len() <= limit && 2 * final(buf)@.len() <= old(self).contents().len() + 1,
      match r {
        Ok(loot) => {
          &&& loot@.fits(final(buf)@)
          &&& me.table_ids().of(me.number()) == Some(loot@.thief())
          &&& loot@.victim() == old(self).key().worker && loot@.token() == seen
        },
        Err(back) => back@ == seen && final(buf)@.len() == 0,
      },
  {
    proof { use_type_invariant(self.queue); }
    let ghost k = self.queue.key();
    let ghost thief = me.table_ids().of(me.number())->0;
    let ghost before = self.tokens@;
    let ghost q0 = before.contents();
    let hidden = self.hide_slot();
    let len = self.len();
    let half = len - len / 2;
    let n = if half < limit { half } else { limit };
    let tracked mut entries = Map::<TID, Listed>::tracked_empty();
    let mut i: usize = 0;
    assert(before.ptrs.value()@.skip(0) =~= before.ptrs.value()@);
    assert(q0.take(0) =~= Seq::<TID>::empty());
    // From the first to the last, although the first is polled first and should be the freshest in the cache: if a task was stolen
    // too often, those before it can still go. `put_stolen` has the first last.
    while i < n
      invariant
        i <= n <= q0.len(),
        n <= limit && 2 * n <= q0.len() + 1,
        self.held_ok() && k == self.queue.key(),
        k == old(self).key(),
        GuardedInv::inv(k, before) && q0 == before.contents(),
        self.guarded().is_robbed(k, before, i as int),
        me.table_ids().of(k.worker) == Some(k),
        me.table_ids().of(me.number()) == Some(thief),
        buf@.len() == i,
        forall |j: int| 0 <= j < i ==> {
          let id = #[trigger] q0[j];
          &&& entries.contains_key(id) && entries[id].is_with(thief, id, true)
          &&& entries[id].flags.value() is Queued && entries[id].header.ptr() == buf@[j].ptr
        },
      decreases n - i,
    {
      proof { use_type_invariant(self.queue); }
      let ghost mid = self.tokens@;
      let ghost id = q0[i as int];
      let TaskPtr { ptr } = self.queue.ptrs.borrow(Tracked(&self.tokens.borrow().ptrs))[0];
      proof {
        assert(before.entries.contains_key(id));
        assert(before.entry_ok(k, id, None));
        assert(q0.contains(id));
        assert(!q0.take(i as int).contains(id)) by {
          if q0.take(i as int).contains(id) {
            let j = choose |j: int| 0 <= j < i && q0.take(i as int)[j] == id;
            assert(q0[j] == q0[i as int]);
          }
        }
        assert(before.contents().contains(id));
        assert(mid.entries.contains_key(id));
        assert(mid.same_entry(before, id));
        assert(ptr == before.ptrs.value()@[i as int].ptr);
        assert forall |id2: TID| #[trigger] mid.entries.contains_key(id2) implies mid.entries[id2].wf(k, id2) by {
          assert(before.entry_ok(k, id2, None));
          assert(mid.same_entry(before, id2));
        }
      }
      let word;
      {
        let tracked e = self.tokens.borrow().entries.tracked_borrow(id);
        let header = ptr_ref(ptr, Tracked(e.shared.sm.flags_guard_header(e.header, e.flags.value(), &e.named, &e.flags)));
        // So the thief is in the task's table.
        header.ctx.is_same(me.table());
        open_atomic_invariant!(e.shared.word.borrow() => held => {
          word = header.word.load(Tracked(&held.perm));
          proof { e.shared.sm.word_says_place(e.place.value(), &held.word, &e.place); }
        });
      }
      let Some(now) = stolen_word(word, me.worker()) else { break };
      let Tracked(e) = self.unlist(ptr, Ghost(id));
      proof { use_type_invariant(self.queue); }
      let tracked Listed { header: h, shared, accepted, named, flags, place, cell, index, owned, own } = e;
      let tracked mut moved = None;
      {
        let header = ptr_ref(ptr, Tracked(shared.sm.flags_guard_header(h, flags.value(), &named, &flags)));
        open_atomic_invariant!(shared.word.borrow() => held => {
          header.word.store(Tracked(&mut held.perm), now);
          proof {
            shared.sm.word_says_place(place.value(), &held.word, &place);
            self.tokens.borrow_mut().names.delete_singleton(held.member.tracked_take());
            moved = Some(shared.sm.leave(thief.worker, &mut held.word, &flags, place));
          }
        });
      }
      let _ = self.queue.ptrs.borrow_mut(Tracked(&mut self.tokens.borrow_mut().ptrs)).pop_front();
      buf.push(TaskPtr { ptr });
      proof {
        let g = self.tokens@;
        entries.tracked_insert(id, Listed {
          header: h, shared, accepted, named, flags, place: moved.tracked_unwrap(), cell, index, owned, own,
        });
        assert forall |j: int| 0 <= j < i + 1 implies ({
          let id2 = #[trigger] q0[j];
          &&& entries.contains_key(id2) && entries[id2].is_with(thief, id2, true)
          &&& entries[id2].flags.value() is Queued && entries[id2].header.ptr() == buf@[j].ptr
        }) by { if j < i { assert(q0[j] != id); } }
        assert(g.ptrs.value()@ =~= before.ptrs.value()@.skip(i + 1));
        assert(q0.take(i + 1) =~= q0.take(i as int).push(id));
        assert forall |id2: TID| #[trigger] g.entries.contains_key(id2) <==>
          before.entries.contains_key(id2) && !q0.take(i + 1).contains(id2) by {
          assert(mid.entries.contains_key(id2) <==> before.entries.contains_key(id2) && !q0.take(i as int).contains(id2));
          lemma_push_contains(q0.take(i as int), id, id2);
        }
        assert forall |id2: TID| #[trigger] g.entries.contains_key(id2) implies g.same_entry(before, id2) by {
          assert(g.same_entry(mid, id2) && mid.same_entry(before, id2));
        }
        assert forall |h2: HeaderPerm| #[trigger] g.names@.contains(h2) <==>
          before.names@.contains(h2) && g.entries.contains_key(id_of(h2)) by {
          assert(mid.names@.contains(h2) <==> before.names@.contains(h2) && mid.entries.contains_key(id_of(h2)));
          if before.names@.contains(h2) && id_of(h2) == id { assert(before.entries[id].header == h2); }
        }
      }
      i += 1;
    }
    proof { use_type_invariant(self.queue); }
    if i == 0 {
      proof {
        let g = self.tokens@;
        assert forall |id: TID| #[trigger] g.entries.contains_key(id) implies g.entry_ok(k, id, None) by {
          assert(before.entry_ok(k, id, None));
          assert(g.same_entry(before, id));
        }
        assert(g.entries.dom() =~= before.entries.dom());
        assert(g.queue_ok()) by {
          assert forall |j: int| 0 <= j < q0.len() implies ({
            let id = #[trigger] q0[j];
            &&& g.entries.contains_key(id)
            &&& g.entries[id].header.ptr() == g.ptrs.value()@[j].ptr
          }) by { assert(before.entries.contains_key(q0[j])); assert(g.entries.contains_key(q0[j])); assert(g.same_entry(before, q0[j])); }
        }
        assert forall |h: HeaderPerm| #[trigger] g.names@.contains(h) implies
          g.entries.contains_key(h.value().id@) && g.entries[h.value().id@].header == h by {
          assert(before.names@.contains(h));
          assert(g.same_entry(before, h.value().id@));
        }
        if let Some(h) = g.polling.value() { assert(g.same_entry(before, h.value().id@)); }
      }
      self.show_slot(hidden);
      return Err(Tracked(seen));
    }
    let ghost mid = self.tokens@;
    let tracked log = self.queue.log.borrow();
    let Tracked(name) = me.table().name();
    let tracked mut receipt = None;
    open_atomic_invariant!(log.inv() => events => {
      proof {
        let tracked g = self.tokens.borrow_mut();
        let tracked given = g.sm.steal(i as nat, thief.worker, &mut events.log, &mut g.queue, &mut g.live, &mut g.news);
        receipt = Some(Receipt::new(g.sm.clone(), given, name.dup(), k.worker));
      }
    });
    proof {
      Guarded::lemma_robbed(k, before, mid, self.tokens@, i as int, thief.worker);
      let ids = q0.take(i as int);
      assert forall |j: int| 0 <= j < ids.len() implies #[trigger] ids[j] == q0[j] by { }
    }
    let tracked loot = Loot { entries, seen, receipt: receipt.tracked_unwrap(), thief };
    self.show_slot(hidden);
    Ok(Tracked(loot))
  }

  /// Puts a stolen task at the end of the live task list, and takes the mark out of its word. Both happen in this hold, so a wake
  /// that found the mark and then took the lock comes before the task's next poll.
  pub(super) fn enlist(&mut self, ptr: *mut TaskHeader, Ghost(id): Ghost<TID>, Tracked(e): Tracked<Listed>)
    requires
      old(self).held_ok(),
      old(self).guarded().tokens_ok(old(self).key()) && old(self).guarded().list_ok(),
      e.is_with(old(self).key(), id, true) && e.header.ptr() == ptr,
      !old(self).guarded().entries.contains_key(id) && !old(self).guarded().names@.contains(e.header),
      !*old(self).guarded().closed.value(),
    ensures
      final(self).held_ok() && final(self).key() == old(self).key(),
      ({
        let (g0, g) = (old(self).guarded(), final(self).guarded());
        &&& g == (Guarded { tasks: g.tasks, names: g.names, entries: g.entries, list: g.list, ..g0 })
        &&& g.tokens_ok(old(self).key()) && g.list_ok()
        &&& g.entries == g0.entries.insert(id, g.entries[id])
        &&& g.entries[id].wf(old(self).key(), id)
        &&& g.entries[id].header == e.header && g.entries[id].flags == e.flags
        &&& g.names@ == g0.names@.insert(e.header)
      }),
  {
    proof { use_type_invariant(self.queue); }
    let ghost before = self.tokens@;
    let idx = self.queue.tasks.borrow(Tracked(&self.tokens.borrow().tasks)).len();
    self.queue.tasks.borrow_mut(Tracked(&mut self.tokens.borrow_mut().tasks)).push(TaskPtr { ptr });
    let tracked Listed { header: h, shared, accepted, named, flags, place, cell, mut index, owned, own } = e;
    let tracked mut arrived = None;
    {
      let header = ptr_ref(ptr, Tracked(shared.sm.flags_guard_header(h, flags.value(), &named, &flags)));
      header.live_idx.write(Tracked(&mut index), idx);
      let word;
      open_atomic_invariant!(shared.word.borrow() => held => {
        word = header.word.load(Tracked(&held.perm));
        proof { shared.sm.word_says_place(place.value(), &held.word, &place); }
      });
      let word = arrived_word(word);
      open_atomic_invariant!(shared.word.borrow() => held => {
        header.word.store(Tracked(&mut held.perm), word);
        proof {
          shared.sm.word_says_place(place.value(), &held.word, &place);
          arrived = Some(shared.sm.arrive(&mut held.word, place));
          held.member = Some(self.tokens.borrow_mut().names.insert(h));
        }
      });
    }
    proof {
      let tracked g = self.tokens.borrow_mut();
      g.list = g.list.push(id);
      g.entries.tracked_insert(id, Listed {
        header: h, shared, accepted, named, flags, place: arrived.tracked_unwrap(), cell, index, owned, own,
      });
      let g = *g;
      assert(g.list_ok()) by {
        assert forall |j: int| 0 <= j < g.list.len() implies ({
          let id2 = #[trigger] g.list[j];
          &&& g.entries.contains_key(id2)
          &&& *g.entries[id2].index.value() == j
          &&& g.entries[id2].header.ptr() == g.tasks.value()@[j].ptr
        }) by {
          if j < idx { assert(g.list[j] == before.list[j]); assert(before.entries.contains_key(before.list[j])); }
        }
        assert forall |id2: TID| #[trigger] g.entries.contains_key(id2) implies
          *g.entries[id2].index.value() < g.tasks.value()@.len() && g.list[*g.entries[id2].index.value() as int] == id2 by {
          if id2 != id { assert(before.entries.contains_key(id2)); }
        }
      }
    }
  }

  /// The thief puts its loot down in its own queue: the first task goes to its poll, the others before all that waits here. First it
  /// looks: gives what it saw then as the third.
  pub fn put_stolen(
    &mut self,
    buf: &mut Vec<TaskPtr>,
    Tracked(loot): Tracked<Loot>,
    Tracked(ids): Tracked<&mut IdLog>,
  ) -> (r: (Turn, Tracked<QueueSm::seen>, Ghost<QueueSm::seen>))
    requires
      old(self).wf(),
      old(self).key() == loot.thief(),
      loot.fits(old(buf)@),
      old(ids).id() == old(self).key().tasks,
    ensures
      final(self).wf(),
      final(self).key() == old(self).key(),
      final(buf)@.len() == 0,
      r.0.wf() && r.0.pollable(),
      r.1@.instance_id() == old(self).key().queue.sm,
      r.2@.instance_id() == old(self).key().queue.sm,
      looked(loot.token().value(), *old(ids), r.2@.value(), *final(ids)),
      ({
        let e = QueueEvent::StolenFrom { first: r.0.id(), rest: loot.ids().skip(1), victim: loot.victim() };
        let seen = r.1@.value();
        &&& loot.ids().len() >= 1 && loot.ids()[0] == r.0.id()
        &&& seen == (Seen {
          log: r.2@.value().log.push(e), queue: queue_after(r.2@.value().queue, e), live: live_after(r.2@.value().live, e),
          polling: Some(r.0.header()), found_empty: false,
        })
        &&& all_live(seen.queue, seen.live)
        &&& seen.live.contains(r.0.id()) && !seen.queue.contains(r.0.id())
        &&& seen.live.disjoint(final(ids).finished())
      }),
  {
    proof { use_type_invariant(self.queue); }
    let ghost k = self.queue.key();
    let ghost (names, victim) = (loot.ids(), loot.victim());
    let tracked Loot { mut entries, mut seen, receipt, thief: _ } = loot;
    self.look(Tracked(&mut seen), Tracked(&mut *ids));
    let ghost looked = seen;
    proof {
      let tracked g = self.tokens.borrow_mut();
      g.lemma_open(k, &mut seen);
      g.sm.all_is_seen(&g.queue, &g.live, &g.news, &seen);
      g.sm.polling_is_seen(&g.polling, &seen);
    }
    let ghost before = self.tokens@;
    let ghost q0 = before.contents();
    let ghost n = names.len() as int;
    let mut j = buf.len();
    proof {
      assert(names.skip(n) + q0 =~= q0);
      assert forall |id: TID| #[trigger] before.entries.contains_key(id) implies before.entry_ok_with(k, id, q0) by {
        assert(before.entry_ok(k, id, None));
      }
    }
    while j > 1
      invariant
        1 <= j <= n,
        n == names.len() && names.no_duplicates(),
        self.held_ok() && k == self.queue.key(),
        k == old(self).key(),
        self.guarded().is_ok_with(k, names.skip(j as int) + q0),
        self.guarded() == (Guarded {
          tasks: self.guarded().tasks, ptrs: self.guarded().ptrs, names: self.guarded().names,
          entries: self.guarded().entries, list: self.guarded().list, ..before
        }),
        !*before.closed.value() && before.polling.value() is None && before.tokens_ok(k),
        forall |id: TID| #[trigger] self.guarded().entries.contains_key(id) <==>
          before.entries.contains_key(id) || names.skip(j as int).contains(id),
        buf@.len() == j,
        ids.id() == k.tasks,
        forall |i: int| 0 <= i < j ==> {
          let id = #[trigger] names[i];
          &&& entries.contains_key(id) && entries[id].is_with(k, id, true)
          &&& entries[id].flags.value() is Queued && entries[id].header.ptr() == buf@[i].ptr
        },
        forall |i: int| j <= i < n ==> !ids.finished().contains(#[trigger] names[i]),
      decreases j,
    {
      proof { use_type_invariant(self.queue); }
      let ghost mid = self.tokens@;
      let ghost queue = names.skip(j as int) + q0;
      j -= 1;
      let ghost id = names[j as int];
      let TaskPtr { ptr } = buf.pop().unwrap();
      let tracked mut e = entries.tracked_remove(id);
      proof {
        ids.lemma_owned(&e.owned);
        if mid.entries.contains_key(id) {
          assert(mid.entry_ok_with(k, id, queue));
          e.owned.unique(&self.tokens.borrow().entries.tracked_borrow(id).owned);
        }
      }
      let ghost h = e.header;
      self.enlist(ptr, Ghost(id), Tracked(e));
      proof { use_type_invariant(self.queue); }
      self.queue.ptrs.borrow_mut(Tracked(&mut self.tokens.borrow_mut().ptrs)).push_front(TaskPtr { ptr });
      proof {
        let g = self.tokens@;
        let queue2 = names.skip(j as int) + q0;
        assert(queue2 =~= seq![id] + queue);
        if queue.contains(id) {
          let i = choose |i: int| 0 <= i < queue.len() && queue[i] == id;
          assert(mid.entries.contains_key(queue[i]));
        }
        assert forall |id2: TID| #[trigger] queue2.contains(id2) <==> id2 == id || queue.contains(id2) by {
          lemma_front_contains(id, queue, id2);
        }
        assert(names.skip(j as int) =~= seq![id] + names.skip(j + 1));
        assert forall |id2: TID| #[trigger] g.entries.contains_key(id2) <==>
          before.entries.contains_key(id2) || names.skip(j as int).contains(id2) by {
          lemma_front_contains(id, names.skip(j + 1), id2);
          assert(mid.entries.contains_key(id2) <==> before.entries.contains_key(id2) || names.skip(j + 1).contains(id2));
        }
        assert forall |id2: TID| #[trigger] g.entries.contains_key(id2) implies g.entry_ok_with(k, id2, queue2) by {
          if id2 != id { assert(mid.entry_ok_with(k, id2, queue)); }
          assert(queue2.contains(id2) <==> id2 == id || queue.contains(id2));
        }
        assert forall |h2: HeaderPerm| #[trigger] g.names@.contains(h2) implies
          g.entries.contains_key(id_of(h2)) && g.entries[id_of(h2)].header == h2 by {
          if h2 != h { assert(mid.names@.contains(h2)); }
        }
        assert forall |i: int| 0 <= i < queue2.len() implies
          g.entries.contains_key(#[trigger] queue2[i]) && g.entries[queue2[i]].header.ptr() == g.ptrs.value()@[i].ptr by {
          if i > 0 { assert(queue2[i] == queue[i - 1]); assert(mid.entries.contains_key(queue[i - 1])); }
        }
        assert(queue2.no_duplicates()) by {
          assert forall |a: int, b: int| 0 <= a < b < queue2.len() implies queue2[a] != queue2[b] by {
            assert(queue2[b] == queue[b - 1]);
            if a > 0 { assert(queue2[a] == queue[a - 1]); } else { assert(queue.contains(queue[b - 1])); }
          }
        }
        assert forall |i: int| 0 <= i < j implies ({
          let id2 = #[trigger] names[i];
          &&& entries.contains_key(id2) && entries[id2].is_with(k, id2, true)
          &&& entries[id2].flags.value() is Queued && entries[id2].header.ptr() == buf@[i].ptr
        }) by { assert(names[i] != names[j as int]); }
      }
    }
    // The first, which is polled next, comes last: so it is still in the cache.
    let ghost mid = self.tokens@;
    let ghost id = names[0];
    let ghost rest = names.skip(1);
    let ghost queue = rest + q0;
    let TaskPtr { ptr } = buf.pop().unwrap();
    let tracked mut e = entries.tracked_remove(id);
    proof {
      ids.lemma_owned(&e.owned);
      if mid.entries.contains_key(id) {
        assert(mid.entry_ok_with(k, id, queue));
        e.owned.unique(&self.tokens.borrow().entries.tracked_borrow(id).owned);
      }
    }
    let ghost h = e.header;
    self.enlist(ptr, Ghost(id), Tracked(e));
    proof { use_type_invariant(self.queue); }
    let ghost mid2 = self.tokens@;
    let tracked mut e = self.tokens.borrow_mut().entries.tracked_remove(id);
    let tracked mut own = e.own.tracked_take();
    {
      let header = ptr_ref(ptr, Tracked(own.header_perm()));
      header.flags.write(Tracked(&mut e.cell), Flags::Running);
    }
    let tracked accepted = e.accepted.clone();
    proof {
      let tracked Listed { header, shared, accepted, named, flags, place, cell, index, owned, own: _ } = e;
      let tracked flags = shared.sm.start_poll(flags, &place, &mut own.turn);
      let tracked g = self.tokens.borrow_mut();
      g.entries.tracked_insert(id, Listed { header, shared, accepted, named, flags, place, cell, index, owned, own: None });
    }
    let tracked log = self.queue.log.borrow();
    open_atomic_invariant!(log.inv() => events => {
      proof {
        let tracked g = self.tokens.borrow_mut();
        let ghost place = events.log.value().len() as int;
        g.sm.put_stolen(h, rest, victim, &mut events.log, &mut g.queue, &mut g.live, &g.news, &mut g.polling, &mut seen);
        assert(receipt.ids() =~= seq![id] + rest);
        events.receipts.tracked_insert(place, receipt);
      }
    });
    proof {
      let g = self.tokens@;
      assert(g.contents() == queue);
      assert(g.entries =~= mid.entries.insert(id, g.entries[id]));
      if queue.contains(id) {
        let i = choose |i: int| 0 <= i < queue.len() && queue[i] == id;
        assert(mid.entries.contains_key(queue[i]));
      }
      assert forall |id2: TID| #[trigger] g.entries.contains_key(id2) implies g.entry_ok(k, id2, None) by {
        if id2 != id { assert(mid.entry_ok_with(k, id2, queue)); }
      }
      assert(g.list_ok()) by {
        assert forall |j: int| 0 <= j < g.list.len() implies ({
          let id2 = #[trigger] g.list[j];
          &&& g.entries.contains_key(id2)
          &&& *g.entries[id2].index.value() == j
          &&& g.entries[id2].header.ptr() == g.tasks.value()@[j].ptr
        }) by { assert(mid2.entries.contains_key(mid2.list[j])); }
        assert forall |id2: TID| #[trigger] g.entries.contains_key(id2) implies
          *g.entries[id2].index.value() < g.tasks.value()@.len() && g.list[*g.entries[id2].index.value() as int] == id2 by {
          assert(mid2.entries.contains_key(id2));
        }
      }
      assert forall |h2: HeaderPerm| #[trigger] g.names@.contains(h2) implies
        g.entries.contains_key(h2.value().id@) && g.entries[h2.value().id@].header == h2 by {
        if h2 != h { assert(mid.names@.contains(h2)); }
      }
      assert(g.queue_ok()) by {
        assert forall |j: int| 0 <= j < queue.len() implies ({
          let id2 = #[trigger] queue[j];
          &&& g.entries.contains_key(id2)
          &&& g.entries[id2].header.ptr() == g.ptrs.value()@[j].ptr
        }) by { assert(mid.entries.contains_key(queue[j])); assert(queue.contains(queue[j])); }
      }
      assert(g.live.value() =~= g.entries.dom()) by {
        assert forall |id2: TID| #[trigger] g.live.value().contains(id2) <==> g.entries.contains_key(id2) by {
          assert(rest.to_set().contains(id2) <==> rest.contains(id2));
          assert(mid.entries.contains_key(id2) <==> before.entries.contains_key(id2) || rest.contains(id2));
          assert(before.live.value().contains(id2) <==> before.entries.contains_key(id2));
        }
      }
      let live = seen.value().live;
      assert forall |i: int| 0 <= i < queue.len() implies live.contains(#[trigger] queue[i]) by {
        assert(mid.entries.contains_key(queue[i]));
      }
      assert forall |id2: TID| !(#[trigger] live.contains(id2) && ids.finished().contains(id2)) by {
        if rest.contains(id2) {
          let i = choose |i: int| 0 <= i < rest.len() && rest[i] == id2;
          assert(names[i + 1] == id2);
        }
        assert(rest.to_set().contains(id2) <==> rest.contains(id2));
      }
      assert(live.disjoint(ids.finished()));
    }
    (Turn { ptr, token: Tracked(own), accepted: Tracked(accepted) }, Tracked(seen), Ghost(looked))
  }
}

proof fn lemma_push_contains(s: Seq<TID>, a: TID, b: TID)
  ensures s.push(a).contains(b) <==> b == a || s.contains(b),
{
  let t = s.push(a);
  assert(t[s.len() as int] == a);
  if s.contains(b) {
    let i = choose |i: int| 0 <= i < s.len() && s[i] == b;
    assert(t[i] == b);
  }
  if t.contains(b) && b != a {
    let i = choose |i: int| 0 <= i < t.len() && t[i] == b;
    assert(s[i] == b);
  }
}

proof fn lemma_front_contains(a: TID, s: Seq<TID>, b: TID)
  ensures (seq![a] + s).contains(b) <==> b == a || s.contains(b),
{
  let t = seq![a] + s;
  assert(t[0] == a);
  if s.contains(b) {
    let i = choose |i: int| 0 <= i < s.len() && s[i] == b;
    assert(t[i + 1] == b);
  }
  if t.contains(b) && b != a {
    let i = choose |i: int| 0 <= i < t.len() && t[i] == b;
    assert(s[i - 1] == b);
  }
}

}
