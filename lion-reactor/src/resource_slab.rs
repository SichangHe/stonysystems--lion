use crate::spec::types::{InstantView, ResourceIdView, ResourceSlotView, WakerView};
use vstd::prelude::*;
use vstd::iset::ISet;

verus! {

pub closed spec fn derive_timer_map(m: IMap<nat, ResourceSlotView>)
  -> IMap<ResourceIdView, (InstantView, ResourceIdView, int)>
{
  IMap::new(
    |k: nat| m.contains_key(k) && m[k].is_timer(),
    |k: nat| m[k].get_timer_entry(),
  )
}

pub closed spec fn derive_timer_set(m: IMap<nat, ResourceSlotView>)
  -> ISet<(InstantView, ResourceIdView, int)>
{
  ISet::new(|e: (InstantView, ResourceIdView, int)|
    exists |k: nat| m.contains_key(k) && m[k].is_timer() && m[k].get_timer_entry() == e
  )
}

pub closed spec fn derive_timer_wakers(m: IMap<nat, ResourceSlotView>)
  -> IMap<ResourceIdView, WakerView>
{
  IMap::new(
    |k: nat| m.contains_key(k) && m[k].is_timer(),
    |k: nat| m[k].get_timer_waker(),
  )
}

pub closed spec fn derive_read_wakers(m: IMap<nat, ResourceSlotView>)
  -> IMap<ResourceIdView, WakerView>
{
  IMap::new(
    |k: nat| m.contains_key(k) && m[k].is_io() && m[k].get_read_waker().is_some(),
    |k: nat| m[k].get_read_waker().unwrap(),
  )
}

pub closed spec fn derive_write_wakers(m: IMap<nat, ResourceSlotView>)
  -> IMap<ResourceIdView, WakerView>
{
  IMap::new(
    |k: nat| m.contains_key(k) && m[k].is_io() && m[k].get_write_waker().is_some(),
    |k: nat| m[k].get_write_waker().unwrap(),
  )
}

/// What the registered resources are, for the proofs only. The resources themselves are in
/// `SocketRecord` and `lion_timer_wheel::Timer`.
pub struct ResourceSlab {
  pub inner: Ghost<IMap<nat, ResourceSlotView>>,
}

impl View for ResourceSlab {
  type V = IMap<nat, ResourceSlotView>;

  open spec fn view(&self) -> IMap<nat, ResourceSlotView> {
    self.inner@
  }
}

impl ResourceSlab {
  pub open spec fn slab_wf(&self) -> bool {
    true
  }

  pub proof fn no_wakers(&self, k: nat)
    requires !self@.contains_key(k),
    ensures
      !self.read_wakers_view().contains_key(k),
      !self.write_wakers_view().contains_key(k),
  {
    reveal(ResourceSlab::read_wakers_view);
    reveal(ResourceSlab::write_wakers_view);
    reveal(derive_read_wakers);
    reveal(derive_write_wakers);
  }

  pub proof fn timer_map_key_is_timer(&self, k: nat)
    requires self.timer_map_view().contains_key(k),
    ensures self@.contains_key(k), self@[k].is_timer(),
  {
    reveal(ResourceSlab::timer_map_view);
    reveal(derive_timer_map);
  }

  pub closed spec fn timer_set_view(&self) -> ISet<(InstantView, ResourceIdView, int)> {
    derive_timer_set(self@)
  }

  pub closed spec fn timer_map_view(&self) -> IMap<ResourceIdView, (InstantView, ResourceIdView, int)> {
    derive_timer_map(self@)
  }

  pub closed spec fn timer_wakers_view(&self) -> IMap<ResourceIdView, WakerView> {
    derive_timer_wakers(self@)
  }

  pub closed spec fn read_wakers_view(&self) -> IMap<ResourceIdView, WakerView> {
    derive_read_wakers(self@)
  }

  pub closed spec fn write_wakers_view(&self) -> IMap<ResourceIdView, WakerView> {
    derive_write_wakers(self@)
  }

  pub fn new() -> (result: Self)
    ensures
      result.slab_wf(),
      result@ == IMap::<nat, ResourceSlotView>::empty(),
      result.timer_set_view().finite(),
      result.timer_set_view() == ISet::<(InstantView, ResourceIdView, int)>::empty(),
      result.timer_map_view() == IMap::<ResourceIdView, (InstantView, ResourceIdView, int)>::empty(),
      result.timer_wakers_view() == IMap::<ResourceIdView, WakerView>::empty(),
      result.read_wakers_view() == IMap::<ResourceIdView, WakerView>::empty(),
      result.write_wakers_view() == IMap::<ResourceIdView, WakerView>::empty(),
  {
    let inner = Ghost(IMap::empty());
    let result = ResourceSlab { inner };
    proof {
      reveal(ResourceSlab::timer_set_view);
      reveal(ResourceSlab::timer_map_view);
      reveal(ResourceSlab::timer_wakers_view);
      reveal(ResourceSlab::read_wakers_view);
      reveal(ResourceSlab::write_wakers_view);
      reveal(derive_timer_set);
      reveal(derive_timer_map);
      reveal(derive_timer_wakers);
      reveal(derive_read_wakers);
      reveal(derive_write_wakers);
      assert(result@ =~= IMap::<nat, ResourceSlotView>::empty());
      assert(derive_timer_map(result@) =~= IMap::<ResourceIdView, (InstantView, ResourceIdView, int)>::empty());
      assert(derive_timer_wakers(result@) =~= IMap::<ResourceIdView, WakerView>::empty());
      assert(derive_read_wakers(result@) =~= IMap::<ResourceIdView, WakerView>::empty());
      assert(derive_write_wakers(result@) =~= IMap::<ResourceIdView, WakerView>::empty());
      assert(derive_timer_set(result@) =~= ISet::<(InstantView, ResourceIdView, int)>::empty());
    }
    result
  }

  pub fn v_set_read_waker(&mut self, Ghost(key): Ghost<u64>, Ghost(waker): Ghost<WakerView>)
    requires
      old(self).slab_wf(),
      old(self)@.contains_key(key as nat),
      old(self)@[key as nat].is_io(),
    ensures
      final(self).slab_wf(),
      final(self)@ == old(self)@.insert(key as nat,
        ResourceSlotView::Io { read_waker: Some(waker), write_waker: old(self)@[key as nat].get_write_waker() }),
      final(self).read_wakers_view() == old(self).read_wakers_view().insert(key as nat, waker),
      final(self).write_wakers_view() == old(self).write_wakers_view(),
      final(self).timer_set_view() == old(self).timer_set_view(),
      final(self).timer_map_view() == old(self).timer_map_view(),
      final(self).timer_wakers_view() == old(self).timer_wakers_view(),
  {
    let ghost old_m = self@;
    let ghost k = key as nat;
    proof {
      self.inner@ = old_m.insert(k, ResourceSlotView::Io { read_waker: Some(waker), write_waker: old_m[k].get_write_waker() });
      reveal(ResourceSlab::timer_set_view);
      reveal(ResourceSlab::timer_map_view);
      reveal(ResourceSlab::timer_wakers_view);
      reveal(ResourceSlab::read_wakers_view);
      reveal(ResourceSlab::write_wakers_view);
      reveal(derive_timer_set);
      reveal(derive_timer_map);
      reveal(derive_timer_wakers);
      reveal(derive_read_wakers);
      reveal(derive_write_wakers);

      let new_m = self@;
      let new_slot = new_m[k];

      assert(derive_timer_map(new_m) =~= derive_timer_map(old_m));
      assert(derive_timer_wakers(new_m) =~= derive_timer_wakers(old_m));
      assert(derive_write_wakers(new_m) =~= derive_write_wakers(old_m));
      assert(derive_read_wakers(new_m) =~= derive_read_wakers(old_m).insert(k, waker));
      assert(derive_timer_set(new_m) =~= derive_timer_set(old_m)) by {
        assert forall |e: (InstantView, ResourceIdView, int)|
          derive_timer_set(new_m).contains(e) <==> derive_timer_set(old_m).contains(e)
        by {
          if derive_timer_set(new_m).contains(e) {
            let witness = choose |w: nat| new_m.contains_key(w) && new_m[w].is_timer() && new_m[w].get_timer_entry() == e;
            assert(witness != k);
            assert(old_m.contains_key(witness));
            assert(old_m[witness] == new_m[witness]);
          }
          if derive_timer_set(old_m).contains(e) {
            let witness = choose |w: nat| old_m.contains_key(w) && old_m[w].is_timer() && old_m[w].get_timer_entry() == e;
            assert(witness != k);
            assert(new_m.contains_key(witness));
            assert(new_m[witness] == old_m[witness]);
          }
        };
      };
    }
  }

  pub fn v_set_write_waker(&mut self, Ghost(key): Ghost<u64>, Ghost(waker): Ghost<WakerView>)
    requires
      old(self).slab_wf(),
      old(self)@.contains_key(key as nat),
      old(self)@[key as nat].is_io(),
    ensures
      final(self).slab_wf(),
      final(self)@ == old(self)@.insert(key as nat,
        ResourceSlotView::Io { read_waker: old(self)@[key as nat].get_read_waker(), write_waker: Some(waker) }),
      final(self).write_wakers_view() == old(self).write_wakers_view().insert(key as nat, waker),
      final(self).read_wakers_view() == old(self).read_wakers_view(),
      final(self).timer_set_view() == old(self).timer_set_view(),
      final(self).timer_map_view() == old(self).timer_map_view(),
      final(self).timer_wakers_view() == old(self).timer_wakers_view(),
  {
    let ghost old_m = self@;
    let ghost k = key as nat;
    proof {
      self.inner@ = old_m.insert(k, ResourceSlotView::Io { read_waker: old_m[k].get_read_waker(), write_waker: Some(waker) });
      reveal(ResourceSlab::timer_set_view);
      reveal(ResourceSlab::timer_map_view);
      reveal(ResourceSlab::timer_wakers_view);
      reveal(ResourceSlab::read_wakers_view);
      reveal(ResourceSlab::write_wakers_view);
      reveal(derive_timer_set);
      reveal(derive_timer_map);
      reveal(derive_timer_wakers);
      reveal(derive_read_wakers);
      reveal(derive_write_wakers);

      let new_m = self@;

      assert(derive_timer_map(new_m) =~= derive_timer_map(old_m));
      assert(derive_timer_wakers(new_m) =~= derive_timer_wakers(old_m));
      assert(derive_read_wakers(new_m) =~= derive_read_wakers(old_m));
      assert(derive_write_wakers(new_m) =~= derive_write_wakers(old_m).insert(k, waker));
      assert(derive_timer_set(new_m) =~= derive_timer_set(old_m)) by {
        assert forall |e: (InstantView, ResourceIdView, int)|
          derive_timer_set(new_m).contains(e) <==> derive_timer_set(old_m).contains(e)
        by {
          if derive_timer_set(new_m).contains(e) {
            let witness = choose |w: nat| new_m.contains_key(w) && new_m[w].is_timer() && new_m[w].get_timer_entry() == e;
            assert(witness != k);
            assert(old_m.contains_key(witness));
          }
          if derive_timer_set(old_m).contains(e) {
            let witness = choose |w: nat| old_m.contains_key(w) && old_m[w].is_timer() && old_m[w].get_timer_entry() == e;
            assert(witness != k);
            assert(new_m.contains_key(witness));
            assert(new_m[witness] == old_m[witness]);
          }
        };
      };
    }
  }

  #[inline]
  pub fn v_insert_timer_slot(
    &mut self,
    Ghost(key): Ghost<u64>,
    Ghost(entry): Ghost<(InstantView, ResourceIdView, int)>,
    Ghost(waker): Ghost<WakerView>,
  )
    requires
      old(self).slab_wf(),
      !old(self)@.contains_key(key as nat),
      old(self).timer_set_view().finite(),
    ensures
      final(self).slab_wf(),
      final(self)@ == old(self)@.insert(key as nat, ResourceSlotView::Timer { entry, waker: waker }),
      final(self).timer_set_view() == old(self).timer_set_view().insert(entry),
      final(self).timer_set_view().finite(),
      final(self).timer_map_view() == old(self).timer_map_view().insert(key as nat, entry),
      final(self).timer_wakers_view() == old(self).timer_wakers_view().insert(key as nat, waker),
      final(self).read_wakers_view() == old(self).read_wakers_view(),
      final(self).write_wakers_view() == old(self).write_wakers_view(),
  {
    let ghost old_m = self@;
    proof {
      self.inner@ = old_m.insert(key as nat, ResourceSlotView::Timer { entry, waker });
      reveal(ResourceSlab::timer_set_view);
      reveal(ResourceSlab::timer_map_view);
      reveal(ResourceSlab::timer_wakers_view);
      reveal(ResourceSlab::read_wakers_view);
      reveal(ResourceSlab::write_wakers_view);
      reveal(derive_timer_set);
      reveal(derive_timer_map);
      reveal(derive_timer_wakers);
      reveal(derive_read_wakers);
      reveal(derive_write_wakers);

      let k = key as nat;
      let new_m = self@;
      let slot = ResourceSlotView::Timer { entry, waker: waker };

      assert(derive_timer_map(new_m) =~= derive_timer_map(old_m).insert(k, entry));
      assert(derive_timer_wakers(new_m) =~= derive_timer_wakers(old_m).insert(k, waker));
      assert(derive_read_wakers(new_m) =~= derive_read_wakers(old_m));
      assert(derive_write_wakers(new_m) =~= derive_write_wakers(old_m));

      assert(derive_timer_set(new_m) =~= derive_timer_set(old_m).insert(entry)) by {
        assert forall |e: (InstantView, ResourceIdView, int)|
          derive_timer_set(new_m).contains(e) <==> derive_timer_set(old_m).insert(entry).contains(e)
        by {
          if derive_timer_set(new_m).contains(e) {
            let witness = choose |w: nat| new_m.contains_key(w) && new_m[w].is_timer() && new_m[w].get_timer_entry() == e;
            if witness == k {
              assert(e == entry);
            } else {
              assert(old_m.contains_key(witness));
              assert(old_m[witness] == new_m[witness]);
            }
          }
          if derive_timer_set(old_m).insert(entry).contains(e) {
            if e == entry {
              assert(new_m.contains_key(k));
              assert(new_m[k].is_timer());
              assert(new_m[k].get_timer_entry() == entry);
            } else {
              assert(derive_timer_set(old_m).contains(e));
              let witness = choose |w: nat| old_m.contains_key(w) && old_m[w].is_timer() && old_m[w].get_timer_entry() == e;
              assert(new_m.contains_key(witness));
              assert(new_m[witness] == old_m[witness]);
            }
          }
        };
      };
    }
  }

  pub fn v_insert_io_slot(&mut self, Ghost(key): Ghost<u64>)
    requires
      old(self).slab_wf(),
      !old(self)@.contains_key(key as nat),
    ensures
      final(self).slab_wf(),
      final(self)@ == old(self)@.insert(key as nat, ResourceSlotView::Io { read_waker: None, write_waker: None }),
      final(self).read_wakers_view() == old(self).read_wakers_view(),
      final(self).write_wakers_view() == old(self).write_wakers_view(),
      final(self).timer_set_view() == old(self).timer_set_view(),
      final(self).timer_map_view() == old(self).timer_map_view(),
      final(self).timer_wakers_view() == old(self).timer_wakers_view(),
  {
    let ghost old_m = self@;
    proof {
      self.inner@ = old_m.insert(key as nat, ResourceSlotView::Io { read_waker: None, write_waker: None });
      reveal(ResourceSlab::timer_set_view);
      reveal(ResourceSlab::timer_map_view);
      reveal(ResourceSlab::timer_wakers_view);
      reveal(ResourceSlab::read_wakers_view);
      reveal(ResourceSlab::write_wakers_view);
      reveal(derive_timer_set);
      reveal(derive_timer_map);
      reveal(derive_timer_wakers);
      reveal(derive_read_wakers);
      reveal(derive_write_wakers);

      let k = key as nat;
      let new_m = self@;

      assert(derive_timer_map(new_m) =~= derive_timer_map(old_m));
      assert(derive_timer_wakers(new_m) =~= derive_timer_wakers(old_m));
      assert(derive_read_wakers(new_m) =~= derive_read_wakers(old_m));
      assert(derive_write_wakers(new_m) =~= derive_write_wakers(old_m));
      assert(derive_timer_set(new_m) =~= derive_timer_set(old_m)) by {
        assert forall |e: (InstantView, ResourceIdView, int)|
          derive_timer_set(new_m).contains(e) <==> derive_timer_set(old_m).contains(e)
        by {
          if derive_timer_set(new_m).contains(e) {
            let witness = choose |w: nat| new_m.contains_key(w) && new_m[w].is_timer() && new_m[w].get_timer_entry() == e;
            if witness == k {
              assert(!new_m[k].is_timer());
              assert(false);
            }
            assert(old_m.contains_key(witness));
          }
          if derive_timer_set(old_m).contains(e) {
            let witness = choose |w: nat| old_m.contains_key(w) && old_m[w].is_timer() && old_m[w].get_timer_entry() == e;
            assert(witness != k);
            assert(new_m.contains_key(witness));
            assert(new_m[witness] == old_m[witness]);
          }
        };
      };
    }
  }

  #[inline]
  pub fn v_remove_timer_slot(&mut self, Ghost(key): Ghost<u64>)
    requires
      old(self).slab_wf(),
      old(self).timer_set_view().finite(),
      old(self)@.contains_key(key as nat) ==> old(self)@[key as nat].is_timer(),
      forall |r: nat| #![auto] old(self).timer_map_view().contains_key(r) ==> old(self).timer_map_view()[r].1 == r,
    ensures
      final(self)@ == old(self)@.remove(key as nat),
      old(self).timer_map_view().contains_key(key as nat) ==> {
        let entry = old(self).timer_map_view()[key as nat];
        final(self).timer_set_view() == old(self).timer_set_view().remove(entry) &&
        final(self).timer_map_view() == old(self).timer_map_view().remove(key as nat) &&
        final(self).timer_wakers_view() == old(self).timer_wakers_view().remove(key as nat)
      },
      !old(self).timer_map_view().contains_key(key as nat) ==> {
        final(self).timer_set_view() == old(self).timer_set_view() &&
        final(self).timer_map_view() == old(self).timer_map_view() &&
        final(self).timer_wakers_view() == old(self).timer_wakers_view()
      },
      final(self).slab_wf(),
      final(self).timer_set_view().finite(),
      final(self).read_wakers_view() == old(self).read_wakers_view(),
      final(self).write_wakers_view() == old(self).write_wakers_view(),
  {
    let ghost old_m = self@;
    let ghost k = key as nat;
    proof {
      self.inner@ = old_m.remove(k);
      reveal(ResourceSlab::timer_set_view);
      reveal(ResourceSlab::timer_map_view);
      reveal(ResourceSlab::timer_wakers_view);
      reveal(ResourceSlab::read_wakers_view);
      reveal(ResourceSlab::write_wakers_view);
      reveal(derive_timer_set);
      reveal(derive_timer_map);
      reveal(derive_timer_wakers);
      reveal(derive_read_wakers);
      reveal(derive_write_wakers);

      let new_m = self@;

      assert(derive_read_wakers(new_m) =~= derive_read_wakers(old_m));
      assert(derive_write_wakers(new_m) =~= derive_write_wakers(old_m));

      if derive_timer_map(old_m).contains_key(k) {
        assert(old_m.contains_key(k) && old_m[k].is_timer());
        let old_entry = old_m[k].get_timer_entry();

        assert(derive_timer_map(new_m) =~= derive_timer_map(old_m).remove(k));
        assert(derive_timer_wakers(new_m) =~= derive_timer_wakers(old_m).remove(k));

        assert(derive_timer_set(new_m) =~= derive_timer_set(old_m).remove(old_entry)) by {
          reveal(ResourceSlab::timer_map_view);
          assert(derive_timer_map(old_m) =~= old(self).timer_map_view());
          assert forall |e: (InstantView, ResourceIdView, int)|
            derive_timer_set(new_m).contains(e) <==> derive_timer_set(old_m).remove(old_entry).contains(e)
          by {
            if derive_timer_set(new_m).contains(e) {
              let witness = choose |w: nat| new_m.contains_key(w) && new_m[w].is_timer() && new_m[w].get_timer_entry() == e;
              assert(witness != k);
              assert(old_m.contains_key(witness));
              assert(old_m[witness] == new_m[witness]);
              assert(derive_timer_set(old_m).contains(e));
              assert(derive_timer_map(old_m).contains_key(witness));
              assert(derive_timer_map(old_m)[witness].1 == witness);
              assert(derive_timer_map(old_m).contains_key(k));
              assert(derive_timer_map(old_m)[k].1 == k);
              assert(e.1 == witness);
              assert(old_entry.1 == k);
              assert(e.1 != old_entry.1);
              assert(e != old_entry);
            }
            if derive_timer_set(old_m).remove(old_entry).contains(e) {
              assert(derive_timer_set(old_m).contains(e));
              assert(e != old_entry);
              let witness = choose |w: nat| old_m.contains_key(w) && old_m[w].is_timer() && old_m[w].get_timer_entry() == e;
              assert(witness != k);
              assert(new_m.contains_key(witness));
              assert(new_m[witness] == old_m[witness]);
            }
          };
        };
      } else {
        assert(derive_timer_map(new_m) =~= derive_timer_map(old_m));
        assert(derive_timer_wakers(new_m) =~= derive_timer_wakers(old_m));
        assert(derive_timer_set(new_m) =~= derive_timer_set(old_m)) by {
          assert forall |e: (InstantView, ResourceIdView, int)|
            derive_timer_set(new_m).contains(e) <==> derive_timer_set(old_m).contains(e)
          by {
            if derive_timer_set(new_m).contains(e) {
              let witness = choose |w: nat| new_m.contains_key(w) && new_m[w].is_timer() && new_m[w].get_timer_entry() == e;
              assert(witness != k);
              assert(old_m.contains_key(witness));
            }
            if derive_timer_set(old_m).contains(e) {
              let witness = choose |w: nat| old_m.contains_key(w) && old_m[w].is_timer() && old_m[w].get_timer_entry() == e;
              if witness == k {
                assert(derive_timer_map(old_m).contains_key(k));
              }
              assert(witness != k);
              assert(new_m.contains_key(witness));
              assert(new_m[witness] == old_m[witness]);
            }
          };
        };
      }
    }
  }

  pub fn v_remove_io_slot(&mut self, Ghost(key): Ghost<u64>)
    requires
      old(self).slab_wf(),
      old(self).timer_set_view().finite(),
      old(self)@.contains_key(key as nat) ==> old(self)@[key as nat].is_io(),
    ensures
      final(self).slab_wf(),
      final(self)@ == old(self)@.remove(key as nat),
      final(self).read_wakers_view() == old(self).read_wakers_view().remove(key as nat),
      final(self).write_wakers_view() == old(self).write_wakers_view().remove(key as nat),
      final(self).timer_set_view() == old(self).timer_set_view(),
      final(self).timer_map_view() == old(self).timer_map_view(),
      final(self).timer_wakers_view() == old(self).timer_wakers_view(),
  {
    let ghost old_m = self@;
    let ghost k = key as nat;
    proof {
      self.inner@ = old_m.remove(k);
      reveal(ResourceSlab::timer_set_view);
      reveal(ResourceSlab::timer_map_view);
      reveal(ResourceSlab::timer_wakers_view);
      reveal(ResourceSlab::read_wakers_view);
      reveal(ResourceSlab::write_wakers_view);
      reveal(derive_timer_set);
      reveal(derive_timer_map);
      reveal(derive_timer_wakers);
      reveal(derive_read_wakers);
      reveal(derive_write_wakers);

      let new_m = self@;

      assert(derive_read_wakers(new_m) =~= derive_read_wakers(old_m).remove(k));
      assert(derive_write_wakers(new_m) =~= derive_write_wakers(old_m).remove(k));
      assert(derive_timer_map(new_m) =~= derive_timer_map(old_m));
      assert(derive_timer_wakers(new_m) =~= derive_timer_wakers(old_m));
      assert(derive_timer_set(new_m) =~= derive_timer_set(old_m)) by {
        assert forall |e: (InstantView, ResourceIdView, int)|
          derive_timer_set(new_m).contains(e) <==> derive_timer_set(old_m).contains(e)
        by {
          if derive_timer_set(new_m).contains(e) {
            let witness = choose |w: nat| new_m.contains_key(w) && new_m[w].is_timer() && new_m[w].get_timer_entry() == e;
            assert(witness != k);
            assert(old_m.contains_key(witness));
          }
          if derive_timer_set(old_m).contains(e) {
            let witness = choose |w: nat| old_m.contains_key(w) && old_m[w].is_timer() && old_m[w].get_timer_entry() == e;
            assert(witness != k);
            assert(new_m.contains_key(witness));
            assert(new_m[witness] == old_m[witness]);
          }
        };
      };
    }
  }

}

}
