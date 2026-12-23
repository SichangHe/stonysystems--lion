//! The memory of one task: a header, then its future, in one allocation. Verified, on top of
//! vstd's raw memory and the leaves in `task_raw`.
//!
//! Only `FutureOps for Ops<F>` knows the type of a future. The header points to it, and
//! `FuturePerm::fits` says that it is the right one.

use std::future::Future;
use std::marker::PhantomData;
use std::mem::{align_of, size_of};
use std::sync::Arc;
use std::task::Context;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_mod_multiples_basic};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::is_pow2;
use vstd::atomic::{PAtomicPtr, PAtomicU8, PAtomicUsize};
use vstd::cell::pcell::PCell;
use vstd::layout::layout_for_type_is_valid;
#[cfg(verus_keep_ghost)]
use vstd::layout::valid_layout;
use vstd::prelude::*;
use vstd::raw_ptr::{self, ptr_mut_read, ptr_mut_write, PointsToRaw};
#[cfg(verus_keep_ghost)]
use vstd::raw_ptr::{ptr_mut_from_data, PtrData};
use vstd::tokens::InstanceId;
use super::task::TaskRef;
use super::task_raw::*;
use super::task_state::{HeaderPerm, TaskSm};
use super::waker::{TaskContext, WakeQueue};
use super::{PollResult, WakeCtx};

verus! {

/// What the executor does with a future whose type it does not know. `base` is the address of
/// the header.
pub trait FutureOps: Sync {
  spec fn future_type(&self) -> FutureType;

  spec fn header_size(&self) -> nat;

  /// Polls the future in place. A panicking poll counts as finished.
  fn poll(&self, base: *mut u8, future: Tracked<&mut FuturePerm>, cx: &mut Context<'_>)
    -> (r: (PollResult<()>, Option<PanicPayload>))
    requires
      old(future@).is_at(base, self.future_type()),
      old(future@).pollable(),
    ensures
      final(future@).is_at(base, self.future_type()),
      r.0 == PollResult::<()>::Ready(()) && final(future@).finished()
        || r.0 == PollResult::<()>::Pending && final(future@).pollable(),
  ;

  /// Drops the future in place. Returns the panic if its destructor panicked.
  fn drop_future(&self, base: *mut u8, future: Tracked<&mut FuturePerm>) -> (r: Option<PanicPayload>)
    requires
      old(future@).is_at(base, self.future_type()),
      !old(future@).dropped(),
    ensures
      final(future@).is_at(base, self.future_type()),
      final(future@).dropped(),
  ;

  /// Frees the whole allocation.
  fn deallocate(&self, base: *mut u8, header: Tracked<PointsToRaw>, future: Tracked<FuturePerm>)
    requires
      future@.is_at(base, self.future_type()),
      future@.dropped(),
      header@.is_range(base@.addr as int, self.header_size() as int),
      header@.provenance() == base@.provenance,
  ;
}

/// Holds no `F`, so it is `Sync` even if `F` is not, like a pointer.
struct Ops<F>(PhantomData<PAtomicPtr<F>>);

/// Where the future starts, counted from the header.
pub open spec fn future_offset<F>() -> nat {
  let (h, a) = (vstd::layout::size_of::<TaskHeader>(), vstd::layout::align_of::<F>());
  if h % a == 0 { h } else { (h + a - h % a) as nat }
}

pub open spec fn future_ptr<F>(base: *mut u8) -> *mut F {
  ptr_mut_from_data(PtrData {
    addr: (base@.addr + future_offset::<F>()) as usize,
    provenance: base@.provenance,
    metadata: (),
  })
}

impl<F> FutureMemory<F> {
  /// The future is in its place, and `rest` and `dealloc` are for all but it and the header.
  pub open spec fn wf(self) -> bool {
    let start = self.base@.addr as int;
    let future = start + future_offset::<F>();
    let size = (future_offset::<F>() + vstd::layout::size_of::<F>()) as int;
    &&& future <= usize::MAX
    &&& self.future.ptr() == future_ptr::<F>(self.base)
    &&& self.rest.provenance() == self.base@.provenance
    &&& self.rest.dom() == Set::range(start, start + size)
          .difference(Set::range(start, start + vstd::layout::size_of::<TaskHeader>()))
          .difference(Set::range(future, start + size))
    &&& self.dealloc.addr() == start
    &&& self.dealloc.provenance() == self.base@.provenance
    &&& self.dealloc.size() == size
    &&& self.dealloc.align() == cell_align::<F>()
  }
}

pub open spec fn cell_align<F>() -> nat {
  let (h, a) = (vstd::layout::align_of::<TaskHeader>(), vstd::layout::align_of::<F>());
  if h > a { h } else { a }
}

proof fn lemma_pow2_divides(a: int, b: int)
  requires
    is_pow2(a),
    is_pow2(b),
    a <= b,
  ensures
    b % a == 0,
  decreases a,
{
  reveal(is_pow2);
  if a > 1 {
    lemma_pow2_divides(a / 2, b / 2);
    let (c, k) = (a / 2, (b / 2) / (a / 2));
    lemma_fundamental_div_mod(b / 2, c);
    assert(b == a * k) by (nonlinear_arith)
      requires a == 2 * c, b / 2 == c * k, b % 2 == 0;
    lemma_mod_multiples_basic(k, a);
    assert(a * k == k * a) by (nonlinear_arith);
  }
}

/// An address that is aligned for the whole is aligned for the parts.
proof fn lemma_aligned(p: int, align: int, a: int)
  requires
    p % align == 0,
    is_pow2(align),
    is_pow2(a),
    0 < a <= align,
  ensures
    p % a == 0,
{
  lemma_pow2_divides(a, align);
  let (j, k) = (p / align, align / a);
  lemma_fundamental_div_mod(p, align);
  lemma_fundamental_div_mod(align, a);
  assert(p == (k * j) * a) by (nonlinear_arith) requires p == align * j, align == a * k;
  lemma_mod_multiples_basic(k * j, a);
}

/// The future's offset, and the size and alignment of the allocation. All constant.
#[inline(always)]
fn cell_layout<F>() -> (r: (usize, usize, usize))
  ensures
    r.0 == future_offset::<F>(),
    r.0 >= vstd::layout::size_of::<TaskHeader>(),
    r.0 % align_of::<F>() == 0,
    r.1 == r.0 + vstd::layout::size_of::<F>(),
    vstd::layout::size_of::<TaskHeader>() > 0,
    r.2 == cell_align::<F>(),
    valid_layout(r.1, r.2),
{
  layout_for_type_is_valid::<F>();
  layout_for_type_is_valid::<TaskHeader>();
  let (h, header_align) = (size_of::<TaskHeader>(), align_of::<TaskHeader>());
  let (f, a) = (size_of::<F>(), align_of::<F>());
  let max = isize::MAX as usize / 4;
  if h == 0 || h > max || header_align > max || f > max || a > max {
    std::process::abort();
  }
  let rem = h % a;
  let offset = if rem == 0 { h } else { h + (a - rem) };
  proof {
    if rem != 0 {
      let k = h as int / a as int;
      lemma_fundamental_div_mod(h as int, a as int);
      assert(offset == (k + 1) * a) by (nonlinear_arith)
        requires h == a * k + rem, offset == h + a - rem;
      lemma_mod_multiples_basic(k + 1, a as int);
    }
  }
  (offset, offset + f, if header_align > a { header_align } else { a })
}

#[inline(always)]
fn future_at<F>(base: *mut u8) -> (r: *mut F)
  requires base@.addr + future_offset::<F>() <= usize::MAX,
  ensures r == future_ptr::<F>(base),
{
  let (offset, _, _) = cell_layout::<F>();
  base.with_addr(base.addr() + offset) as *mut F
}

impl<F: Future<Output = ()> + Send + 'static> FutureOps for Ops<F> {
  open spec fn future_type(&self) -> FutureType {
    future_type::<F>()
  }

  open spec fn header_size(&self) -> nat {
    vstd::layout::size_of::<TaskHeader>()
  }

  fn poll(&self, base: *mut u8, Tracked(future): Tracked<&mut FuturePerm>, cx: &mut Context<'_>)
    -> (r: (PollResult<()>, Option<PanicPayload>))
  {
    let tracked memory = future.typed::<F>();
    let r = poll_in_place(future_at::<F>(base), Tracked(&mut memory.future), cx);
    proof {
      memory.returned = r.0 is Ready;
      if let PollResult::Ready(unit) = r.0 { assert(unit == ()); }
    }
    r
  }

  fn drop_future(&self, base: *mut u8, Tracked(future): Tracked<&mut FuturePerm>) -> (r: Option<PanicPayload>) {
    let tracked memory = future.typed::<F>();
    drop_in_place(future_at::<F>(base), Tracked(&mut memory.future))
  }

  fn deallocate(&self, base: *mut u8, Tracked(header): Tracked<PointsToRaw>, Tracked(future): Tracked<FuturePerm>) {
    let (_, size, align) = cell_layout::<F>();
    let tracked FutureMemory { base: _, future, rest, dealloc, returned: _ } = future.into_typed::<F>();
    let tracked all = header.join(rest).join(future.unpin().into_raw());
    assert(all.dom() =~= Set::range(base@.addr as int, base@.addr + size as int));
    raw_ptr::deallocate(base, size, align, Tracked(all), Tracked(dealloc));
  }
}

/// Allocates header and future together.
pub fn allocate<F: Future<Output = ()> + Send + 'static>(
  future: F,
  ctx: Arc<WakeCtx>,
  n_refs: PAtomicUsize,
  state: PAtomicU8,
  again: PCell<Option<WakeQueue>>,
  live_idx: PCell<usize>,
  sm_id: Ghost<InstanceId>,
) -> (r: (*mut TaskHeader, Tracked<HeaderPerm>, Tracked<FuturePerm>))
  ensures
    r.1@.ptr() == r.0,
    r.1@.is_init(),
    r.1@.value().n_refs == n_refs,
    r.1@.value().ctx == ctx,
    r.1@.value().state == state,
    r.1@.value().again == again,
    r.1@.value().live_idx == live_idx,
    r.1@.value().sm_id == sm_id,
    r.2@.fits(r.1@),
    r.2@.pollable(),
{
  let (offset, size, align) = cell_layout::<F>();
  let (base, Tracked(raw), Tracked(dealloc)) = raw_ptr::allocate(size, align);
  // Never so: no allocation ends at the last address. Constant unless the future has no size.
  if size == offset && base.addr() > usize::MAX - offset {
    std::process::abort();
  }
  let ghost (start, h) = (base@.addr as int, vstd::layout::size_of::<TaskHeader>() as int);
  proof {
    broadcast use {vstd::layout::align_properties, vstd::layout::align_nonzero};
    let a = vstd::layout::align_of::<F>() as int;
    lemma_aligned(start, align as int, a);
    lemma_aligned(start, align as int, vstd::layout::align_of::<TaskHeader>() as int);
    assert((start + offset) % a == 0) by (nonlinear_arith)
      requires start % a == 0, offset as int % a == 0, a > 0;
  }
  let tracked (header_raw, rest) = raw.split(Set::range(start, start + h));
  let tracked mut header = header_raw.into_typed::<TaskHeader>(base@.addr);
  proof { header.is_nonnull(); }
  let tracked (future_raw, rest) = rest.split(Set::range(start + offset, start + size));
  let tracked mut perm = future_raw.into_typed::<F>((base@.addr + offset) as usize);
  let ptr = base as *mut TaskHeader;
  let ops: &'static dyn FutureOps = &Ops::<F>(PhantomData);
  ptr_mut_write(ptr, Tracked(&mut header), TaskHeader { n_refs, ops, ctx, state, again, live_idx, sm_id });
  ptr_mut_write(future_at::<F>(base), Tracked(&mut perm), future);
  let tracked memory = FutureMemory { base, future: Pinned::new(perm), rest, dealloc, returned: false };
  (ptr, Tracked(header), Tracked(FuturePerm::erase(memory)))
}

/// Frees header and future together.
pub fn deallocate(ptr: *mut TaskHeader, Tracked(header): Tracked<HeaderPerm>, future: Tracked<FuturePerm>)
  requires
    header.ptr() == ptr,
    header.is_init(),
    future@.fits(header),
    future@.dropped(),
{
  let tracked mut header = header;
  let value = ptr_mut_read(ptr, Tracked(&mut header));
  value.ops.deallocate(ptr as *mut u8, Tracked(header.into_raw()), future);
}

/// Shows that a task's future was polled during the task's turn number `turn()`. Only
/// `poll_future` makes one.
pub tracked struct Polled {
  ghost sm_id: InstanceId,
  ghost turn: nat,
}

impl Polled {
  pub closed spec fn sm_id(self) -> InstanceId {
    self.sm_id
  }

  pub closed spec fn turn(self) -> nat {
    self.turn
  }
}

/// Polls a task's future. Wakes and yields during the poll arrive through `task`'s own waker
/// and thread-local storage.
#[inline(always)]
pub fn poll_future(task: &TaskRef, future: Tracked<&mut FuturePerm>, turn: Tracked<&TaskSm::turn>)
  -> (r: (PollResult<()>, Option<PanicPayload>, Tracked<Polled>))
  requires
    old(future@).is_at(task.ptr() as *mut u8, task.ops().future_type()),
    old(future@).pollable(),
    turn@.instance_id() == task.sm_id(),
  ensures
    final(future@).is_at(task.ptr() as *mut u8, task.ops().future_type()),
    r.0 == PollResult::<()>::Ready(()) && final(future@).finished()
      || r.0 == PollResult::<()>::Pending && final(future@).pollable(),
    r.2@.sm_id() == task.sm_id(),
    r.2@.turn() == turn@.value(),
{
  let current = TaskContext::enter(task);
  let (result, panic) = task.header().ops.poll(task.raw() as *mut u8, future, &mut current.context());
  (result, panic, Tracked(Polled { sm_id: task.sm_id(), turn: turn@.value() }))
}

}
