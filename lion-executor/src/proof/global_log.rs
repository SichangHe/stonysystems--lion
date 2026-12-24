use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use crate::types::global_queue::{by_others, looked, sent_own};
use lion_executor_spec::events::Joined;
#[allow(unused_imports)]
use lion_executor_spec::global_log::*;

verus! {

proof fn after_push(g: GlobalLog, e: GlobalEvent)
  requires
    first_in_first_out(g),
    match e {
      GlobalEvent::Waking(_) | GlobalEvent::Joined(_) => true,
      GlobalEvent::Taken(entry) => global_queue(g).len() > 0 && global_queue(g)[0] == entry,
      GlobalEvent::FoundEmpty => global_queue(g).len() == 0,
    },
  ensures
    first_in_first_out(g.push(e)),
    looks_in_global_log(g.push(e)) == match e {
      GlobalEvent::Waking(_) | GlobalEvent::Joined(_) => looks_in_global_log(g),
      GlobalEvent::Taken(entry) => looks_in_global_log(g).push(Some(entry)),
      GlobalEvent::FoundEmpty => looks_in_global_log(g).push(None),
    },
{
  let g2 = g.push(e);
  assert(g2.drop_last() =~= g);
  assert forall |i: int| #![trigger g2[i]] 0 <= i < g2.len() implies match g2[i] {
    GlobalEvent::Waking(_) | GlobalEvent::Joined(_) => true,
    GlobalEvent::Taken(entry) => global_queue_at(g2, i).len() > 0 && global_queue_at(g2, i)[0] == entry,
    GlobalEvent::FoundEmpty => global_queue_at(g2, i).len() == 0,
  } by {
    global_queue_prefix(g, g2, i);
    if i < g.len() { assert(g2[i] == g[i]); }
  }
}

proof fn after_others(g: GlobalLog, others: GlobalLog)
  requires
    first_in_first_out(g),
    by_others(others),
  ensures
    first_in_first_out(g + others),
    looks_in_global_log(g + others) == looks_in_global_log(g),
  decreases others.len(),
{
  hide(first_in_first_out);
  hide(looks_in_global_log);
  if others.len() == 0 {
    assert(g + others =~= g);
  } else {
    let mid = g + others.drop_last();
    assert(mid.push(others.last()) =~= g + others);
    after_others(g, others.drop_last());
    after_push(mid, others.last());
  }
}

/// One look adds what it found to the list of looks, and the log stays first in, first out.
pub proof fn look_is_logged(before: GlobalLog, after: GlobalLog, found: Option<Joined>)
  requires
    looked(before, after, found),
    first_in_first_out(before),
  ensures
    first_in_first_out(after),
    looks_in_global_log(after) == looks_in_global_log(before).push(found),
{
  let others = choose |others: GlobalLog| {
    let mid = before + others;
    let queue = global_queue(mid);
    #[trigger] by_others(others) && match found {
      Some(entry) => queue.len() > 0 && queue[0] == entry && after == mid.push(GlobalEvent::Taken(entry)),
      None => queue.len() == 0 && after == mid.push(GlobalEvent::FoundEmpty),
    }
  };
  after_others(before, others);
  let mid = before + others;
  after_push(mid, match found {
    Some(entry) => GlobalEvent::Taken(entry),
    None => GlobalEvent::FoundEmpty,
  });
}

/// Other threads only add entries, so each is there as often as before, or more often.
proof fn others_add(g: GlobalLog, others: GlobalLog)
  requires
    by_others(others),
  ensures
    forall |x: Joined| global_queue(g).to_multiset().count(x)
      <= #[trigger] global_queue(g + others).to_multiset().count(x),
  decreases others.len(),
{
  if others.len() == 0 {
    assert(g + others =~= g);
  } else {
    let mid = g + others.drop_last();
    others_add(g, others.drop_last());
    assert(mid.push(others.last()) =~= g + others);
    queue_after_push(mid, others.last());
  }
}

proof fn queue_after_push(g: GlobalLog, e: GlobalEvent)
  ensures
    global_queue(g.push(e)) == match e {
      GlobalEvent::Joined(entry) => global_queue(g).push(entry),
      GlobalEvent::Taken(_) => global_queue(g).drop_first(),
      GlobalEvent::Waking(_) | GlobalEvent::FoundEmpty => global_queue(g),
    },
    e matches GlobalEvent::Joined(entry) ==> forall |x: Joined| #[trigger] global_queue(g.push(e)).to_multiset().count(x)
      == global_queue(g).to_multiset().count(x) + if x == entry { 1nat } else { 0 },
{
  let g2 = g.push(e);
  assert(g2.take(g.len() as int) =~= g);
  global_queue_prefix(g, g2, g.len() as int);
  broadcast use vstd::seq_lib::group_to_multiset_ensures;
}

/// A look takes one entry out, and no other.
pub proof fn look_keeps_others(before: GlobalLog, after: GlobalLog, found: Option<Joined>, x: Joined)
  requires
    looked(before, after, found),
  ensures
    global_queue(after).to_multiset().count(x) + if found == Some(x) { 1nat } else { 0 }
      >= global_queue(before).to_multiset().count(x),
{
  let others = choose |others: GlobalLog| {
    let mid = before + others;
    let queue = global_queue(mid);
    #[trigger] by_others(others) && match found {
      Some(entry) => queue.len() > 0 && queue[0] == entry && after == mid.push(GlobalEvent::Taken(entry)),
      None => queue.len() == 0 && after == mid.push(GlobalEvent::FoundEmpty),
    }
  };
  others_add(before, others);
  let mid = before + others;
  let q = global_queue(mid);
  match found {
    Some(entry) => {
      queue_after_push(mid, GlobalEvent::Taken(entry));
      assert(q =~= seq![entry] + q.drop_first());
      assert(global_queue(after) == q.drop_first());
      assert(global_queue(before).to_multiset().count(x) <= q.to_multiset().count(x));
      vstd::seq_lib::lemma_multiset_commutative(seq![entry], q.drop_first());
      assert(q.to_multiset().count(x) == seq![entry].to_multiset().count(x) + q.drop_first().to_multiset().count(x));
      broadcast use vstd::seq_lib::group_to_multiset_ensures;
      assert(seq![entry] =~= Seq::<Joined>::empty().push(entry));
      assert(seq![entry].to_multiset().count(x) == if x == entry { 1nat } else { 0 });
    },
    None => { queue_after_push(mid, GlobalEvent::FoundEmpty); },
  }
}

/// The worker's own entry changes no look, and is in the queue.
pub proof fn own_is_logged(before: GlobalLog, after: GlobalLog, entry: Joined)
  requires
    sent_own(before, after, entry),
    first_in_first_out(before),
  ensures
    first_in_first_out(after),
    looks_in_global_log(after) == looks_in_global_log(before),
    forall |x: Joined| #[trigger] global_queue(after).to_multiset().count(x)
      >= global_queue(before).to_multiset().count(x) + if x == entry { 1nat } else { 0 },
{
  let others = choose |others: GlobalLog| #[trigger] by_others(others)
    && after == (before + others).push(GlobalEvent::Joined(entry));
  let mid = before + others;
  after_others(before, others);
  after_push(mid, GlobalEvent::Joined(entry));
  others_add(before, others);
  queue_after_push(mid, GlobalEvent::Joined(entry));
}

}
