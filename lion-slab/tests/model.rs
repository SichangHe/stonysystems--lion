//! The slab does the same as a map.

use lion_slab::Slab;
use std::collections::BTreeMap;

#[test]
fn a_slab_is_a_map() {
  let (mut slab, mut map) = (Slab::<u64>::new(), BTreeMap::new());
  let mut random = 1u64;
  for step in 0..if cfg!(miri) { 500 } else { 20_000 } {
    random = random.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    // Also below the first key that it got.
    let key = 1000 + (random >> 33) % 64 - if step > 100 { 50 } else { 0 };
    if random >> 63 == 0 {
      slab.insert(key, step);
      map.insert(key, step);
    } else {
      assert_eq!(slab.remove(key), map.remove(&key));
    }
    for key in 940..1070 {
      assert_eq!(slab.get(key), map.get(&key));
    }
  }
}
