//! Alone in its file, so in its process, as it counts the threads there.

#[cfg_attr(miri, ignore = "Miri: its threads are none of the OS")]
#[lion::test(flavor = "multi_thread", worker_threads = 5)]
async fn a_test_may_use_several_threads() {
  // Besides the runtime's five and the caller, the test harness may have one.
  let n_threads = std::fs::read_dir("/proc/self/task").unwrap().count();
  assert!((6..=7).contains(&n_threads), "{n_threads}");
}
