//! These tests do the two holds of a steal one by one, or let one worker steal and no other.

#[cfg(test)]
mod tests {
  use super::super::Executor;
  use crate::config::RuntimeConfig;
  use crate::handle::InnerHandle;
  use crate::types::queues::Loot;
  use crate::types::Seat;
  use crate::{new_reactor, ExecutorHandle, RuntimeBuilder, Workers};
  use std::cell::UnsafeCell;
  use std::future::{poll_fn, Future};
  use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
  use std::sync::{mpsc, Arc, Mutex};
  use std::task::{Poll, Waker};
  use vstd::prelude::Tracked;

  /// The workers of one runtime, all on this thread. None steals by itself.
  fn workers(n: usize) -> Vec<(Executor, InnerHandle)> {
    let (reactors, interrupts): (Vec<_>, Vec<_>) = (0..n).map(|_| new_reactor().unwrap()).unzip();
    let seats = Seat::for_all(interrupts, 0).unwrap();
    reactors.into_iter().zip(seats).map(|(reactor, seat)| {
      let handle = InnerHandle::new(seat.me().clone());
      (Executor::new(reactor, seat, RuntimeConfig { steal_limit: 0, ..RuntimeConfig::default() }), handle)
    }).collect()
  }

  fn tick(executor: &mut Executor) {
    let earlier = executor.wake_ctx.queue().note_log();
    executor.tick(earlier);
  }

  fn waiting(executor: &Executor) -> usize {
    let locked = executor.wake_ctx.queue().lock();
    let n = locked.len();
    locked.unlock();
    n
  }

  /// The second hold, and the poll of the first task.
  fn put_and_poll(thief: &mut Executor, loot: Tracked<Loot>) {
    let turn = thief.put_loot(loot);
    assert!(thief.next_task(Some(turn.poll()), false).is_none());
  }

  fn shut_down(workers: Vec<(Executor, InnerHandle)>) {
    for (mut executor, _) in workers { executor.shut_down(); }
  }

  /// Finds that its queue is empty, as `take_loot` asks.
  fn find_empty(executor: &mut Executor) {
    assert!(executor.next_task(None, true).is_none());
  }

  const LIMIT: usize = 128;

  /// The first hold of a steal. The thief never steals otherwise.
  fn take(thief: &mut Executor, victim: usize) -> Option<Tracked<Loot>> {
    find_empty(thief);
    thief.steal_limit = LIMIT;
    let loot = thief.take_loot(victim as u16);
    thief.steal_limit = 0;
    loot
  }

  type Seen = Arc<Mutex<Vec<usize>>>;

  fn note(seen: &Seen, i: usize) -> impl Future<Output = ()> + Send + 'static {
    let seen = seen.clone();
    async move { seen.lock().unwrap().push(i) }
  }

  #[test]
  fn takes_the_first_half_rounded_up_and_at_most_the_limit() {
    for (n, half) in [(0, 0), (1, 1), (2, 1), (5, 3), (2 * LIMIT + 7, LIMIT)] {
      let mut all = workers(2);
      let seen = Seen::default();
      for i in 0..n { drop(all[0].1.spawn(note(&seen, i))); }
      let loot = take(&mut all[1].0, 0);
      assert_eq!((all[1].0.carried.len(), waiting(&all[0].0)), (half, n - half));
      if let Some(loot) = loot {
        put_and_poll(&mut all[1].0, loot);
        assert_eq!(waiting(&all[1].0), half - 1);
        assert_eq!(*seen.lock().unwrap(), [0]);
        while waiting(&all[1].0) > 0 { tick(&mut all[1].0); }
        assert_eq!(*seen.lock().unwrap(), (0..half).collect::<Vec<_>>());
        while waiting(&all[0].0) > 0 { tick(&mut all[0].0); }
        assert_eq!(*seen.lock().unwrap(), (0..n).collect::<Vec<_>>());
      }
      shut_down(all);
    }
  }

  #[test]
  fn stolen_tasks_go_before_what_joined_meanwhile() {
    let mut all = workers(2);
    let seen = Seen::default();
    for i in 0..6 { drop(all[0].1.spawn(note(&seen, i))); }
    let loot = take(&mut all[1].0, 0).unwrap();
    for i in 10..12 { drop(all[1].1.spawn(note(&seen, i))); }
    put_and_poll(&mut all[1].0, loot);
    tick(&mut all[1].0);
    assert_eq!(*seen.lock().unwrap(), [0, 1, 2, 10, 11]);
    shut_down(all);
  }

  #[test]
  fn a_tick_steals_until_nothing_is_left() {
    let mut all = workers(2);
    let seen = Seen::default();
    for i in 0..7 { drop(all[0].1.spawn(note(&seen, i))); }
    all[1].0.steal_limit = LIMIT;
    tick(&mut all[1].0);
    assert_eq!(*seen.lock().unwrap(), (0..7).collect::<Vec<_>>());
    assert_eq!(waiting(&all[0].0), 0);
    shut_down(all);
  }

  #[test]
  fn a_worker_sees_what_it_would_steal() {
    let mut all = workers(3);
    all[1].0.steal_limit = LIMIT;
    // Its own do not count.
    drop(all[1].1.spawn(async {}));
    assert!(!all[1].0.sees_loot());
    drop(all[2].1.spawn(async {}));
    assert!(all[1].0.sees_loot() && !all[0].0.sees_loot());
    // It has no turn left to steal in this tick. So it must not sleep, which would take 100 ms.
    all[1].0.event_interval = 1;
    let start = std::time::Instant::now();
    tick(&mut all[1].0);
    assert!(cfg!(miri) || start.elapsed() < std::time::Duration::from_millis(60));
    assert_eq!((waiting(&all[1].0), waiting(&all[2].0)), (0, 1));
    tick(&mut all[1].0);
    assert_eq!(waiting(&all[2].0), 0);
    shut_down(all);
  }

  #[test]
  fn nobody_steals_from_itself_or_from_nobody() {
    for victim in [1, 2, u16::MAX] {
      let mut all = workers(2);
      let seen = Seen::default();
      drop(all[0].1.spawn(note(&seen, 0)));
      assert!(take(&mut all[1].0, victim as usize).is_none());
      assert_eq!(waiting(&all[0].0), 1);
      shut_down(all);
    }
  }

  /// A task that gives away its waker at each poll, and ends once `done`.
  fn waits(wakers: &mpsc::Sender<Waker>, done: &Arc<AtomicBool>) -> impl Future<Output = ()> + Send + 'static {
    let (wakers, done) = (wakers.clone(), done.clone());
    poll_fn(move |cx| {
      if done.load(Ordering::SeqCst) { return Poll::Ready(()); }
      let _ = wakers.send(cx.waker().clone());
      Poll::Pending
    })
  }

  /// Also with a waker from before the steals, and after the task was stolen twice.
  #[test]
  fn a_wake_finds_the_last_thief() {
    let mut all = workers(3);
    let (tx, rx) = mpsc::channel();
    let done = Arc::new(AtomicBool::new(false));
    let join = all[0].1.spawn(waits(&tx, &done)).0;
    tick(&mut all[0].0);
    let oldest = rx.recv().unwrap();
    let mut owner = 0;
    for thief in [1, 2, 0, 1] {
      oldest.wake_by_ref();
      assert_eq!((0..3).map(|i| waiting(&all[i].0)).collect::<Vec<_>>(), (0..3).map(|i| (i == owner) as usize).collect::<Vec<_>>());
      let loot = take(&mut all[thief].0, owner).unwrap();
      // Between the two holds.
      oldest.wake_by_ref();
      assert!((0..3).all(|i| waiting(&all[i].0) == 0));
      put_and_poll(&mut all[thief].0, loot);
      owner = thief;
      rx.recv().unwrap();
    }
    done.store(true, Ordering::SeqCst);
    oldest.wake();
    tick(&mut all[1].0);
    assert!(join.is_finished());
    shut_down(all);
  }

  /// The task leaves between a wake's look at its word and the lock, and once it also comes back. The wake must reach the new owner, and queue
  /// the task once. It cannot be seen when the wake has looked. If that takes longer than the pause here, the wake finds the new owner at once,
  /// and the test passes all the same.
  #[test]
  fn a_wake_that_comes_too_late_goes_to_the_new_owner() {
    for comes_back in [false, true] {
      let mut all = workers(2);
      let (tx, rx) = mpsc::channel();
      let done = Arc::new(AtomicBool::new(false));
      let join = all[0].1.spawn(waits(&tx, &done)).0;
      tick(&mut all[0].0);
      let waker = rx.recv().unwrap();
      // A thief polls the first task that it takes, and only the second can be stolen again.
      if comes_back { drop(all[0].1.spawn(async {})); }
      waker.wake_by_ref();
      if comes_back { for _ in 0..2 { drop(all[0].1.spawn(async {})); } }

      // The test has both locks until the task is where it stays. So whatever the wake saw, it comes during the poll.
      let ctxs: Vec<_> = all.iter().map(|one| one.0.me.clone()).collect();
      let mut at_0 = ctxs[0].ctx().queue().lock();
      let mut at_1 = ctxs[1].ctx().queue().lock();
      let (is_woken, woken) = mpsc::channel();
      let thread = std::thread::spawn(move || {
        waker.wake();
        is_woken.send(()).unwrap();
      });
      std::thread::sleep(std::time::Duration::from_millis(20));
      let mut buf = Vec::new();
      let loot = at_0.steal_first(&ctxs[1], LIMIT, &mut buf, Tracked::assume_new()).ok().unwrap();
      let at_thief = at_1.put_stolen(&mut buf, loot, Tracked::assume_new()).0;
      let at_first = comes_back.then(|| {
        let loot = at_1.steal_first(&ctxs[0], LIMIT, &mut buf, Tracked::assume_new()).ok().unwrap();
        at_0.put_stolen(&mut buf, loot, Tracked::assume_new()).0
      });
      at_0.unlock();
      at_1.unlock();
      // A wake that tries the old owner again and again would never return.
      woken.recv_timeout(std::time::Duration::from_secs(20)).expect("the wake does not end");
      thread.join().unwrap();

      // The wake came during this poll, so the task goes into the queue after it, once.
      assert!(all[1].0.next_task(Some(at_thief.poll()), false).is_none());
      if let Some(turn) = at_first { assert!(all[0].0.next_task(Some(turn.poll()), false).is_none()); }
      assert_eq!([waiting(&all[0].0), waiting(&all[1].0)], if comes_back { [3, 0] } else { [0, 1] });
      done.store(true, Ordering::SeqCst);
      tick(&mut all[!comes_back as usize].0);
      assert!(join.is_finished());
      shut_down(all);
    }
  }

  /// The stolen tasks are the thief's alone: the old owner ends without them, and the thief drops what it still has.
  #[test]
  fn each_worker_drops_its_own() {
    let mut all = workers(2);
    let (tx, _rx) = mpsc::channel();
    let done = Arc::new(AtomicBool::new(false));
    for _ in 0..4 { drop(all[0].1.spawn(waits(&tx, &done))); }
    let loot = take(&mut all[1].0, 0).unwrap();
    let mut victim = all.remove(0);
    victim.0.shut_down();
    // Itself, this test, and the two stolen ones.
    assert_eq!(Arc::strong_count(&done), 1 + 2);
    put_and_poll(&mut all[0].0, loot);
    all[0].0.shut_down();
    assert_eq!(Arc::strong_count(&done), 1);
  }

  struct Shared(UnsafeCell<usize>);
  unsafe impl Sync for Shared {}

  /// A wake between the two holds changes nothing, but the poll must see what was written before it. Nothing else here orders the two, so
  /// Miri reports a data race if the wake returns without the lock.
  #[test]
  fn a_wake_between_the_holds_comes_before_the_poll() {
    let mut all = workers(2);
    let (tx, rx) = mpsc::channel();
    let shared = Arc::new(Shared(UnsafeCell::new(0)));
    let read = Arc::new(AtomicUsize::new(0));
    let (in_task, to) = (shared.clone(), read.clone());
    let mut n_polls = 0;
    drop(all[0].1.spawn(poll_fn(move |cx| {
      n_polls += 1;
      if n_polls == 1 {
        tx.send(cx.waker().clone()).unwrap();
        cx.waker().wake_by_ref();
        return Poll::Pending;
      }
      to.store(unsafe { *in_task.0.get() }, Ordering::Relaxed);
      Poll::Ready(())
    })));
    all[0].0.event_interval = 1;
    tick(&mut all[0].0);
    assert_eq!(waiting(&all[0].0), 1);
    let waker = Arc::new(rx.recv().unwrap());
    let loot = take(&mut all[1].0, 0).unwrap();
    let is_woken = Arc::new(AtomicBool::new(false));
    let thread = std::thread::spawn({
      let (waker, shared, is_woken) = (waker.clone(), shared.clone(), is_woken.clone());
      move || {
        unsafe { *shared.0.get() = 7 };
        waker.wake_by_ref();
        is_woken.store(true, Ordering::Relaxed);
        // Keeps its references until the poll is over, as their counts would order the two.
        std::thread::park();
      }
    });
    while !is_woken.load(Ordering::Relaxed) { std::hint::spin_loop(); }
    put_and_poll(&mut all[1].0, loot);
    assert_eq!(read.load(Ordering::Relaxed), 7);
    thread.thread().unpark();
    thread.join().unwrap();
    shut_down(all);
  }

  /// Two workers steal from each other, while a third thread wakes tasks. All tasks end, and none is polled by two at once.
  #[test]
  fn two_thieves_and_a_waker() {
    let (n_tasks, n_yields) = if cfg!(miri) { (6, 4) } else { (300, 200) };
    let shared = Arc::new(Workers::default());
    let n_done = Arc::new(AtomicUsize::new(0));
    let (wakers, to_wake) = mpsc::channel::<Waker>();
    let mut seat_txs = Vec::new();
    let mut newcomers = Vec::new();
    let mut threads = Vec::new();
    for _ in 0..2 {
      let (tx, rx) = mpsc::channel();
      let (seat_tx, seat_rx) = mpsc::channel::<Seat>();
      let (shared, n_done) = (shared.clone(), n_done.clone());
      threads.push(std::thread::spawn(move || {
        let (starting, newcomer) = RuntimeBuilder::new().start_worker().unwrap();
        tx.send(newcomer).unwrap();
        let runtime = starting.finish(seat_rx.recv().unwrap(), shared);
        // Stays awake, so that it steals again and again.
        runtime.block_on(poll_fn(|cx| {
          if n_done.load(Ordering::SeqCst) == n_tasks { return Poll::Ready(()); }
          cx.waker().wake_by_ref();
          Poll::Pending
        }));
      }));
      newcomers.push(rx.recv().unwrap());
      seat_txs.push(seat_tx);
    }
    for (tx, seat) in seat_txs.iter().zip(shared.start(newcomers)) { tx.send(seat).unwrap(); }
    let handle = ExecutorHandle::in_turn(shared);
    let moved = Arc::new(AtomicUsize::new(0));
    let joins: Vec<_> = (0..n_tasks).map(|i| {
      let (wakers, moved, n_done) = (wakers.clone(), moved.clone(), n_done.clone());
      handle.spawn(async move {
        let mut last = std::thread::current().id();
        for k in 0..n_yields {
          let mut is_first = true;
          poll_fn(|cx| {
            if !std::mem::replace(&mut is_first, false) { return Poll::Ready(()); }
            if (i + k) % 3 == 0 { wakers.send(cx.waker().clone()).unwrap(); } else { cx.waker().wake_by_ref(); }
            Poll::Pending
          }).await;
          let now = std::thread::current().id();
          if std::mem::replace(&mut last, now) != now { moved.fetch_add(1, Ordering::Relaxed); }
        }
        n_done.fetch_add(1, Ordering::SeqCst);
      })
    }).collect();
    drop(wakers);
    for waker in to_wake { waker.wake(); }
    for thread in threads { thread.join().unwrap(); }
    assert_eq!(n_done.load(Ordering::SeqCst), n_tasks);
    assert!(joins.iter().all(|join| join.is_finished()));
    println!("{} moves between threads", moved.load(Ordering::Relaxed));
    if !cfg!(miri) { assert!(moved.load(Ordering::Relaxed) > 0, "nothing was stolen"); }
  }
}
