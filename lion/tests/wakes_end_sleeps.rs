//! Each worker must have its own interrupt, which ends its sleep. No proof shows that.

use lion::runtime::MultiRuntime;
use lion::RuntimeBuilder;
use std::future::{poll_fn, Future};
use std::sync::{mpsc, Arc, Barrier, Mutex};
use std::task::{Poll, Waker};
use std::thread::{self, ThreadId};
use std::time::{Duration, Instant};

/// Tasks given before a worker's first sleep, and wakes of each worker while it sleeps: none waits for the 100 ms.
#[test]
fn nobody_waits_for_the_end_of_a_sleep() {
  let rounds = if cfg!(miri) { 2 } else { 20 };
  let mut worst = [Duration::ZERO; 2];
  for round in 0..rounds {
    let runtime = MultiRuntime::new(4).unwrap();
    let (tx, rx) = mpsc::channel();
    for late in [0, 1] {
      if late == 1 { std::thread::sleep(Duration::from_millis(if round == 0 { 5 } else { 1 })); }
      for _ in 0..4 {
        let (tx, start) = (tx.clone(), Instant::now());
        drop(runtime.handle().spawn(async move { tx.send(start.elapsed()).unwrap() }));
        worst[late] = worst[late].max(rx.recv().unwrap());
      }
    }
  }
  println!("worst: before the first sleep {:?}, asleep {:?}", worst[0], worst[1]);
  if !cfg!(miri) { assert!(worst.iter().all(|&worst| worst < Duration::from_millis(60)), "{worst:?}"); }
}

/// Tasks that come to a busy worker wake others, one after the other, until each task has a worker of its own.
#[test]
fn sleepers_come_for_the_tasks_of_a_busy_worker() {
  const N: usize = 4;
  let rounds = if cfg!(miri) { 2 } else { 30 };
  let runtime = MultiRuntime::with_workers(N, RuntimeBuilder::new().wake_limit(0)).unwrap();
  let mut worst = Duration::ZERO;
  for _ in 0..rounds {
    // Let all fall asleep.
    std::thread::sleep(Duration::from_millis(3));
    let start = Instant::now();
    runtime.block_on(runtime.handle().spawn(async {
      let all = Arc::new(Barrier::new(N));
      for _ in 1..N {
        let all = all.clone();
        drop(lion::spawn(async move { all.wait(); }));
      }
      // This worker stands still until all others have a task.
      all.wait();
    })).unwrap();
    worst = worst.max(start.elapsed());
  }
  println!("worst: {worst:?}");
  if !cfg!(miri) { assert!(worst < Duration::from_millis(60), "{worst:?}"); }
}

/// A task waits here until it is open.
#[derive(Default)]
struct Gate(Mutex<(bool, Option<(ThreadId, Waker)>)>);

impl Gate {
  fn wait(self: Arc<Self>) -> impl Future<Output = ()> + Send + 'static {
    poll_fn(move |cx| {
      let mut gate = self.0.lock().unwrap();
      if gate.0 { return Poll::Ready(()); }
      gate.1 = Some((thread::current().id(), cx.waker().clone()));
      Poll::Pending
    })
  }

  /// At which worker the task waits.
  fn place(&self) -> ThreadId {
    loop {
      if let Some((place, _)) = &self.0.lock().unwrap().1 { return *place; }
      thread::yield_now();
    }
  }

  fn open(&self) {
    let waiting = {
      let mut gate = self.0.lock().unwrap();
      gate.0 = true;
      gate.1.take()
    };
    if let Some((_, waker)) = waiting { waker.wake(); }
  }
}

fn check(times: &[Duration]) {
  check_most(times, 0);
}

fn check_most(times: &[Duration], may_be_late: usize) {
  let worst = times.iter().max().unwrap();
  let n_late = times.iter().filter(|time| **time >= Duration::from_millis(60)).count();
  println!("{n_late} of {} rounds late, worst: {worst:?}", times.len());
  if !cfg!(miri) { assert!(n_late <= may_be_late, "{n_late} late, worst: {worst:?}"); }
}

/// Two tasks of one worker are woken while all sleep. The worker takes one, and another worker must come for the second.
#[test]
fn two_wakes_of_one_sleeper_wake_two() {
  const N: usize = 3;
  let runtime = MultiRuntime::with_workers(N, RuntimeBuilder::new().wake_limit(0)).unwrap();
  let times: Vec<_> = (0..if cfg!(miri) { 2 } else { 50 }).map(|_| {
    let gates: Vec<_> = (0..=N).map(|_| Arc::new(Gate::default())).collect();
    let both = Arc::new(Barrier::new(3));
    let pair = Arc::new(Mutex::new([usize::MAX; 2]));
    let tasks: Vec<_> = gates.iter().cloned().enumerate().map(|(i, gate)| {
      let (both, pair) = (both.clone(), pair.clone());
      runtime.handle().spawn(async move {
        gate.wait().await;
        let is_one = pair.lock().unwrap().contains(&i);
        if is_one { both.wait(); }
      })
    }).collect();
    let places: Vec<_> = gates.iter().map(|gate| gate.place()).collect();
    // One task more than workers.
    let (a, b) = (0..=N).flat_map(|b| (0..b).map(move |a| (a, b))).find(|&(a, b)| places[a] == places[b]).unwrap();
    *pair.lock().unwrap() = [a, b];
    // Let all fall asleep.
    thread::sleep(Duration::from_millis(3));
    let start = Instant::now();
    gates[a].open();
    gates[b].open();
    both.wait();
    let time = start.elapsed();
    for gate in &gates { gate.open(); }
    runtime.block_on(async { for task in tasks { task.await.unwrap(); } });
    time
  }).collect();
  check(&times);
}

/// A task wakes one of a sleeping worker, spawns another, and keeps its own worker busy until both run.
#[test]
fn a_wake_and_a_spawn_by_a_busy_worker_wake_two() {
  let runtime = MultiRuntime::with_workers(3, RuntimeBuilder::new().wake_limit(0)).unwrap();
  let times: Vec<_> = (0..if cfg!(miri) { 2 } else { 50 }).map(|_| {
    let (gate, all) = (Arc::new(Gate::default()), Arc::new(Barrier::new(3)));
    let (g, a) = (gate.clone(), all.clone());
    let other = runtime.handle().spawn(async move { g.wait().await; a.wait(); });
    gate.place();
    // Let all fall asleep.
    thread::sleep(Duration::from_millis(3));
    let time = runtime.block_on(runtime.handle().spawn(async move {
      let start = Instant::now();
      gate.open();
      let a = all.clone();
      drop(lion::spawn(async move { a.wait(); }));
      all.wait();
      start.elapsed()
    })).unwrap();
    runtime.block_on(other).unwrap();
    time
  }).collect();
  check(&times);
}

/// `n` tasks that wait at the same worker, of a runtime of three.
fn at_one_worker(runtime: &MultiRuntime, n: usize, run: impl Fn(usize) + Clone + Send + 'static) -> (Vec<Arc<Gate>>, impl FnOnce() + '_) {
  let gates: Vec<_> = (0..=3 * (n - 1)).map(|_| Arc::new(Gate::default())).collect();
  let numbers = Arc::new(Mutex::new(vec![n; gates.len()]));
  let tasks: Vec<_> = gates.iter().cloned().enumerate().map(|(i, gate)| {
    let (numbers, run) = (numbers.clone(), run.clone());
    runtime.handle().spawn(async move {
      gate.wait().await;
      let number = numbers.lock().unwrap()[i];
      if number < n { run(number); }
    })
  }).collect();
  let places: Vec<_> = gates.iter().map(|gate| gate.place()).collect();
  let place = places.iter().find(|place| places.iter().filter(|other| other == place).count() >= n).unwrap();
  let chosen: Vec<_> = (0..gates.len()).filter(|&i| places[i] == *place).take(n).collect();
  for (number, &i) in chosen.iter().enumerate() { numbers.lock().unwrap()[i] = number; }
  let ours = chosen.iter().map(|&i| gates[i].clone()).collect();
  // Let all fall asleep.
  thread::sleep(Duration::from_millis(3));
  let block_on = |tasks: Vec<lion::JoinHandle<()>>| runtime.block_on(async { for task in tasks { task.await.unwrap(); } });
  (ours, move || {
    for gate in &gates { gate.open(); }
    block_on(tasks);
  })
}

/// With limit 1: a task wakes one that waits at its own worker, and nobody is told. Then another task joins, in one of these ways. As the first poll goes on
/// until both run, two workers must come.
#[test]
fn an_own_wake_that_tells_nobody_is_made_up_for() {
  let runtime = MultiRuntime::with_workers(3, RuntimeBuilder::new().wake_limit(1)).unwrap();
  for way in ["wake, spawn", "spawn, wake", "wake, wake", "wake, then a wake from outside"] {
    let times: Vec<_> = (0..if cfg!(miri) { 1 } else { 30 }).map(|_| {
      // This thread, too.
      let all = Arc::new(Barrier::new(4));
      let (tx, rx) = mpsc::channel();
      let ours = Arc::new(Mutex::new(Vec::<Arc<Gate>>::new()));
      let (a, o) = (all.clone(), ours.clone());
      let (gates, end) = at_one_worker(&runtime, 3, move |number| {
        if number == 0 {
          let spawn = || { let all = a.clone(); drop(lion::spawn(async move { all.wait(); })) };
          let gates = o.lock().unwrap().clone();
          match way {
            "wake, spawn" => { gates[1].open(); spawn(); },
            "spawn, wake" => { spawn(); gates[1].open(); },
            "wake, wake" => { gates[1].open(); gates[2].open(); },
            _ => { gates[1].open(); tx.send(()).unwrap(); },
          }
        }
        // The third gate opens only at the end, if this way does not need it.
        if number < 2 || matches!(way, "wake, wake" | "wake, then a wake from outside") { a.wait(); }
      });
      *ours.lock().unwrap() = gates.clone();
      let start = Instant::now();
      gates[0].open();
      if way.ends_with("outside") {
        rx.recv().unwrap();
        gates[2].open();
      }
      all.wait();
      let time = start.elapsed();
      end();
      time
    }).collect();
    print!("{way}: ");
    // With the right code, 0 of 9,000 rounds were late. One is allowed for a case found by reading, not seen: a worker that is awake takes the first task
    // just before the second comes. Then only one waits, as this limit allows.
    check_most(&times, if way.ends_with("outside") { 1 } else { 0 });
  }
}

/// The price of a limit: a task wakes another one of its worker, and its poll goes on. The other one waits until a worker looks by itself, but not
/// for the end of the poll.
#[test]
fn a_task_beside_a_long_poll_does_not_wait_for_its_end() {
  for builder in [1, 128].map(|n| RuntimeBuilder::new().wake_limit(n)) {
    let runtime = MultiRuntime::with_workers(3, builder).unwrap();
    let ours = Arc::new(Mutex::new(Vec::<Arc<Gate>>::new()));
    let (tx, rx) = mpsc::channel();
    let (done, waited) = mpsc::channel();
    let (o, rx) = (ours.clone(), Arc::new(Mutex::new(rx)));
    let (gates, end) = at_one_worker(&runtime, 2, move |number| {
      if number == 1 { return tx.send(()).unwrap(); }
      let start = Instant::now();
      let other = o.lock().unwrap()[1].clone();
      other.open();
      rx.lock().unwrap().recv_timeout(Duration::from_secs(20)).expect("waits for the end of the poll");
      done.send(start.elapsed()).unwrap();
    });
    *ours.lock().unwrap() = gates.clone();
    gates[0].open();
    println!("waited {:?}", waited.recv().unwrap());
    end();
  }
}
