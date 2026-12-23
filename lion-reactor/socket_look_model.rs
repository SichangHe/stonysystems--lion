//! Goes through every order of the single steps of `IoResource::mark_ready`, of polls and of clears of
//! one socket (authored by agents). No event may be lost, and no task may wake itself for ever.
//!
//! `rustc -O --edition 2021 socket_look_model.rs -o /tmp/model && /tmp/model`
//!
//! That takes seconds. `/tmp/model all 8` takes minutes on 8 threads and 9 GB, for more tasks and closes.
//! `Fixed` is the rule of `Seen::wake_if_event_since`. The others show what each part of it is for.
//! To be changed together with `mark_ready`, `Seen` and `Io::poll` of lion-utility.
//!
//! Steps: the reactor takes the event from epoll (all sides ready at that time); per side: count,
//! bits, lock and clone of the waker, take the list, wake each. A poll: look, ask the OS, clear, leave
//! the list, enter the list, store the waker, look again, take the list, wake each.
//! A `Try` looks, asks and clears, and never waits.
use std::collections::HashSet;
use std::hash::{BuildHasherDefault, Hasher};
use std::sync::{atomic::{AtomicUsize, Ordering::Relaxed}, Mutex};

#[derive(Clone, Copy, PartialEq, Debug)]
enum Rule { WakeIfReady, CountMoved, Fixed, NoSecondLook, OnlyTurnedReady, FixedBitsFirst }
use Rule::*;

#[derive(Clone, Copy, PartialEq, Debug)]
enum Close { Never, Read, Both, /** Closed, but the OS says `WouldBlock`: a FIFO without a writer. */ Silent }

#[derive(Clone, Copy, PartialEq, Debug)]
enum Kind { Wait(usize), Try(usize) }

#[derive(Clone, Copy, PartialEq, Eq, Hash, Default, Debug)]
struct Task { pc: u8, count: u8, bits: u8, take: u8, tries: u8, asked: bool }

#[derive(Clone, Copy, PartialEq, Eq, Hash, Default, Debug)]
struct State {
  // The OS: what each side has, whether it is closed, whether epoll has news; what may still come.
  has: [u8; 2], closed: [bool; 2], news: bool, events: u8, may_close: bool,
  // `readiness`: bit s is side s, bit 2 + s its closed bit.
  count: u8, bits: u8,
  stored: [bool; 2], list: [u8; 2], woken: u8,
  // The reactor: step, sides left, closed sides, tasks it still has to wake.
  pc: u8, sides: u8, shut: u8, take: u8,
  tasks: [Task; 3],
}

const DONE: u8 = 99;
const SLEEP: u8 = 98;
#[derive(Default)]
struct Quick(u64);
impl Hasher for Quick {
  fn finish(&self) -> u64 { self.0 ^ self.0 >> 29 }
  fn write(&mut self, bytes: &[u8]) { for &b in bytes { self.write_u8(b) } }
  fn write_u128(&mut self, n: u128) {
    for half in [n as u64, (n >> 64) as u64] {
      self.0 = (self.0.rotate_left(26) ^ half).wrapping_mul(0x9e3779b97f4a7c15);
      self.0 ^= self.0 >> 32;
    }
  }
  fn write_u8(&mut self, b: u8) { self.0 = (self.0.rotate_left(5) ^ b as u64).wrapping_mul(0x517cc1b727220a95) }
}

/// Which task does the step, if one does, and what it is.
type Label = (u8, &'static str);
const NOBODY: u8 = 9;

impl State {
  /// All of it, without loss, in one number.
  fn pack(&self) -> u128 {
    let mut n = 0u128;
    let mut put = |x: u8, max: u8| {
      assert!(x < max, "{self:?}");
      n = n * max as u128 + x as u128;
    };
    for s in 0..2 {
      put(self.has[s], 3); put(self.closed[s] as u8, 2); put(self.stored[s] as u8, 2); put(self.list[s], 8);
    }
    put(self.news as u8, 2); put(self.events, 4); put(self.may_close as u8, 2);
    put(self.count, 16); put(self.bits, 16); put(self.woken, 8);
    put(self.pc, 6); put(self.sides, 4); put(self.shut, 4); put(self.take, 8);
    for t in &self.tasks {
      put(match t.pc { DONE => 11, SLEEP => 12, pc => pc }, 13);
      put(t.count, 16); put(t.bits, 16); put(t.take, 8); put(t.tries, 3); put(t.asked as u8, 2);
    }
    n
  }
}

struct Config { rule: Rule, tasks: Vec<Kind>, events: u8, close: Close }

fn ready(bits: u8, s: usize) -> bool { bits & (0b101 << s) != 0 }

impl Config {
  fn next(&self, a: &State, out: &mut Vec<(State, Label)>) {
    let mut go = |label: &'static str, f: &dyn Fn(&mut State)| { let mut b = *a; f(&mut b); out.push((b, (NOBODY, label))); };
    if a.events > 0 {
      for (what, name) in [(1u8, "OS: more to read"), (2, "OS: more room"), (3, "OS: more to read and more room")] {
        go(name, &|b| {
          b.events -= 1; b.news = true;
          for s in 0..2 { if what >> s & 1 == 1 { b.has[s] = (b.has[s] + 1).min(2) } }
        });
      }
    }
    if a.may_close {
      go("OS: closed", &|b| {
        b.may_close = false; b.news = true; b.closed = [true, self.close == Close::Both];
        for t in &mut b.tasks { t.asked = false }
      });
    }
    // The reactor.
    let s = a.sides.trailing_zeros() as usize;
    let after_side = |b: &mut State| { b.sides &= b.sides - 1; b.pc = (b.sides != 0) as u8; };
    let count = |b: &mut State| b.count += 1;
    let bits = |b: &mut State| b.bits |= 1 << s | (b.shut >> s & 1) << (2 + s);
    let bits_first = self.rule == FixedBitsFirst;
    match a.pc {
      0 if a.news => go("reactor: epoll", &|b| {
        b.news = false;
        for s in 0..2 {
          b.sides |= ((b.has[s] > 0 || b.closed[s]) as u8) << s;
        }
        b.shut = b.closed[0] as u8 | (b.closed[1] as u8) << 1;
        b.pc = (b.sides != 0) as u8;
      }),
      1 => go(if bits_first { "reactor: bits" } else { "reactor: count" }, &|b| { if bits_first { bits(b) } else { count(b) } b.pc = 2 }),
      2 => go(if bits_first { "reactor: count" } else { "reactor: bits" }, &|b| { if bits_first { count(b) } else { bits(b) } b.pc = 3 }),
      3 => go("reactor: lock", &|b| if b.stored[s] { b.pc = 4 } else { after_side(b) }),
      4 => go("reactor: takes the list", &|b| { b.take = std::mem::take(&mut b.list[s]); b.pc = 5; if b.take == 0 { after_side(b) } }),
      5 => for i in 0..3 { if a.take >> i & 1 == 1 {
        go("reactor: wakes a task", &|b| { b.take &= !(1 << i); b.woken |= 1 << i; if b.take == 0 { after_side(b) } });
      } },
      _ => {}
    }
    for (i, kind) in self.tasks.iter().enumerate() {
      let me = 1u8 << i;
      let t = a.tasks[i];
      let (s, waits) = match *kind { Kind::Wait(s) => (s, true), Kind::Try(s) => (s, false) };
      let mut go = |label: &'static str, f: &dyn Fn(&mut State, &mut Task)| {
        let mut b = *a; let mut n = t; f(&mut b, &mut n); b.tasks[i] = n; out.push((b, (i as u8, label)));
      };
      let again = |n: &mut Task| if waits { *n = Task { asked: n.asked, ..Task::default() } } else {
        *n = Task { tries: n.tries + 1, pc: if n.tries == 1 { DONE } else { 0 }, asked: n.asked, ..Task::default() }
      };
      let sleep = |n: &mut Task| *n = Task { pc: SLEEP, asked: n.asked, ..Task::default() };
      let clear = |b: &mut State| if b.count == t.count { b.bits &= !(1 << s) };
      match t.pc {
        SLEEP => if a.woken & me != 0 { go("polls again", &|b, n| { b.woken &= !me; again(n) }) },
        0 => go("looks", &|b, n| {
          n.count = b.count; n.bits = b.bits;
          if ready(b.bits, s) { n.pc = 1 } else if waits { n.pc = 4 } else { again(n) }
        }),
        1 => {
          if a.has[s] > 0 {
            go("the OS gives one, perhaps not all", &|b, n| { b.has[s] -= 1; n.asked = true; again(n) });
            go("the OS gives all, and says so", &|b, n| { b.has[s] = 0; n.asked = true; n.pc = 2 });
          } else if a.closed[s] && self.close != Close::Silent {
            go("the OS says closed", &|_, n| { *n = Task { pc: DONE, ..Task::default() } });
          } else {
            go("the OS says WouldBlock", &|_, n| { n.asked = true; n.pc = 3 });
          }
        }
        2 => go("clears after a short one", &|b, n| { clear(b); again(n) }),
        3 => go("clears", &|b, n| { clear(b); if waits { n.pc = 4 } else { again(n) } }),
        4 => go("leaves the list", &|b, n| { b.list[s] &= !me; n.pc = 5 }),
        5 => go("enters the list", &|b, n| { b.list[s] |= me; n.pc = 6 }),
        6 => go("stores the waker", &|b, n| { b.stored[s] = true; if self.rule == NoSecondLook { sleep(n) } else { n.pc = 7 } }),
        7 => go("looks again", &|b, n| {
          let moved = b.count != n.count;
          let turned = !ready(n.bits, s);
          let wake = ready(b.bits, s) && match self.rule {
            WakeIfReady => true, CountMoved => moved, OnlyTurnedReady => turned, _ => moved || turned,
          };
          // It clones the stored waker, which is always the list, so that is no step of its own.
          if wake { n.pc = 9 } else { sleep(n) }
        }),
        9 => go("takes the list", &|b, n| { n.take = std::mem::take(&mut b.list[s]); n.pc = 10; if n.take == 0 { sleep(n) } }),
        10 => for j in 0..3 { if t.take >> j & 1 == 1 {
          go("wakes a task", &|b, n| { n.take &= !(1 << j); b.woken |= 1 << j; if n.take == 0 { sleep(n) } });
        } },
        _ => {}
      }
    }
  }

  /// At an end: a task sleeps although its side has something, or closed and it did not ask since.
  fn lost(&self, a: &State) -> bool {
    self.tasks.iter().zip(&a.tasks).any(|(kind, t)| match *kind {
      Kind::Wait(s) => t.pc == SLEEP && (a.has[s] > 0 || a.closed[s] && !(self.close == Close::Silent && t.asked)),
      Kind::Try(_) => false,
    })
  }

  /// Depth first: a step to a state on the path is a circle, thus steps without end and without news.
  fn run(&self) -> (usize, usize, usize, usize, Vec<Label>) {
    let start = State { bits: 3, events: self.events, may_close: self.close != Close::Never, ..State::default() };
    let mut seen: HashSet<u128, BuildHasherDefault<Quick>> = HashSet::default();
    let mut on_path = seen.clone();
    let (mut ends, mut lost, mut circles, mut trace) = (0, 0, 0, Vec::new());
    seen.insert(start.pack());
    on_path.insert(start.pack());
    // All steps left to try, those of the last state on the path at the end.
    let mut left = Vec::new();
    self.next(&start, &mut left);
    let mut path = vec![(start.pack(), (NOBODY, ""), 0)];
    while let Some(&(state, _, from)) = path.last() {
      if left.len() == from {
        on_path.remove(&state);
        path.pop();
        continue;
      }
      let (next, label) = left.pop().unwrap();
      let packed = next.pack();
      if !seen.insert(packed) {
        circles += on_path.contains(&packed) as usize;
        continue;
      }
      let from = left.len();
      self.next(&next, &mut left);
      if left.len() == from {
        ends += 1;
        if self.lost(&next) {
          lost += 1;
          if trace.is_empty() || path.len() < trace.len() {
            trace = path.iter().skip(1).map(|p| p.1).chain([label]).collect();
          }
        }
      }
      on_path.insert(packed);
      path.push((packed, label, from));
    }
    (seen.len(), ends, lost, circles, trace)
  }
}

fn main() {
  use Kind::*;
  let is_all = std::env::args().nth(1).is_some_and(|which| which == "all");
  let mut all = Vec::new();
  let task_sets = [vec![Wait(0)], vec![Wait(0), Wait(1)], vec![Wait(0), Wait(0)], vec![Wait(0), Try(0)], vec![Wait(0), Try(1)],
    vec![Wait(0), Wait(1), Try(0)]];
  for rule in [Fixed, CountMoved, WakeIfReady, NoSecondLook, OnlyTurnedReady, FixedBitsFirst] {
    for tasks in &task_sets {
      for close in [Close::Never, Close::Read, Close::Both, Close::Silent] {
        // The largest set only for the two rules in question.
        if tasks.len() == 3 && !matches!(rule, Fixed | CountMoved) { continue }
        let is_small = tasks.len() == 1 || tasks.len() == 2 && close == Close::Never;
        if !is_small && !is_all { continue }
        // There the close is one of the two events.
        let events = if tasks.len() == 3 && close != Close::Never { 1 } else { 2 };
        all.push(Config { rule, tasks: tasks.clone(), events, close });
      }
    }
  }
  let big = |c: &Config| (c.tasks.len() == 3, c.close != Close::Never);
  let mut order: Vec<usize> = (0..all.len()).collect();
  order.sort_by_key(|&i| big(&all[i]));
  let (at, results) = (AtomicUsize::new(0), Mutex::new(vec![None; all.len()]));
  let n: usize = std::env::args().nth(2).map_or(4, |n| n.parse().unwrap());
  std::thread::scope(|s| for _ in 0..n { s.spawn(|| while let Some(&i) = order.get(at.fetch_add(1, Relaxed)) {
    let r = all[i].run();
    results.lock().unwrap()[i] = Some(r);
  }); });
  let mut as_expected = true;
  let mut traces: Vec<(Rule, Vec<Label>)> = Vec::new();
  for (c, r) in all.iter().zip(results.into_inner().unwrap()) {
    let (states, ends, lost, circles, trace) = r.unwrap();
    println!("{:?} {:?} close {:?}: {states} states, {ends} ends, {lost} lost, {circles} circles", c.rule, c.tasks, c.close);
    as_expected &= match c.rule { Fixed => lost + circles == 0, CountMoved => lost > 0, _ => true };
    if c.rule == CountMoved && lost > 0 && traces.is_empty() { traces.push((c.rule, trace)) }
  }
  for (rule, trace) in traces {
    println!("\nOne lost event with {rule:?}:");
    for (who, what) in trace { if who == NOBODY { println!("  {what}") } else { println!("  task {who}: {what}") } }
  }
  assert!(as_expected, "`Fixed` must have no lost event and no circle, `CountMoved` a lost event");
}
