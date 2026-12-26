//! Made-up programs that explain, and never decide. 8 workers. Prints one JSON line.
//! usage: made_up wait BUSY_US SECS | memory KB TASKS SECS | pair PAIRS SECS
//! wait: a task wakes another, then computes for BUSY_US without a pause. How long until the woken one runs?
//! memory: 32 messages go around among TASKS tasks at random; who gets one reads and writes its own KB of memory, then sends it on.
//! sockets CONNECTIONS BUSY_US SECS: tasks that answer one byte on a connection each. In turn, one of them computes for BUSY_US without a pause; how long do
//!   the others take to answer? At most one worker of the 8 is busy, so another one is always free. The client is one thread per connection, which asks every 2 ms.
//! pair: in each pair, two tasks take turns, as a web request and its database connection do.
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering::Relaxed};
use std::{sync::Arc, time::{Duration, Instant}};
use tokio::sync::mpsc::{channel, Receiver, Sender};

static STOP: AtomicBool = AtomicBool::new(false);
static STEPS: AtomicU64 = AtomicU64::new(0);
static MOVED: AtomicU64 = AtomicU64::new(0); // steps on another thread than the step before of the same task

fn busy(us: u64) { let t = Instant::now(); while t.elapsed() < Duration::from_micros(us) { std::hint::spin_loop(); } }
fn thread() -> u64 { thread_local!(static X: u8 = const { 0 }); X.with(|x| x as *const u8 as u64) }
fn step(last: &mut u64) {
    STEPS.fetch_add(1, Relaxed);
    let now = thread();
    if *last != now && *last != 0 { MOVED.fetch_add(1, Relaxed); }
    *last = now;
}
fn q(v: &[u64], p: f64) -> f64 { if v.is_empty() { 0.0 } else { v[((v.len() as f64 * p) as usize).min(v.len() - 1)] as f64 / 1000.0 } }

async fn run(a: Vec<String>) -> Vec<u64> {
    let n = |i: usize| a[i].parse::<u64>().unwrap();
    let secs = n(a.len() - 1);
    std::thread::spawn(move || { std::thread::sleep(Duration::from_secs(secs)); STOP.store(true, Relaxed); });
    let mut waits = vec![];
    match a[1].as_str() {
        "wait" => {
            // Two such couples, so that most workers are free.
            let us = n(2); let mut all = vec![];
            for _ in 0..2 {
                let (to, mut from): (Sender<Instant>, Receiver<Instant>) = channel(1);
                let (back, mut done) = channel::<()>(1);
                all.push(tokio::spawn(async move {
                    let (mut v, mut last) = (vec![], 0);
                    while let Some(sent) = from.recv().await { v.push(sent.elapsed().as_nanos() as u64); step(&mut last); if back.send(()).await.is_err() { break; } }
                    v
                }));
                tokio::spawn(async move {
                    while !STOP.load(Relaxed) { if to.send(Instant::now()).await.is_err() { break; } busy(us); done.recv().await; }
                });
            }
            for t in all { waits.extend(t.await.unwrap()); }
        }
        "memory" => {
            let (words, tasks) = (n(2) as usize * 128, n(3) as usize);
            let (tx, rx): (Vec<Sender<u64>>, Vec<Receiver<u64>>) = (0..tasks).map(|_| channel(64)).unzip();
            let tx = Arc::new(tx); let mut all = vec![];
            for mut from in rx {
                let tx = tx.clone();
                all.push(tokio::spawn(async move {
                    let (mut own, mut last) = (vec![1u64; words], 0);
                    while let Some(m) = from.recv().await {
                        if STOP.load(Relaxed) { for t in tx.iter() { let _ = t.try_send(0); } break; }
                        step(&mut last);
                        for w in own.iter_mut() { *w = w.wrapping_mul(3) ^ m; }
                        std::hint::black_box(&own);
                        let next = m.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                        let _ = tx[(next >> 33) as usize % tx.len()].send(next).await;
                    }
                }));
            }
            for i in 0..32 { tx[i % tasks].send(i as u64 + 1).await.unwrap(); }
            for t in all { t.await.unwrap(); }
        }
        "pair" => {
            let mut all = vec![];
            for _ in 0..n(2) {
                let (to, mut from) = channel::<Instant>(1); let (back, mut done) = channel::<()>(1);
                tokio::spawn(async move { let mut last = 0; while from.recv().await.is_some() { step(&mut last); if back.send(()).await.is_err() { break; } } });
                all.push(tokio::spawn(async move {
                    let mut v = vec![];
                    while !STOP.load(Relaxed) { let t = Instant::now(); if to.send(t).await.is_err() { break; } done.recv().await; v.push(t.elapsed().as_nanos() as u64); }
                    v
                }));
            }
            for t in all { waits.extend(t.await.unwrap()); }
        }
        "sockets" => {
            use std::io::{Read, Write};
            use tokio::io::{AsyncReadExt, AsyncWriteExt};
            let (conns, us) = (n(2), n(3));
            let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap(); let at = listener.local_addr().unwrap();
            // Connection 0 only asks for the computing, one after the other.
            let clients: Vec<_> = (0..conns).map(|i| std::thread::spawn(move || {
                let mut s = std::net::TcpStream::connect(at).unwrap(); s.set_nodelay(true).unwrap(); let (mut v, mut b) = (vec![], [0u8; 1]);
                std::thread::sleep(Duration::from_millis(200));
                while !STOP.load(Relaxed) {
                    let t = Instant::now(); s.write_all(&[(i == 0) as u8]).unwrap(); s.read_exact(&mut b).unwrap();
                    if i > 0 { v.push(t.elapsed().as_nanos() as u64); std::thread::sleep(Duration::from_millis(2)); }
                }
                v
            })).collect();
            for _ in 0..conns {
                let (mut s, _) = listener.accept().await.unwrap(); s.set_nodelay(true).unwrap();
                tokio::spawn(async move {
                    let (mut b, mut last) = ([0u8; 1], 0);
                    while s.read_exact(&mut b).await.is_ok() { step(&mut last); if b[0] == 1 { busy(us); } if s.write_all(&b).await.is_err() { break; } }
                });
            }
            waits = tokio::task::spawn_blocking(move || clients.into_iter().flat_map(|c| c.join().unwrap()).collect()).await.unwrap();
            // By time, not by number of answers: a client that waits asks less often.
            let stuck: u64 = waits.iter().filter(|w| **w > 3_000_000).sum();
            eprintln!("connections stuck for over 3 ms: {:.1}% of the time", stuck as f64 / 1e7 / (conns - 1) as f64 / secs as f64);
        }
        x => panic!("{x}"),
    }
    waits.sort_unstable(); waits
}

fn main() {
    let a: Vec<String> = std::env::args().collect(); let what = a[1..].join(" "); let secs: f64 = a.last().unwrap().parse().unwrap();
    let rt = tokio::runtime::Builder::new_multi_thread().worker_threads(8).enable_all().build().unwrap();
    // In a task, as the main thread is not a worker.
    let v = rt.block_on(async { tokio::spawn(run(a)).await.unwrap() });
    let steps = STEPS.load(Relaxed);
    println!("{{\"what\":\"{what}\",\"steps_per_s\":{:.0},\"moved\":{:.4},\"p50_us\":{:.2},\"p99_us\":{:.2},\"max_us\":{:.1}}}", steps as f64 / secs, MOVED.load(Relaxed) as f64 / steps.max(1) as f64, q(&v, 0.5), q(&v, 0.99), q(&v, 1.0));
    std::process::exit(0);
}
