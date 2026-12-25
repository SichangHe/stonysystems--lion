// Open-loop load over HTTP/1.1 on open connections. Build: rustc -O load.rs
// usage: load PORT RATE CONNECTIONS WARM_S MEASURE_S SEED TARGETS_FILE CPU,CPU..   (a path in each line; RATE 0: as fast as answers come)
// One thread on each CPU, which never sleeps: a thread that sleeps gives its CPU to other programs of the machine, and gets it back up to 3 ms late.
// Start times are random (Poisson) and paths are picked at random, both the same for the same SEED. Latency counts from the planned start, so
// a wait behind a slow answer on the same connection is in it. Prints one JSON line. "late": of the requests whose connection was
// free at the planned start, how late this program sent them, which is its own fault.
use std::io::{ErrorKind, Read, Write};
use std::net::TcpStream;
use std::os::fd::AsRawFd;
use std::time::{Duration, Instant};
#[repr(C, packed)]
#[derive(Clone, Copy)]
struct Event { events: u32, data: u64 }
extern "C" {
    fn epoll_create1(flags: i32) -> i32;
    fn epoll_ctl(ep: i32, op: i32, fd: i32, event: *mut Event) -> i32;
    fn epoll_wait(ep: i32, events: *mut Event, n: i32, timeout: i32) -> i32;
    fn sched_setaffinity(pid: i32, size: usize, mask: *const u64) -> i32;
}

struct Random(u64);
impl Random {
    fn next(&mut self) -> u64 { // splitmix64
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    fn unit(&mut self) -> f64 { (self.next() >> 11) as f64 / (1u64 << 53) as f64 }
}

enum State { Head, Body(usize), Size, Chunk(usize), LastLine }
struct Conn {
    s: TcpStream, r: Random, state: State, part: Vec<u8>, bytes: usize,
    at: f64, planned: Instant, was_free: bool, busy: bool,
}
impl Conn {
    // Takes what came. True if the answer is complete.
    fn take(&mut self, mut b: &[u8]) -> bool {
        loop {
            match self.state {
                State::Body(n) | State::Chunk(n) => {
                    let k = n.min(b.len()); b = &b[k..];
                    let left = n - k;
                    if let State::Body(_) = self.state {
                        if left == 0 { assert!(b.is_empty()); return true; }
                        self.state = State::Body(left);
                    } else { self.state = if left == 0 { State::Size } else { State::Chunk(left) }; }
                    if b.is_empty() { return false; }
                }
                State::Head => {
                    let old = self.part.len(); self.part.extend_from_slice(b);
                    let from = old.saturating_sub(3);
                    let Some(i) = self.part[from..].windows(4).position(|w| w == b"\r\n\r\n") else { return false };
                    let end = from + i + 4;
                    b = &b[end - old..];
                    let head = String::from_utf8_lossy(&self.part[..end]).to_ascii_lowercase();
                    self.part.clear();
                    assert!(head.starts_with("http/1.1 200"), "{head}");
                    let value = |name: &str| head.lines().find_map(|l| l.strip_prefix(name)).map(|v| v.trim().to_owned());
                    if value("transfer-encoding:").is_some_and(|v| v.contains("chunked")) { self.state = State::Size; }
                    else {
                        let n = value("content-length:").expect("no length").parse().unwrap();
                        self.bytes += n;
                        self.state = State::Body(n);
                        if n == 0 { return true; }
                    }
                    if b.is_empty() { return false; }
                }
                State::Size | State::LastLine => {
                    let Some(i) = b.iter().position(|c| *c == b'\n') else { self.part.extend_from_slice(b); return false };
                    self.part.extend_from_slice(&b[..i]); b = &b[i + 1..];
                    let line = String::from_utf8_lossy(&self.part).trim().to_owned(); self.part.clear();
                    if let State::LastLine = self.state { assert!(line.is_empty() && b.is_empty()); return true; }
                    // The end of the chunk before.
                    if !line.is_empty() {
                        let n = usize::from_str_radix(&line, 16).unwrap();
                        self.bytes += n;
                        self.state = if n == 0 { State::LastLine } else { State::Chunk(n) };
                    }
                    if b.is_empty() { return false; }
                }
            }
        }
    }
}

fn q(v: &[f64], p: f64) -> f64 { if v.is_empty() { 0.0 } else { v[((v.len() as f64 * p) as usize).min(v.len() - 1)] } }

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let (port, rate, n, warm, secs, seed): (u16, f64, usize, f64, f64, u64) =
        (a[1].parse().unwrap(), a[2].parse().unwrap(), a[3].parse().unwrap(), a[4].parse().unwrap(), a[5].parse().unwrap(), a[6].parse().unwrap());
    let paths = std::fs::read_to_string(&a[7]).unwrap();
    let cpus: Vec<usize> = a[8].split(',').map(|c| c.parse().unwrap()).collect();
    let requests: Vec<Vec<u8>> = paths.lines().map(|p| format!("GET {p} HTTP/1.1\r\nHost: localhost\r\nAccept-Encoding: gzip\r\n\r\n").into_bytes()).collect();
    let start = Instant::now() + Duration::from_millis(200);
    let results: Vec<(Vec<f64>, Vec<f64>, usize)> = std::thread::scope(|s| {
        let threads: Vec<_> = cpus.iter().enumerate().map(|(k, &cpu)| {
            let (requests, n_threads) = (&requests, cpus.len());
            s.spawn(move || {
                let mut mask = [0u64; 16]; mask[cpu / 64] = 1 << (cpu % 64);
                assert_eq!(unsafe { sched_setaffinity(0, 128, mask.as_ptr()) }, 0);
                let ep = unsafe { epoll_create1(0) };
                let next = |c: &mut Conn| {
                    c.at = if rate > 0.0 { c.at - (1.0 - c.r.unit()).ln() * n as f64 / rate } else { start.elapsed().as_secs_f64() };
                    c.planned = start + Duration::from_secs_f64(c.at);
                    c.was_free = c.planned > Instant::now();
                };
                let mut conns: Vec<Conn> = (k..n).step_by(n_threads).map(|i| {
                    let s = TcpStream::connect(("127.0.0.1", port)).unwrap();
                    s.set_nodelay(true).unwrap(); s.set_nonblocking(true).unwrap();
                    let mut c = Conn { s, r: Random(seed.wrapping_mul(1_000_003).wrapping_add(i as u64)), state: State::Head, part: vec![], bytes: 0, at: 0.0, planned: start, was_free: false, busy: false };
                    next(&mut c); c
                }).collect();
                for (i, c) in conns.iter().enumerate() {
                    let mut e = Event { events: 1, data: i as u64 };
                    assert_eq!(unsafe { epoll_ctl(ep, 1, c.s.as_raw_fd(), &mut e) }, 0);
                }
                let (mut lat, mut late, mut bytes, mut buf) = (vec![], vec![], 0, vec![0u8; 1 << 17]);
                let mut events = [Event { events: 0, data: 0 }; 64];
                let (end, give_up) = (warm + secs, start + Duration::from_secs_f64(warm + secs + 20.0));
                loop {
                    let now = Instant::now();
                    assert!(now < give_up, "answers are missing");
                    let mut open = false;
                    for c in conns.iter_mut() {
                        if !c.busy && c.at <= end && c.planned <= now {
                            let sent = Instant::now();
                            let request = &requests[(c.r.next() % requests.len() as u64) as usize];
                            assert_eq!(c.s.write(request).unwrap(), request.len());
                            if c.was_free && c.at >= warm { late.push((sent - c.planned).as_secs_f64() * 1e6); }
                            c.busy = true; c.bytes = 0; c.state = State::Head;
                        }
                        open |= c.busy || c.at <= end;
                    }
                    if !open { return (lat, late, bytes); }
                    let k = unsafe { epoll_wait(ep, events.as_mut_ptr(), 64, 0) };
                    for e in &events[..k.max(0) as usize] {
                        let c = &mut conns[{ e.data } as usize];
                        let got = match c.s.read(&mut buf) { Ok(n) => n, Err(e) if e.kind() == ErrorKind::WouldBlock => continue, Err(e) => panic!("{e}") };
                        assert!(got > 0, "the server closed the connection");
                        if c.take(&buf[..got]) {
                            if c.at >= warm { lat.push(c.planned.elapsed().as_secs_f64() * 1e6); bytes += c.bytes; }
                            c.busy = false; next(c);
                        }
                    }
                }
            })
        }).collect();
        threads.into_iter().map(|t| t.join().unwrap()).collect()
    });
    let bytes: usize = results.iter().map(|r| r.2).sum();
    let (mut lat, mut late) = (vec![], vec![]);
    for r in results { lat.extend(r.0); late.extend(r.1); }
    lat.sort_by(f64::total_cmp); late.sort_by(f64::total_cmp);
    println!("{{\"n\":{},\"per_s\":{:.1},\"mean\":{:.1},\"p50\":{:.1},\"p90\":{:.1},\"p99\":{:.1},\"p999\":{:.1},\"max\":{:.1},\"late_p50\":{:.1},\"late_p99\":{:.1},\"late_p999\":{:.1},\"late_over_100us\":{:.6},\"bytes\":{}}}",
        lat.len(), lat.len() as f64 / secs, lat.iter().sum::<f64>() / lat.len() as f64, q(&lat, 0.5), q(&lat, 0.9), q(&lat, 0.99), q(&lat, 0.999), q(&lat, 1.0),
        q(&late, 0.5), q(&late, 0.99), q(&late, 0.999), late.iter().filter(|x| **x > 100.0).count() as f64 / late.len().max(1) as f64, bytes);
}
