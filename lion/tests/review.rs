//! Findings of a review of f92d440: each `lion_*` test FAILS there. Each `tokio_*` test does the
//! same with Tokio and passes.

use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};
use std::sync::{mpsc, Arc};
use std::time::{Duration, Instant};

const BOUND: Duration = Duration::from_secs(5);

/// Runs `f` on a thread, which stays if it hangs.
fn ends<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> T {
  let (tx, rx) = mpsc::channel();
  std::thread::spawn(move || tx.send(f()));
  match rx.recv_timeout(BOUND) {
    Ok(output) => output,
    Err(mpsc::RecvTimeoutError::Timeout) => panic!("hangs"),
    Err(_) => panic!("panicked"),
  }
}

fn path(name: &str) -> std::path::PathBuf {
  std::env::temp_dir().join(format!("lion-review-{}-{name}", std::process::id()))
}

macro_rules! same_program {
  ($module:ident, $rt:ident) => {
    mod $module {
      use super::*;
      use $rt::sync::broadcast;
      use std::future::Future;
      use std::pin::Pin;
      use std::task::{Context, Wake, Waker};

      fn one_thread() -> $rt::runtime::Builder {
        let mut builder = $rt::runtime::Builder::new_current_thread();
        builder.enable_all();
        builder
      }

      fn two_threads() -> $rt::runtime::Runtime {
        $rt::runtime::Builder::new_multi_thread().worker_threads(2).enable_all().build().unwrap()
      }

      /// 1. Paused time stands still while a blocking closure runs. Its end does not wake the
      /// runtime, which goes on only when its park ends by itself, after up to 100 ms.
      pub fn paused_time_goes_on_after_a_closure() {
        let start = Instant::now();
        one_thread().start_paused(true).build().unwrap().block_on(async {
          for _ in 0..20 {
            drop($rt::task::spawn_blocking(|| std::thread::sleep(Duration::from_millis(5))));
            $rt::time::sleep(Duration::from_secs(3600)).await;
          }
        });
        assert!(start.elapsed() < Duration::from_secs(1), "{:?}", start.elapsed());
      }

      #[derive(Clone)]
      struct Message(#[allow(dead_code)] broadcast::Sender<Message>);

      /// 2. A value is cloned under the channel's lock. This one's `clone` needs that lock.
      pub fn a_broadcast_value_may_use_its_channel() {
        ends(|| one_thread().build().unwrap().block_on(async {
          let (tx, mut rx) = broadcast::channel(4);
          assert!(tx.send(Message(tx.clone())).is_ok());
          assert!(rx.recv().await.is_ok());
        }));
      }

      /// 3. A task keeps a worker busy.
      fn time_to_shut_down(shut_down: fn($rt::runtime::Runtime)) -> Duration {
        let rt = two_threads();
        let (tx, rx) = mpsc::channel();
        // With Lion, one of two tasks goes to the worker.
        for _ in 0..2 {
          let tx = tx.clone();
          rt.spawn(async move {
            tx.send(()).unwrap();
            std::thread::sleep(Duration::from_secs(3));
          });
        }
        rx.recv().unwrap();
        let start = Instant::now();
        shut_down(rt);
        start.elapsed()
      }

      pub fn shutdown_background_does_not_wait() {
        assert!(time_to_shut_down(|rt| rt.shutdown_background()) < Duration::from_secs(1));
      }

      pub fn shutdown_timeout_waits_no_longer() {
        let shut_down = |rt: $rt::runtime::Runtime| rt.shutdown_timeout(Duration::from_millis(100));
        assert!(time_to_shut_down(shut_down) < Duration::from_secs(1));
      }

      /// 4. Nobody calls `block_on`.
      pub fn tasks_run_without_block_on() {
        let rt = two_threads();
        let (tx, rx) = mpsc::channel();
        for _ in 0..4 {
          let tx = tx.clone();
          rt.spawn(async move { tx.send(()).unwrap() });
        }
        for _ in 0..4 {
          rx.recv_timeout(Duration::from_secs(1)).expect("a task does not run");
        }
      }

      /// 5. A runtime with its own threads for blocking closures leaves them when it goes.
      pub fn its_blocking_threads_end_with_the_runtime() {
        let n_stopped = Arc::new(AtomicUsize::new(0));
        let n = n_stopped.clone();
        let rt = one_thread()
          .thread_keep_alive(Duration::from_secs(3600))
          .on_thread_stop(move || { n.fetch_add(1, SeqCst); })
          .build()
          .unwrap();
        rt.block_on(async { $rt::task::spawn_blocking(|| ()).await.unwrap() });
        drop(rt);
        std::thread::sleep(Duration::from_secs(1));
        assert_eq!(n_stopped.load(SeqCst), 1);
      }

      /// Polls a read of up to 10 bytes once and drops it, while it runs.
      async fn start_read(file: &mut $rt::fs::File) {
        use tokio::io::{AsyncReadExt, AsyncSeekExt};
        loop {
          let mut buf = [0; 10];
          let is_pending = {
            let mut read = std::pin::pin!(file.read(&mut buf));
            read.as_mut().poll(&mut Context::from_waker(Waker::noop())).is_pending()
          };
          if is_pending {
            return;
          }
          // It was so quick that nothing was cancelled.
          file.rewind().await.unwrap();
        }
      }

      /// 6. After a cancelled read, the file is emptied, but its old bytes still come.
      pub fn set_len_forgets_what_was_read_ahead() {
        use tokio::io::AsyncReadExt;
        one_thread().build().unwrap().block_on(async {
          let path = path(concat!(stringify!($rt), "-set-len"));
          std::fs::write(&path, b"0123456789").unwrap();
          let options = std::fs::OpenOptions::new().read(true).write(true).open(&path).unwrap();
          let mut file = $rt::fs::File::from_std(options);
          start_read(&mut file).await;
          file.set_len(0).await.unwrap();
          let mut rest = Vec::new();
          file.read_to_end(&mut rest).await.unwrap();
          std::fs::remove_file(path).unwrap();
          assert_eq!(rest, b"");
        })
      }

      /// 7. A read finds the end of a seek, whose position is then lost.
      pub fn a_seek_ended_by_a_read_keeps_its_position() {
        use tokio::io::{AsyncReadExt, AsyncSeek};
        one_thread().build().unwrap().block_on(async {
          let path = path(concat!(stringify!($rt), "-seek"));
          std::fs::write(&path, b"0123456789").unwrap();
          let mut file = $rt::fs::File::open(&path).await.unwrap();
          Pin::new(&mut file).start_seek(std::io::SeekFrom::Start(5)).unwrap();
          assert_eq!(file.read_u8().await.unwrap(), b'5');
          let position = std::future::poll_fn(|cx| Pin::new(&mut file).poll_complete(cx)).await.unwrap();
          std::fs::remove_file(path).unwrap();
          assert_eq!(position, 5);
        })
      }

      struct Nothing;
      impl Wake for Nothing {
        fn wake(self: Arc<Self>) {}
      }

      /// 8. A `LocalSet` keeps all wakers that ever polled it. Gives how many of 1000.
      pub fn a_local_set_keeps_one_waker() {
        one_thread().build().unwrap().block_on(async {
          let set = $rt::task::LocalSet::new();
          set.spawn_local(std::future::pending::<()>());
          let mut set = std::pin::pin!(set);
          let wakers: Vec<_> = (0..1000).map(|_| Arc::new(Nothing)).collect();
          for waker in &wakers {
            let waker = Waker::from(waker.clone());
            assert!(set.as_mut().poll(&mut Context::from_waker(&waker)).is_pending());
          }
          let n_kept = wakers.iter().filter(|w| Arc::strong_count(w) > 1).count();
          assert!(n_kept <= 1, "{n_kept}");
        })
      }

      /// Not a finding: what each kind of interval does when it is late, to compare.
      pub fn intervals() -> Vec<(Duration, Duration)> {
        use $rt::time::{self, MissedTickBehavior::*};
        one_thread().start_paused(true).build().unwrap().block_on(async {
          let mut seen = Vec::new();
          for behavior in [Burst, Delay, Skip] {
            for period in [1, 7, 50] {
              let start = time::Instant::now();
              let mut interval = time::interval(Duration::from_millis(period));
              interval.set_missed_tick_behavior(behavior);
              for late in [0, 3, 5, 6, 49, 50, 51, 120, 0, 0, 0] {
                let due = interval.tick().await;
                seen.push((due - start, start.elapsed()));
                time::advance(Duration::from_millis(late)).await;
              }
            }
          }
          seen
        })
      }
    }
  };
}

same_program!(on_lion, lion);
same_program!(on_tokio, tokio);

macro_rules! tests {
  ($($program:ident, $lion:ident, $tokio:ident;)*) => {$(
    #[test]
    fn $lion() {
      on_lion::$program();
    }

    #[test]
    fn $tokio() {
      on_tokio::$program();
    }
  )*};
}

tests! {
  paused_time_goes_on_after_a_closure, lion_paused_closure, tokio_paused_closure;
  a_broadcast_value_may_use_its_channel, lion_broadcast_clone, tokio_broadcast_clone;
  shutdown_background_does_not_wait, lion_shutdown_background, tokio_shutdown_background;
  shutdown_timeout_waits_no_longer, lion_shutdown_timeout, tokio_shutdown_timeout;
  tasks_run_without_block_on, lion_no_block_on, tokio_no_block_on;
  its_blocking_threads_end_with_the_runtime, lion_blocking_threads, tokio_blocking_threads;
  set_len_forgets_what_was_read_ahead, lion_set_len, tokio_set_len;
  a_seek_ended_by_a_read_keeps_its_position, lion_seek_position, tokio_seek_position;
  a_local_set_keeps_one_waker, lion_local_set_wakers, tokio_local_set_wakers;
}

/// Holds.
#[test]
fn intervals_are_as_tokios() {
  assert_eq!(on_lion::intervals(), on_tokio::intervals());
}
