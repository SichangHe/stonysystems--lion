//! Signals and child processes. In one file, as both concern the whole process.

use lion_executor::{spawn, Runtime};
use lion_utility::process::Command;
use lion_utility::signal::{ctrl_c, unix::{signal, SignalKind}};
use lion_utility::time::{sleep, timeout, Duration};
use std::future::Future;
use std::process::Stdio;
use tokio::io::{AsyncBufReadExt, AsyncReadExt, AsyncWriteExt, BufReader};

const SHORT: Duration = Duration::from_millis(20);

fn run(test: impl Future<Output = ()>) {
  let bound = Duration::from_secs(20);
  Runtime::new().unwrap().block_on(timeout(bound, test)).expect("the test hangs");
}

/// Sends a signal to this process.
fn raise(kind: SignalKind) {
  assert_eq!(unsafe { libc::kill(libc::getpid(), kind.as_raw_value()) }, 0);
}

#[test]
fn all_listeners_hear_a_signal() {
  run(async {
    let kind = SignalKind::user_defined1();
    let (mut a, mut b) = (signal(kind).unwrap(), signal(kind).unwrap());
    let other_runtime = std::thread::spawn({
      let mut signal = signal(kind).unwrap();
      move || Runtime::new().unwrap().block_on(async move { signal.recv().await })
    });
    assert!(timeout(SHORT, a.recv()).await.is_err());
    raise(kind);
    assert_eq!(a.recv().await, Some(()));
    assert_eq!(b.recv().await, Some(()));
    assert_eq!(other_runtime.join().unwrap(), Some(()));
    // One made later does not hear it.
    assert!(timeout(SHORT, signal(kind).unwrap().recv()).await.is_err());
    // Before the wait, too.
    raise(kind);
    sleep(SHORT).await;
    assert_eq!(a.recv().await, Some(()));
    assert!(timeout(SHORT, a.recv()).await.is_err());
    assert!(signal(SignalKind::from_raw(libc::SIGKILL)).is_err());
  });
}

/// Neither the wakes after it nor later signals are lost.
#[test]
fn a_waker_that_panics_does_not_end_the_signals() {
  struct Panics;
  impl std::task::Wake for Panics {
    fn wake(self: std::sync::Arc<Self>) {
      std::panic::resume_unwind(Box::new(()));
    }
  }
  run(async {
    let kind = SignalKind::user_defined2();
    let mut listeners: Vec<_> = (0..3).map(|_| signal(kind).unwrap()).collect();
    let panics = std::sync::Arc::new(Panics).into();
    let mut cx = std::task::Context::from_waker(&panics);
    for _ in 0..2 {
      assert!(listeners[0].poll_recv(&mut cx).is_pending());
      let late = std::thread::spawn(move || {
        std::thread::sleep(std::time::Duration::from_millis(20));
        raise(kind);
      });
      let [first, second, third] = &mut listeners[..] else { unreachable!() };
      tokio::join!(second.recv(), third.recv());
      late.join().unwrap();
      assert!(first.poll_recv(&mut cx).is_ready());
    }
  });
}

#[test]
fn ctrl_c_is_a_signal() {
  run(async {
    let task = spawn(ctrl_c());
    sleep(SHORT).await;
    raise(SignalKind::interrupt());
    task.await.unwrap().unwrap();
  });
}

#[test]
fn a_child_talks_through_pipes() {
  run(async {
    let mut child = Command::new("cat").stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap();
    let (mut stdin, stdout) = (child.stdin.take().unwrap(), child.stdout.take().unwrap());
    // More than the pipes hold.
    let data = vec![7u8; 1_000_000];
    let expected = data.clone();
    let writer = spawn(async move { stdin.write_all(&data).await });
    let mut got = Vec::new();
    BufReader::new(stdout).read_to_end(&mut got).await.unwrap();
    assert!(got == expected);
    writer.await.unwrap().unwrap();
    assert!(child.id().is_some());
    assert!(child.wait().await.unwrap().success());
    assert!(child.id().is_none());
  });
}

#[test]
fn a_child_gives_its_status_and_output() {
  run(async {
    let status = Command::new("sh").args(["-c", "exit 3"]).status().await.unwrap();
    assert_eq!(status.code(), Some(3));
    let output = spawn(Command::new("sh").args(["-c", "echo out; echo $X >&2"]).env("X", "err").output());
    let output = output.await.unwrap().unwrap();
    assert_eq!((&*output.stdout, &*output.stderr), (&b"out\n"[..], &b"err\n"[..]));
    assert!(Command::new("no such program").spawn().is_err());
  });
}

#[test]
fn many_children_end_at_once() {
  run(async {
    let children: Vec<_> = (0..30)
      .map(|i| spawn(async move { Command::new("sh").args(["-c", &format!("sleep 0.05; exit {i}")]).status().await }))
      .collect();
    for (i, child) in children.into_iter().enumerate() {
      assert_eq!(child.await.unwrap().unwrap().code(), Some(i as i32));
    }
  });
}

/// `/proc/PID` is there also for a zombie.
async fn is_gone(pid: u32) -> bool {
  for _ in 0..100 {
    if !std::path::Path::new(&format!("/proc/{pid}")).exists() {
      return true;
    }
    sleep(SHORT).await;
  }
  false
}

#[test]
#[cfg(target_os = "linux")]
fn children_can_be_killed_and_leave_no_zombies() {
  run(async {
    let sleeper = |kill_on_drop| Command::new("sleep").arg("100").kill_on_drop(kill_on_drop).spawn().unwrap();
    let mut child = sleeper(false);
    assert!(child.try_wait().unwrap().is_none());
    assert!(timeout(SHORT, child.wait()).await.is_err());
    child.kill().await.unwrap();
    assert!(!child.wait().await.unwrap().success());
    let child = sleeper(true);
    let pid = child.id().unwrap();
    drop(child);
    assert!(is_gone(pid).await);
    let mut child = Command::new("sh").args(["-c", "echo; sleep 0.05"]).stdout(Stdio::piped()).spawn().unwrap();
    let mut line = String::new();
    BufReader::new(child.stdout.take().unwrap()).read_line(&mut line).await.unwrap();
    let pid = child.id().unwrap();
    drop(child);
    assert!(is_gone(pid).await);
  });
}

/// Each writes more than a pipe holds.
#[test]
fn status_does_not_wait_for_a_reader() {
  run(async {
    for output in ["", ">&2"] {
      let mut command = Command::new("sh");
      command.args(["-c", &format!("head -c 1000000 /dev/zero {output}")]).kill_on_drop(true);
      command.stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped());
      assert!(!command.status().await.unwrap().success());
    }
  });
}

#[test]
fn a_child_can_be_started_by_the_caller() {
  Runtime::new().unwrap().block_on(async {
    let mut is_called = false;
    let mut command = Command::new("sh");
    command.args(["-c", "cat; exit 3"]).stdin(Stdio::piped()).stdout(Stdio::piped());
    let mut child = command.spawn_with(|command| {
      is_called = true;
      command.spawn()
    }).unwrap();
    assert!(is_called);
    child.stdin.take().unwrap().write_all(b"abc").await.unwrap();
    let output = child.wait_with_output().await.unwrap();
    assert_eq!((output.stdout.as_slice(), output.status.code()), (&b"abc"[..], Some(3)));
    let error = command.spawn_with(|_| Err(std::io::ErrorKind::Other.into())).unwrap_err();
    assert_eq!(error.kind(), std::io::ErrorKind::Other);
  });
}
