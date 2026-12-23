//! Child processes, over `std::process`. Waiting for one listens to `SIGCHLD`.
#![cfg_attr(verus_keep_ghost, verus::trusted)]

use crate::net::pipe::{Receiver, Sender};
use crate::signal::unix::{signal, Signal, SignalKind};
use std::ffi::OsStr;
use std::future::Future;
use std::io::{IoSlice, Result};
use std::os::fd::{AsFd, AsRawFd, BorrowedFd, OwnedFd, RawFd};
use std::os::unix::process::CommandExt;
use std::path::Path;
use std::pin::Pin;
use std::process::{ExitStatus, Output, Stdio};
use std::sync::{Mutex, PoisonError};
use std::task::{Context, Poll};
use tokio::io::{AsyncRead, AsyncReadExt, AsyncWrite, ReadBuf};

/// Dropped before they ended.
static ORPHANS: Mutex<Vec<std::process::Child>> = Mutex::new(Vec::new());

/// After each `SIGCHLD`, so that no dropped child stays as a zombie.
pub(crate) fn reap_orphans() {
  let mut orphans = ORPHANS.lock().unwrap_or_else(PoisonError::into_inner);
  orphans.retain_mut(|child| matches!(child.try_wait(), Ok(None)));
}

#[derive(Debug)]
pub struct Command {
  std: std::process::Command,
  kill_on_drop: bool,
}

macro_rules! settings {
  ($($name:ident($($argument:ident: $T:ty),*);)*) => {
    impl Command {$(
      pub fn $name(&mut self, $($argument: $T),*) -> &mut Self {
        self.std.$name($($argument),*);
        self
      }
    )*}
  };
}

settings! {
  arg(arg: impl AsRef<OsStr>);
  args(args: impl IntoIterator<Item: AsRef<OsStr>>);
  arg0(arg: impl AsRef<OsStr>);
  env(key: impl AsRef<OsStr>, value: impl AsRef<OsStr>);
  envs(vars: impl IntoIterator<Item = (impl AsRef<OsStr>, impl AsRef<OsStr>)>);
  env_remove(key: impl AsRef<OsStr>);
  env_clear();
  current_dir(dir: impl AsRef<Path>);
  stdin(stdio: impl Into<Stdio>);
  stdout(stdio: impl Into<Stdio>);
  stderr(stdio: impl Into<Stdio>);
  uid(id: u32);
  gid(id: u32);
  process_group(group: i32);
}

impl Command {
  pub fn new(program: impl AsRef<OsStr>) -> Self {
    std::process::Command::new(program).into()
  }

  pub fn as_std(&self) -> &std::process::Command {
    &self.std
  }

  pub fn as_std_mut(&mut self) -> &mut std::process::Command {
    &mut self.std
  }

  pub fn into_std(self) -> std::process::Command {
    self.std
  }

  pub fn get_kill_on_drop(&self) -> bool {
    self.kill_on_drop
  }

  /// Else, a dropped child runs on.
  pub fn kill_on_drop(&mut self, kill_on_drop: bool) -> &mut Self {
    self.kill_on_drop = kill_on_drop;
    self
  }

  /// # Safety
  ///
  /// As of `std`'s: `f` runs between `fork` and `exec`.
  pub unsafe fn pre_exec(&mut self, f: impl FnMut() -> Result<()> + Send + Sync + 'static) -> &mut Self {
    unsafe { self.std.pre_exec(f) };
    self
  }

  /// Blocks this thread until the program has started.
  pub fn spawn(&mut self) -> Result<Child> {
    self.spawn_with(|command| command.spawn())
  }

  /// As `spawn`, but `start` starts the program.
  pub fn spawn_with(
    &mut self,
    start: impl FnOnce(&mut std::process::Command) -> Result<std::process::Child>,
  ) -> Result<Child> {
    // Before the start, so that its end is heard.
    let ended = signal(SignalKind::child())?;
    let mut process = start(&mut self.std)?;
    let (stdin, stdout, stderr) = (process.stdin.take(), process.stdout.take(), process.stderr.take());
    let mut child = Child {
      process: Some(process),
      status: None,
      ended,
      kill_on_drop: self.kill_on_drop,
      stdin: None,
      stdout: None,
      stderr: None,
    };
    child.stdin = stdin.map(ChildStdin::from_std).transpose()?;
    child.stdout = stdout.map(ChildStdout::from_std).transpose()?;
    child.stderr = stderr.map(ChildStderr::from_std).transpose()?;
    Ok(child)
  }

  /// Starts it before the first poll, so the future does not need the `Command`. Closes this side
  /// of all pipes: nobody reads them, so a full one would stop the process for ever.
  pub fn status(&mut self) -> impl Future<Output = Result<ExitStatus>> {
    let child = self.spawn();
    async {
      let mut child = child?;
      drop((child.stdout.take(), child.stderr.take()));
      child.wait().await
    }
  }

  /// With `stdout` and `stderr` as pipes, also if they were set otherwise before.
  pub fn output(&mut self) -> impl Future<Output = Result<Output>> {
    self.std.stdout(Stdio::piped()).stderr(Stdio::piped());
    let child = self.spawn();
    async { child?.wait_with_output().await }
  }
}

impl From<std::process::Command> for Command {
  fn from(std: std::process::Command) -> Self {
    Command { std, kill_on_drop: false }
  }
}

#[derive(Debug)]
pub struct Child {
  /// `None` only once dropped.
  process: Option<std::process::Child>,
  /// Set once the process was waited for.
  status: Option<ExitStatus>,
  ended: Signal,
  kill_on_drop: bool,
  pub stdin: Option<ChildStdin>,
  pub stdout: Option<ChildStdout>,
  pub stderr: Option<ChildStderr>,
}

impl Child {
  fn process(&mut self) -> &mut std::process::Child {
    self.process.as_mut().expect("the process is there until the drop")
  }

  /// `None` once it was waited for: then its ID may mean another process.
  pub fn id(&self) -> Option<u32> {
    match (&self.process, self.status) {
      (Some(process), None) => Some(process.id()),
      _ => None,
    }
  }

  /// Does not wait until it has ended.
  pub fn start_kill(&mut self) -> Result<()> {
    self.process().kill()
  }

  pub async fn kill(&mut self) -> Result<()> {
    self.start_kill()?;
    self.wait().await.map(|_| ())
  }

  /// `None` while it runs.
  pub fn try_wait(&mut self) -> Result<Option<ExitStatus>> {
    if self.status.is_none() {
      self.status = self.process().try_wait()?;
    }
    Ok(self.status)
  }

  /// Closes `stdin` first, for which the process may wait. Cancel safe.
  pub async fn wait(&mut self) -> Result<ExitStatus> {
    drop(self.stdin.take());
    loop {
      if let Some(status) = self.try_wait()? {
        return Ok(status);
      }
      // Any child may be meant.
      self.ended.recv().await;
    }
  }

  pub async fn wait_with_output(mut self) -> Result<Output> {
    async fn read_all(pipe: Option<impl AsyncRead + Unpin>) -> Result<Vec<u8>> {
      let mut data = Vec::new();
      if let Some(mut pipe) = pipe {
        pipe.read_to_end(&mut data).await?;
      }
      Ok(data)
    }
    let (stdout, stderr) = (read_all(self.stdout.take()), read_all(self.stderr.take()));
    let (status, stdout, stderr) = tokio::try_join!(self.wait(), stdout, stderr)?;
    Ok(Output { status, stdout, stderr })
  }
}

impl Drop for Child {
  fn drop(&mut self) {
    if let Ok(Some(_)) = self.try_wait() {
      return;
    }
    if self.kill_on_drop {
      let _ = self.start_kill();
    }
    ORPHANS.lock().unwrap_or_else(PoisonError::into_inner).extend(self.process.take());
    // It may have ended just before it was in the list.
    reap_orphans();
  }
}

macro_rules! child_pipe {
  ($Pipe:ident, $End:ident) => {
    #[derive(Debug)]
    pub struct $Pipe {
      pipe: $End,
    }

    impl $Pipe {
      pub fn from_std(pipe: std::process::$Pipe) -> Result<Self> {
        Ok($Pipe { pipe: $End::from_owned_fd(pipe.into())? })
      }

      /// It then blocks again, as another process needs it.
      pub fn into_owned_fd(self) -> Result<OwnedFd> {
        self.pipe.into_blocking_fd()
      }
    }

    impl TryFrom<$Pipe> for Stdio {
      type Error = std::io::Error;

      fn try_from(pipe: $Pipe) -> Result<Stdio> {
        pipe.into_owned_fd().map(Stdio::from)
      }
    }

    impl AsRawFd for $Pipe {
      fn as_raw_fd(&self) -> RawFd {
        self.pipe.as_raw_fd()
      }
    }

    impl AsFd for $Pipe {
      fn as_fd(&self) -> BorrowedFd<'_> {
        self.pipe.as_fd()
      }
    }
  };
}

macro_rules! output_pipe {
  ($Pipe:ident) => {
    child_pipe!($Pipe, Receiver);

    impl AsyncRead for $Pipe {
      fn poll_read(self: Pin<&mut Self>, cx: &mut Context<'_>, buf: &mut ReadBuf<'_>) -> Poll<Result<()>> {
        Pin::new(&mut self.get_mut().pipe).poll_read(cx, buf)
      }
    }
  };
}

output_pipe!(ChildStdout);
output_pipe!(ChildStderr);
child_pipe!(ChildStdin, Sender);

/// `shutdown` closes the pipe, as dropping it does.
impl AsyncWrite for ChildStdin {
  fn poll_write(self: Pin<&mut Self>, cx: &mut Context<'_>, buf: &[u8]) -> Poll<Result<usize>> {
    Pin::new(&mut self.get_mut().pipe).poll_write(cx, buf)
  }

  fn poll_write_vectored(
    self: Pin<&mut Self>,
    cx: &mut Context<'_>,
    bufs: &[IoSlice<'_>],
  ) -> Poll<Result<usize>> {
    Pin::new(&mut self.get_mut().pipe).poll_write_vectored(cx, bufs)
  }

  fn is_write_vectored(&self) -> bool {
    true
  }

  fn poll_flush(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Result<()>> {
    Pin::new(&mut self.get_mut().pipe).poll_flush(cx)
  }

  fn poll_shutdown(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Result<()>> {
    Pin::new(&mut self.get_mut().pipe).poll_shutdown(cx)
  }
}
