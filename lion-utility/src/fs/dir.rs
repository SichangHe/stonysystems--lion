#![cfg_attr(verus_keep_ghost, verus::trusted)]

use lion_executor::{spawn_blocking, JoinHandle};
use std::collections::VecDeque;
use std::ffi::OsString;
use std::fs::{FileType, Metadata};
use std::future::Future;
use std::io::Result;
use std::os::unix::fs::{DirBuilderExt, DirEntryExt};
use std::path::{Path, PathBuf};
use std::pin::Pin;
use std::sync::Arc;
use std::task::{ready, Context, Poll};

/// How many entries one blocking closure reads. As Tokio's.
const N_ENTRIES: usize = 32;

type Entries = VecDeque<Result<DirEntry>>;

/// How to make a directory.
#[derive(Debug, Default)]
pub struct DirBuilder {
  recursive: bool,
  mode: Option<u32>,
}

impl DirBuilder {
  pub fn new() -> Self {
    Self::default()
  }

  /// Also makes the parents, and is content if the directory is there.
  pub fn recursive(&mut self, recursive: bool) -> &mut Self {
    self.recursive = recursive;
    self
  }

  /// The permissions, less those that the process masks.
  pub fn mode(&mut self, mode: u32) -> &mut Self {
    self.mode = Some(mode);
    self
  }

  pub async fn create(&self, path: impl AsRef<Path>) -> Result<()> {
    let path = path.as_ref().to_owned();
    let mut builder = std::fs::DirBuilder::new();
    builder.recursive(self.recursive);
    if let Some(mode) = self.mode {
      builder.mode(mode);
    }
    spawn_blocking(move || builder.create(path)).await?
  }
}

/// The entries of a directory, in no order.
#[derive(Debug)]
pub struct ReadDir {
  entries: Entries,
  /// `None` at the end.
  more: Option<JoinHandle<(Entries, Option<std::fs::ReadDir>)>>,
}

pub async fn read_dir(path: impl AsRef<Path>) -> Result<ReadDir> {
  let path = path.as_ref().to_owned();
  let dir = spawn_blocking(move || std::fs::read_dir(path)).await??;
  Ok(ReadDir { entries: VecDeque::new(), more: Some(read_more(dir)) })
}

fn read_more(mut dir: std::fs::ReadDir) -> JoinHandle<(Entries, Option<std::fs::ReadDir>)> {
  spawn_blocking(move || {
    let entries: Entries =
      dir.by_ref().take(N_ENTRIES).map(|entry| entry.map(|e| DirEntry(Arc::new(e)))).collect();
    let dir = (entries.len() == N_ENTRIES).then_some(dir);
    (entries, dir)
  })
}

impl ReadDir {
  /// Cancel safe.
  pub async fn next_entry(&mut self) -> Result<Option<DirEntry>> {
    std::future::poll_fn(|cx| self.poll_next_entry(cx)).await
  }

  pub fn poll_next_entry(&mut self, cx: &mut Context<'_>) -> Poll<Result<Option<DirEntry>>> {
    loop {
      if let Some(entry) = self.entries.pop_front() {
        return Poll::Ready(entry.map(Some));
      }
      let Some(task) = &mut self.more else {
        return Poll::Ready(Ok(None));
      };
      let result = ready!(Pin::new(task).poll(cx));
      self.more = None;
      let (entries, dir) = result?;
      self.entries = entries;
      self.more = dir.map(read_more);
    }
  }
}

#[derive(Debug)]
pub struct DirEntry(Arc<std::fs::DirEntry>);

impl DirEntry {
  pub fn path(&self) -> PathBuf {
    self.0.path()
  }

  pub fn file_name(&self) -> OsString {
    self.0.file_name()
  }

  pub fn ino(&self) -> u64 {
    self.0.ino()
  }

  pub async fn metadata(&self) -> Result<Metadata> {
    let entry = self.0.clone();
    spawn_blocking(move || entry.metadata()).await?
  }

  pub async fn file_type(&self) -> Result<FileType> {
    let entry = self.0.clone();
    spawn_blocking(move || entry.file_type()).await?
  }
}
