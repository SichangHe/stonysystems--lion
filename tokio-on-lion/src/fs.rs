//! Reads directories on the blocking pool, some entries at a time, as Tokio does.

use std::collections::VecDeque;
use std::ffi::OsString;
use std::fs::FileType;
use std::io::Result;
use std::path::{Path, PathBuf};

use crate::task::spawn_blocking;

/// As Tokio's.
const N_AT_ONCE: usize = 32;

pub struct ReadDir {
  /// `None` at the end, and after an operation that was cancelled.
  rest: Option<std::fs::ReadDir>,
  read: VecDeque<Result<DirEntry>>,
}

pub struct DirEntry {
  entry: std::fs::DirEntry,
  file_type: Result<FileType>,
}

pub async fn read_dir(path: impl AsRef<Path>) -> Result<ReadDir> {
  let path = path.as_ref().to_owned();
  let (read, rest) = spawn_blocking(move || std::fs::read_dir(path).map(read_some)).await??;
  Ok(ReadDir { rest, read })
}

/// Without the rest at the end.
fn read_some(mut dir: std::fs::ReadDir) -> (VecDeque<Result<DirEntry>>, Option<std::fs::ReadDir>) {
  let read: VecDeque<_> = dir
    .by_ref()
    .take(N_AT_ONCE)
    .map(|entry| entry.map(|entry| DirEntry { file_type: entry.file_type(), entry }))
    .collect();
  let rest = (read.len() == N_AT_ONCE).then_some(dir);
  (read, rest)
}

impl ReadDir {
  /// Not cancel safe: what is read then is lost.
  pub async fn next_entry(&mut self) -> Result<Option<DirEntry>> {
    if self.read.is_empty() {
      if let Some(rest) = self.rest.take() {
        (self.read, self.rest) = spawn_blocking(move || read_some(rest)).await?;
      }
    }
    self.read.pop_front().transpose()
  }
}

impl DirEntry {
  pub fn path(&self) -> PathBuf {
    self.entry.path()
  }

  pub fn file_name(&self) -> OsString {
    self.entry.file_name()
  }

  pub async fn file_type(&self) -> Result<FileType> {
    match &self.file_type {
      Ok(file_type) => Ok(*file_type),
      Err(e) => Err(e.raw_os_error().map_or_else(|| e.kind().into(), std::io::Error::from_raw_os_error)),
    }
  }
}
