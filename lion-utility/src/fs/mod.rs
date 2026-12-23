#![cfg_attr(verus_keep_ghost, verus::trusted)]
//! Files and directories, over the blocking pool. Plain Rust, not verified.

use std::path::{Path, PathBuf};
use lion_executor::spawn_blocking;

mod dir;
mod file;

pub use dir::{read_dir, DirBuilder, DirEntry, ReadDir};
pub use file::{File, OpenOptions};
pub use std::fs::FileTimes;

pub async fn read_to_string(path: impl AsRef<Path>) -> std::io::Result<String> {
  let path = path.as_ref().to_owned();
  spawn_blocking(move || std::fs::read_to_string(path)).await.unwrap()
}

pub async fn read(path: impl AsRef<Path>) -> std::io::Result<Vec<u8>> {
  let path = path.as_ref().to_owned();
  spawn_blocking(move || std::fs::read(path)).await.unwrap()
}

pub async fn write(path: impl AsRef<Path>, data: impl AsRef<[u8]>) -> std::io::Result<()> {
  let path = path.as_ref().to_owned();
  let data = data.as_ref().to_vec();
  spawn_blocking(move || std::fs::write(path, data)).await.unwrap()
}

pub async fn metadata(path: impl AsRef<Path>) -> std::io::Result<std::fs::Metadata> {
  let path = path.as_ref().to_owned();
  spawn_blocking(move || std::fs::metadata(path)).await.unwrap()
}

pub async fn remove_file(path: impl AsRef<Path>) -> std::io::Result<()> {
  let path = path.as_ref().to_owned();
  spawn_blocking(move || std::fs::remove_file(path)).await.unwrap()
}

pub async fn create_dir_all(path: impl AsRef<Path>) -> std::io::Result<()> {
  let path = path.as_ref().to_owned();
  spawn_blocking(move || std::fs::create_dir_all(path)).await.unwrap()
}

pub async fn rename(from: impl AsRef<Path>, to: impl AsRef<Path>) -> std::io::Result<()> {
  let from = from.as_ref().to_owned();
  let to = to.as_ref().to_owned();
  spawn_blocking(move || std::fs::rename(from, to)).await.unwrap()
}

pub async fn copy(from: impl AsRef<Path>, to: impl AsRef<Path>) -> std::io::Result<u64> {
  let from = from.as_ref().to_owned();
  let to = to.as_ref().to_owned();
  spawn_blocking(move || std::fs::copy(from, to)).await.unwrap()
}

pub async fn canonicalize(path: impl AsRef<Path>) -> std::io::Result<PathBuf> {
  let path = path.as_ref().to_owned();
  spawn_blocking(move || std::fs::canonicalize(path)).await.unwrap()
}

pub async fn create_dir(path: impl AsRef<Path>) -> std::io::Result<()> {
  let path = path.as_ref().to_owned();
  spawn_blocking(move || std::fs::create_dir(path)).await.unwrap()
}

pub async fn hard_link(original: impl AsRef<Path>, link: impl AsRef<Path>) -> std::io::Result<()> {
  let original = original.as_ref().to_owned();
  let link = link.as_ref().to_owned();
  spawn_blocking(move || std::fs::hard_link(original, link)).await.unwrap()
}

pub async fn read_link(path: impl AsRef<Path>) -> std::io::Result<PathBuf> {
  let path = path.as_ref().to_owned();
  spawn_blocking(move || std::fs::read_link(path)).await.unwrap()
}

pub async fn remove_dir(path: impl AsRef<Path>) -> std::io::Result<()> {
  let path = path.as_ref().to_owned();
  spawn_blocking(move || std::fs::remove_dir(path)).await.unwrap()
}

pub async fn remove_dir_all(path: impl AsRef<Path>) -> std::io::Result<()> {
  let path = path.as_ref().to_owned();
  spawn_blocking(move || std::fs::remove_dir_all(path)).await.unwrap()
}

pub async fn symlink_metadata(path: impl AsRef<Path>) -> std::io::Result<std::fs::Metadata> {
  let path = path.as_ref().to_owned();
  spawn_blocking(move || std::fs::symlink_metadata(path)).await.unwrap()
}

pub async fn set_permissions(path: impl AsRef<Path>, permissions: std::fs::Permissions) -> std::io::Result<()> {
  let path = path.as_ref().to_owned();
  spawn_blocking(move || std::fs::set_permissions(path, permissions)).await.unwrap()
}

pub async fn symlink(original: impl AsRef<Path>, link: impl AsRef<Path>) -> std::io::Result<()> {
  let (original, link) = (original.as_ref().to_owned(), link.as_ref().to_owned());
  spawn_blocking(move || std::os::unix::fs::symlink(original, link)).await.unwrap()
}

pub async fn try_exists(path: impl AsRef<Path>) -> std::io::Result<bool> {
  let path = path.as_ref().to_owned();
  spawn_blocking(move || path.try_exists()).await.unwrap()
}
