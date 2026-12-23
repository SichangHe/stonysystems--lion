//! `fs::File` and directories, as programs written for Tokio use them.

use lion_executor::{spawn_blocking, Runtime};
use lion_utility::fs::{self, File, OpenOptions};
use lion_utility::time::{timeout, Duration};
use std::future::Future;
use std::io::{ErrorKind, SeekFrom};
use std::path::PathBuf;
use std::task::Poll;
use tokio::io::{AsyncBufReadExt, AsyncReadExt, AsyncSeekExt, AsyncWriteExt, BufReader};

fn run(test: impl Future<Output = ()>) {
  let bound = Duration::from_secs(if cfg!(miri) { 300 } else { 20 });
  Runtime::new().unwrap().block_on(timeout(bound, test)).expect("the test hangs");
}

/// An empty directory, removed at the end.
struct Dir(PathBuf);

impl Dir {
  fn new(name: &str) -> Self {
    let dir = std::env::temp_dir().join(format!("lion-files-{name}-{}", std::process::id()));
    std::fs::create_dir(&dir).unwrap();
    Dir(dir)
  }
}

impl Drop for Dir {
  fn drop(&mut self) {
    let _ = std::fs::remove_dir_all(&self.0);
  }
}

#[test]
fn a_file_reads_writes_and_seeks() {
  run(async {
    let dir = Dir::new("seek");
    let path = dir.0.join("f");
    let mut file = File::create_new(&path).await.unwrap();
    assert_eq!(File::create_new(&path).await.unwrap_err().kind(), ErrorKind::AlreadyExists);
    file.write_all(b"0123456789").await.unwrap();
    assert_eq!(file.stream_position().await.unwrap(), 10);
    file.seek(SeekFrom::Start(2)).await.unwrap();
    let mut two = [0; 2];
    file.read_exact(&mut two).await.unwrap();
    assert_eq!(&two, b"23");
    // From where the reader is, not from where the blocking read got to.
    assert_eq!(file.seek(SeekFrom::Current(1)).await.unwrap(), 5);
    file.write_all(b"xy").await.unwrap();
    file.flush().await.unwrap();
    assert_eq!(std::fs::read(&path).unwrap(), b"01234xy789");
    file.set_len(4).await.unwrap();
    assert_eq!(file.metadata().await.unwrap().len(), 4);
    file.sync_all().await.unwrap();
    assert_eq!(file.into_std().await.metadata().unwrap().len(), 4);
  });
}

/// A cancelled read must not lose what it read, nor move where a write goes.
#[test]
fn an_abandoned_read_does_not_move_the_file() {
  run(async {
    let dir = Dir::new("cancel");
    let path = dir.0.join("f");
    std::fs::write(&path, b"0123456789").unwrap();
    let mut buf = [0; 4];
    // The pool may be done before the first poll returns: then try again.
    let mut file = loop {
      let mut file = OpenOptions::new().read(true).write(true).open(&path).await.unwrap();
      let mut read = Box::pin(file.read(&mut buf));
      let abandoned = std::future::poll_fn(|cx| Poll::Ready(read.as_mut().poll(cx).is_pending())).await;
      drop(read);
      if abandoned {
        break file;
      }
    };
    file.read_exact(&mut buf[..1]).await.unwrap();
    assert_eq!(buf[0], b'0');
    file.write_all(b"X").await.unwrap();
    file.flush().await.unwrap();
    assert_eq!(std::fs::read(&path).unwrap(), b"0X23456789");
  });
}

#[test]
fn a_write_error_reaches_the_next_flush() {
  run(async {
    let dir = Dir::new("error");
    let path = dir.0.join("f");
    std::fs::write(&path, b"abc").unwrap();
    let mut read_only = File::open(&path).await.unwrap();
    // The write goes on in the background.
    assert_eq!(read_only.write(b"x").await.unwrap(), 1);
    assert!(read_only.flush().await.is_err());
    read_only.flush().await.unwrap();
    let mut text = String::new();
    read_only.read_to_string(&mut text).await.unwrap();
    assert_eq!(text, "abc");
  });
}

#[test]
fn large_files_go_through() {
  run(async {
    let dir = Dir::new("large");
    let path = dir.0.join("f");
    let n_lines = if cfg!(miri) { 500 } else { 500_000 };
    let lines: String = (0..n_lines).map(|i| format!("{i}\n")).collect();
    let mut file = File::create(&path).await.unwrap();
    file.write_all(lines.as_bytes()).await.unwrap();
    file.shutdown().await.unwrap();
    assert!(fs::read(&path).await.unwrap() == lines.as_bytes());
    let mut reader = BufReader::new(File::open(&path).await.unwrap()).lines();
    let mut n = 0;
    while let Some(line) = reader.next_line().await.unwrap() {
      assert_eq!(line.parse::<u32>().unwrap(), n);
      n += 1;
    }
    assert_eq!(n, n_lines);
  });
}

#[test]
fn a_directory_gives_all_its_entries() {
  run(async {
    let dir = Dir::new("dir");
    for n in [0, 1, 31, 32, 33, 100] {
      let sub = dir.0.join(n.to_string());
      fs::create_dir(&sub).await.unwrap();
      for i in 0..n {
        fs::write(sub.join(i.to_string()), b"").await.unwrap();
      }
      let mut entries = fs::read_dir(&sub).await.unwrap();
      let mut names = Vec::new();
      while let Some(entry) = entries.next_entry().await.unwrap() {
        assert!(entry.file_type().await.unwrap().is_file());
        names.push(entry.file_name().into_string().unwrap().parse::<u32>().unwrap());
      }
      names.sort();
      assert_eq!(names, (0..n).collect::<Vec<_>>());
    }
    assert!(fs::try_exists(dir.0.join("100")).await.unwrap());
    assert!(fs::read_dir(dir.0.join("none")).await.is_err());
  });
}

/// More than the machine has threads, each waiting for the next one.
#[test]
fn blocking_closures_may_wait_for_later_ones() {
  run(async {
    let n = std::thread::available_parallelism().unwrap().get().min(200) + 20;
    let mut previous: Option<std::sync::mpsc::Sender<()>> = None;
    let mut tasks = Vec::new();
    for _ in 0..n {
      let (tx, rx) = std::sync::mpsc::channel();
      let wakes = previous.replace(tx);
      tasks.push(spawn_blocking(move || {
        rx.recv().unwrap();
        if let Some(wakes) = wakes {
          wakes.send(()).unwrap();
        }
      }));
    }
    spawn_blocking(move || previous.unwrap().send(()).unwrap()).await.unwrap();
    for task in tasks {
      task.await.unwrap();
    }
  });
}

#[test]
fn a_seek_ended_by_a_read_keeps_its_position() {
  use tokio::io::AsyncSeek;
  run(async {
    let path = std::env::temp_dir().join(format!("lion-seek-end-{}", std::process::id()));
    std::fs::write(&path, b"0123456789").unwrap();
    let mut file = File::open(&path).await.unwrap();
    std::fs::remove_file(path).unwrap();
    std::pin::Pin::new(&mut file).start_seek(SeekFrom::Start(5)).unwrap();
    assert_eq!(file.read_u8().await.unwrap(), b'5');
    let end = std::future::poll_fn(|cx| std::pin::Pin::new(&mut file).poll_complete(cx));
    assert_eq!(end.await.unwrap(), 5);
  });
}

/// A cancelled read had read ahead.
#[test]
fn set_len_forgets_what_was_read_ahead() {
  use std::future::Future;
  use std::task::{Context, Waker};
  run(async {
    let path = std::env::temp_dir().join(format!("lion-set-len-{}", std::process::id()));
    std::fs::write(&path, b"0123456789").unwrap();
    let options = std::fs::OpenOptions::new().read(true).write(true).open(&path).unwrap();
    std::fs::remove_file(path).unwrap();
    let mut file = File::from_std(options);
    for (len, expected) in [(7, &b"3456"[..]), (0, b"")] {
      file.seek(SeekFrom::Start(3)).await.unwrap();
      loop {
        let mut buf = [0; 10];
        let is_pending = {
          let mut read = std::pin::pin!(file.read(&mut buf));
          read.as_mut().poll(&mut Context::from_waker(Waker::noop())).is_pending()
        };
        if is_pending {
          break;
        }
        // It was so quick that nothing was cancelled.
        file.seek(SeekFrom::Start(3)).await.unwrap();
      }
      file.set_len(len).await.unwrap();
      let mut rest = Vec::new();
      file.read_to_end(&mut rest).await.unwrap();
      assert_eq!(rest, expected);
    }
  });
}
