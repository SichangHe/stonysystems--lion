//! The standard streams: this program runs itself as the child.

use lion::io::{AsyncBufReadExt, AsyncReadExt, AsyncWriteExt, BufReader};
use lion::process::Command;
use std::process::Stdio;

/// Repeats its input in upper case until the end. Does nothing if run as a test.
#[lion::test]
async fn child() {
  if std::env::var_os("LION_STDIO_CHILD").is_none() {
    return;
  }
  let mut lines = BufReader::new(lion::io::stdin()).lines();
  let (mut stdout, mut stderr) = (lion::io::stdout(), lion::io::stderr());
  while let Some(line) = lines.next_line().await.unwrap() {
    stdout.write_all(format!("> {}\n", line.to_uppercase()).as_bytes()).await.unwrap();
    stdout.flush().await.unwrap();
  }
  stderr.write_all(b"> end\n").await.unwrap();
  stderr.flush().await.unwrap();
}

#[lion::test]
async fn a_program_talks_through_its_standard_streams() {
  let mut child = Command::new(std::env::current_exe().unwrap())
    .args(["--exact", "child", "--nocapture"])
    .env("LION_STDIO_CHILD", "1")
    .stdin(Stdio::piped())
    .stdout(Stdio::piped())
    .stderr(Stdio::piped())
    .spawn()
    .unwrap();
  let mut stdin = child.stdin.take().unwrap();
  let mut lines = BufReader::new(child.stdout.take().unwrap()).lines();
  for word in ["one", "two"] {
    stdin.write_all(format!("{word}\n").as_bytes()).await.unwrap();
    loop {
      let line = lines.next_line().await.unwrap().expect("the child ended early");
      if line.contains(&format!("> {}", word.to_uppercase())) {
        break;
      }
    }
  }
  drop(stdin);
  let mut errors = String::new();
  child.stderr.take().unwrap().read_to_string(&mut errors).await.unwrap();
  assert!(errors.contains("> end"));
  assert!(child.wait().await.unwrap().success());
}
