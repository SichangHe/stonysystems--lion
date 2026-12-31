#![allow(unused_imports, unused_variables)]

mod cache;
#[cfg(verus_keep_ghost)]
mod example_run;
mod finishes;
mod layer;
mod program;

fn main() {
  let runtime = lion::runtime::Builder::new_multi_thread().worker_threads(2).build().unwrap();
  runtime.block_on(async {
    let (answers, gets) = program::start(100);
    answers.0.await.unwrap();
    gets.0.await.unwrap();
  });
}
