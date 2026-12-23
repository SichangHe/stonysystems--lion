//! A task that always finds something ready still lets the others run.

use lion_executor::{coop, spawn, Runtime};
use lion_utility::net::UdpSocket;
use lion_utility::sync::{mpsc, Mutex, Notify, Semaphore};
use lion_utility::time::{sleep, timeout, Duration};
use std::future::Future;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::Arc;

/// Repeats `operation` until another task has run.
fn gives_way<F: Future<Output = ()> + Send>(operation: impl Fn() -> F + Send + 'static) {
  Runtime::new().unwrap().block_on(async move {
    let other_ran = Arc::new(AtomicBool::new(false));
    let flag = other_ran.clone();
    let greedy = async move {
      for _ in 0..10_000 {
        if flag.load(Ordering::Relaxed) {
          return true;
        }
        operation().await;
      }
      false
    };
    let greedy = spawn(async move { greedy.await });
    spawn(async move { other_ran.store(true, Ordering::Relaxed) });
    assert!(greedy.await.unwrap());
  });
}

#[test]
fn ready_operations_give_way() {
  let semaphore = Arc::new(Semaphore::new(1));
  gives_way(move || { let s = semaphore.clone(); async move { drop(s.acquire().await) } });
  let mutex = Arc::new(Mutex::new(()));
  gives_way(move || { let m = mutex.clone(); async move { drop(m.lock().await) } });
  let notify = Arc::new(Notify::new());
  gives_way(move || { let n = notify.clone(); async move { n.notify_one(); n.notified().await } });
  gives_way(|| async {
    let (tx, mut rx) = mpsc::channel(1);
    tx.send(1).await.unwrap();
    assert_eq!(rx.recv().await, Some(1));
  });
  gives_way(|| sleep(Duration::ZERO));
  gives_way(coop::consume_budget);
}

#[test]
#[cfg_attr(miri, ignore = "Miri has no UDP")]
fn ready_sockets_give_way() {
  let std_socket = std::net::UdpSocket::bind("127.0.0.1:0").unwrap();
  let address = std_socket.local_addr().unwrap();
  let socket = Arc::new(std::sync::OnceLock::new());
  gives_way(move || {
    let (socket, std_socket) = (socket.clone(), std_socket.try_clone().unwrap());
    async move {
      let socket = socket.get_or_init(|| UdpSocket::from_std(std_socket).unwrap());
      socket.send_to(b"x", address).await.unwrap();
      socket.recv_from(&mut [0; 1]).await.unwrap();
    }
  });
}

#[test]
fn a_timeout_ends_a_greedy_future() {
  Runtime::new().unwrap().block_on(async {
    let greedy = async { loop { coop::consume_budget().await } };
    assert!(timeout(Duration::from_millis(5), greedy).await.is_err());
  });
}

/// Futures that wait cost nothing, so that a join of many polls them all.
#[test]
fn waiting_costs_no_budget() {
  Runtime::new().unwrap().block_on(async {
    let mut sleeps: Vec<_> = (0..500).map(|_| Box::pin(sleep(Duration::from_millis(5)))).collect();
    let all = std::future::poll_fn(|cx| {
      sleeps.retain_mut(|sleep| sleep.as_mut().poll(cx).is_pending());
      if sleeps.is_empty() { std::task::Poll::Ready(()) } else { std::task::Poll::Pending }
    });
    timeout(Duration::from_secs(20), all).await.unwrap();
  });
}

#[test]
fn unconstrained_has_no_budget() {
  Runtime::new().unwrap().block_on(async {
    coop::unconstrained(async {
      for _ in 0..1000 {
        assert!(coop::has_budget_remaining());
        coop::consume_budget().await;
      }
    })
    .await;
    assert!(coop::has_budget_remaining());
  });
}
