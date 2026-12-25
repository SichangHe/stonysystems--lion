// One thread on each CPU given, that does nothing but `pause`, so that Linux puts other programs elsewhere. Build: gcc -O2 -pthread
#define _GNU_SOURCE
#include <pthread.h>
#include <sched.h>
#include <stdlib.h>
#include <sys/prctl.h>
#include <signal.h>
static void *spin(void *cpu) {
  cpu_set_t s; CPU_ZERO(&s); CPU_SET((long)cpu, &s); if (sched_setaffinity(0, sizeof s, &s)) abort();
  for (;;) __builtin_ia32_pause();
}
int main(int n, char **a) {
  prctl(PR_SET_PDEATHSIG, SIGKILL);
  pthread_t t; for (int i = 1; i < n; i++) pthread_create(&t, 0, spin, (void *)atol(a[i]));
  pthread_join(t, 0);
}
