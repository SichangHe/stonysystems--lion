// How much do other programs disturb a pinned thread? One thread per CPU given; each repeats the same
// arithmetic for SECS and times every repeat. Prints per CPU: repeat time (p50, p99, p99.9, longest),
// share of wall time the thread was ready but not running (kernel's run_delay), and repeats done.
#define _GNU_SOURCE
#include <pthread.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>
#include <sys/syscall.h>
#define MAX 2000000
static double secs; static pthread_barrier_t bar;
typedef struct { int cpu; uint32_t *t; size_t n; double delay, wall; } W;
static uint64_t now(void){struct timespec s;clock_gettime(CLOCK_MONOTONIC,&s);return s.tv_sec*1000000000ull+s.tv_nsec;}
static uint64_t delay(void){char p[64],b[128];snprintf(p,64,"/proc/self/task/%ld/schedstat",syscall(SYS_gettid));
  FILE*f=fopen(p,"r");unsigned long long run,d=0;if(f){if(fgets(b,128,f))sscanf(b,"%llu %llu",&run,&d);fclose(f);}return d;}
static int cmp(const void*a,const void*b){uint32_t x=*(uint32_t*)a,y=*(uint32_t*)b;return (x>y)-(x<y);}
static void*work(void*a){W*w=a;cpu_set_t s;CPU_ZERO(&s);CPU_SET(w->cpu,&s);sched_setaffinity(0,sizeof s,&s);
  volatile uint64_t sink=0;uint64_t x=w->cpu+1;pthread_barrier_wait(&bar);
  uint64_t t0=now(),end=t0+(uint64_t)(secs*1e9),d0=delay(),a0=now();
  while(a0<end&&w->n<MAX){for(int i=0;i<40000;i++)x=x*6364136223846793005ull+1442695040888963407ull;sink=x;uint64_t b=now();w->t[w->n++]=b-a0;a0=b;}
  w->wall=a0-t0;w->delay=delay()-d0;(void)sink;return 0;}
int main(int c,char**v){secs=atof(v[1]);int n=c-2;W*w=calloc(n,sizeof*w);pthread_t*p=calloc(n,sizeof*p);pthread_barrier_init(&bar,0,n);
  for(int i=0;i<n;i++){w[i].cpu=atoi(v[i+2]);w[i].t=malloc(MAX*4);memset(w[i].t,0,MAX*4);pthread_create(&p[i],0,work,&w[i]);}
  puts("cpu p50_us p99_us p999_us max_us not_running_pct repeats");
  for(int i=0;i<n;i++){pthread_join(p[i],0);qsort(w[i].t,w[i].n,4,cmp);size_t m=w[i].n;
    printf("%d %.2f %.2f %.2f %.0f %.3f %zu\n",w[i].cpu,w[i].t[m/2]/1e3,w[i].t[m*99/100]/1e3,w[i].t[m*999/1000]/1e3,w[i].t[m-1]/1e3,100*w[i].delay/w[i].wall,m);}
}
