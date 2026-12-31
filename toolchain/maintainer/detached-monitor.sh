#!/bin/sh
# Observe the lifetime of a single detached task across the host API.
# Count allocations on both threads and wait for cleanup before exit.
set -eu
cat <<'C'
#define _DARWIN_C_SOURCE
#define _DEFAULT_SOURCE
#define _POSIX_C_SOURCE 200809L
#include <pthread.h>
#include <stdatomic.h>
#include <stdlib.h>
#include <sched.h>
#include <unistd.h>
static _Atomic int live,finished;
static _Atomic unsigned launches,detaches,allocations;
static void *watch(void *p) { if(p) ++live; return p; }
static void *allocate(size_t n) {
    if(++allocations==FAIL_AT)return NULL;
    return watch(malloc(n));
}
static void *resize(void *p,size_t n) {
    if(!p)return watch(realloc(NULL,n));
    if(!n)abort();
    return realloc(p,n);
}
static void drop(void *p) { if(p) --live; free(p); }
static void *(*worker)(void *);
static void *entered(void *arg) {
    void *value=worker(arg);
    finished=1;
    return value;
}
static int launch(pthread_t *t,const pthread_attr_t *attr,void *(*f)(void *),void *arg) {
    if(launches++) abort();
    if(FAIL_AT==3)return 1;
    worker=f;
    int rc=pthread_create(t,attr,entered,arg);
    if(!rc && FAST)while(!finished)sched_yield();
    return rc;
}
static int detach(pthread_t t) {
    if(detaches++)abort();
    return pthread_detach(t);
}
#define malloc(n) allocate(n)
#define calloc(n,w) watch(calloc(n,w))
#define realloc(p,n) resize(p,n)
#define free(p) drop(p)
#define pthread_create launch
#define pthread_detach detach
#define main client_main
#include "generated.c"
#undef main
int main(int argc,char **argv) {
    alarm(10);
    int rc=client_main(argc,argv);
    if(!FAIL_AT)while(!finished)sched_yield();
    zfinish();
    if(live || detaches!=(!FAIL_AT) || launches!=(FAIL_AT==0 || FAIL_AT==3))return 42;
    return rc;
}
C
