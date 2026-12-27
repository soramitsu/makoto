#!/bin/sh
# The launcher owns both captures until pthread_create succeeds.
# Account for each input allocation and both references to the job.
set -eu
regular=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-detached.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Detached task failed ($1)" >&2; exit 1; }
cat > "$tmp/worker" <<'MKT'
use std::task;
struct Board { count: u64 }
struct Target { key: Vec<u8>, parent: u64 }
fn put(b: &mut Board, n: u64) -> u64 {
    b.count = n;
    b.count
}
fn read(c: &Shared<Mutex<Board>>) -> u64 uses thread {
    let n: u64 = c.with_lock(|b: &mut Board| b.count);
    n
}
fn worker(cell: Shared<Mutex<Board>>, t: Target) uses thread, alloc {
    let n: u64 = t.key.len() as u64;
    let done: u64 = cell.with_lock(|b: &mut Board| put(&mut b, n));
    task_unpark(t.parent);
}
fn spawn_worker(mine: Shared<Mutex<Board>>, tc: Target) -> bool uses thread, alloc {
    let spawned: Result<Task<()>, AllocError> = task::spawn(move || worker(mine, tc));
    match spawned {
        Ok(h) => {
            task_detach(h);
            true
        }
        Err(_) => false,
    }
}
fn run(cell: &Shared<Mutex<Board>>) -> u64 uses alloc, thread {
    let mut k: Vec<u8> = vec_new();
    let valid: bool = vec_try_reserve(&mut k, 2);
    if !valid { return 3; }
    vec_push(&mut k, 1);
    vec_push(&mut k, 2);
    let mine: Shared<Mutex<Board>> = shared_clone(&cell);
    let me: u64 = task_current();
    let tc: Target = Target { key: k, parent: me };
    let ok: bool = spawn_worker(mine, tc);
    if !ok { return 0; }
    let parked: i64 = task_park(u64::MAX);
    assert parked == 0;
    read(&cell)
}
fn main() uses io, thread, alloc {
    let made: Option<Shared<Mutex<Board>>> = shared_try_new(Mutex::new(Board { count: 0 }));
    match made {
        Some(cell) => {
            let value: u64 = run(&cell);
            print_uint(value);
        }
        None => { print_uint(4); }
    }
}
MKT
cat > "$tmp/listener" <<'MKT'
use std::task;
fn receive(listener: i64, parent: u64, until: u64) -> i64 uses thread, net {
    task_unpark(parent);
    let child: i64 = os_accept(listener, until);
    if child < 0 { return child; }
    let wrote: i64 = os_send(child, b"o", 0, 1, until);
    let closed: i64 = os_net_close(child);
    if closed != 0 { return closed; }
    wrote
}
fn client(h: i64, port: i64, until: u64) -> u64 uses net, thread {
    let permit: i64 = task_park(until);
    assert permit == 0;
    let mut tries: usize = 0;
    let mut state: i64 = port;
    while state == port && tries < 200000
        decreases 200000 - tries
    {
        state = os_local_port(h);
        tries += 1;
    }
    assert state == -16;
    let conflict: i64 = os_accept(h, 0);
    assert conflict == -16;
    let busy: i64 = os_net_close(h);
    assert busy == -16;
    let peer: i64 = os_connect(b"127.0.0.1", 9, port as u16, 3000);
    assert peer > 0 && peer != h;
    let mut data = [0u8; 2];
    let got: i64 = os_recv(peer, &mut data, 0, 1, until);
    assert got == 1 && data[0] == 111 && data[1] == 0;
    let done: i64 = os_net_close(peer);
    assert done == 0;
    1
}
fn main() uses net, thread, time, alloc, io {
    let h: i64 = os_listen(b"127.0.0.1", 9, 0, 4);
    assert h > 0;
    let port: i64 = os_local_port(h);
    assert port > 0 && port <= 65535;
    let me: u64 = task_current();
    let now: i64 = os_steady_ms();
    let until: u64 = (now as u64) + 6000;
    match task::spawn(move || receive(h, me, until)) {
        Ok(job) => {
            let received: u64 = client(h, port, until);
            let sent: i64 = task_join(job);
            print_uint(received); print_uint(sent as u64);
        }
        Err(_) => { print_uint(0); }
    }
    let release: i64 = os_net_close(h);
    assert release == 0;
    let stale: i64 = os_net_close(h);
    assert stale == -9;
}
MKT
cat > "$tmp/monitor.c" <<'C'
#define _DARWIN_C_SOURCE
#define _DEFAULT_SOURCE
#define _POSIX_C_SOURCE 200809L
#include <pthread.h>
#include <stdatomic.h>
#include <stdlib.h>
#include <sched.h>
#include <unistd.h>
static _Atomic int live,finished;
static unsigned launches,detaches,allocations;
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
build() {
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" -std=c11 -pthread -Werror=return-type "$@" -o "$tmp/run"
}
expect() {
    output=$("$tmp/run") || fail "execution $1"
    [ "$output" = "$1" ] || fail "expected $1, got $output"
}
for tool in "$regular" "$checked"; do
    "$tool" < "$tmp/worker" > "$tmp/generated.c"
    for mode in 0 1 2 3; do
        build -DFAIL_AT="$mode" -DFAST=0 "$tmp/monitor.c"
        case $mode in
            0) expect 2 ;;
            1) expect 4 ;;
            *) expect 0 ;;
        esac
    done
    # The child returns before the launcher can detach it.
    build -DFAIL_AT=0 -DFAST=1 "$tmp/monitor.c"
    expect 2
    "$tool" < "$tmp/listener" > "$tmp/socket.c"
    build "$tmp/socket.c"
    expect 11
done
refused=0
reject() {
    sed "$2" "$tmp/$1" > "$tmp/case"
    if cmp -s "$tmp/$1" "$tmp/case"; then fail "unchanged $2"; fi
    for tool in "$regular" "$checked"; do
        rc=0
        "$tool" < "$tmp/case" > "$tmp/error.c" 2> "$tmp/errors" || rc=$?
        [ "$rc" = 1 ] || fail "missed $2"
    done
    refused=$((refused+1))
}
reject worker 's/task_detach(h);/task_detach(h); task_detach(h);/'
reject worker 's/task_detach(h);/task_join(h);/'
reject worker 's/task_detach(h);/task_detach(mine);/'
reject worker 's/task_detach(h);/if true { task_detach(h); }/'
reject worker 's/task_detach(h);/return true; task_detach(h);/'
reject worker '/task_detach(h);/d'
reject worker 's/Ok(h)/Ok(_)/'
reject worker 's/Err(_)/Err(h)/'
reject worker 's/Err(_) => false/Err(_) => task_detach(h)/'
reject worker 's/Result<Task<()>, AllocError>/Result<Task<u64>, AllocError>/'
reject worker 's/Result<Task<()>, AllocError>/Result<Task<()>, u8>/'
reject worker 's/worker(mine, tc)/worker(tc, mine)/'
reject worker 's/worker(mine, tc)/worker(mine, mine)/'
reject worker 's/worker(mine, tc)/worker(\&mine, tc)/'
reject worker 's/worker(mine, tc)/worker(mine, \&tc)/'
reject worker 's/spawn(move ||/spawn(||/'
reject worker 's/uses thread, alloc {/uses alloc {/'
reject worker 's/uses thread, alloc {/uses thread {/'
reject worker 's/let ok: bool = spawn_worker(mine, tc);/let ok: bool = spawn_worker(mine, tc); let i = tc.key.len();/'
reject worker 's/let ok: bool = spawn_worker(mine, tc);/let ok: bool = spawn_worker(mine, tc); let i = read(\&mine);/'
reject worker 's/let ok: bool = spawn_worker(mine, tc);/let ok: bool = spawn_worker(\&mine, tc);/'
reject worker 's/fn worker(cell: Shared/fn worker(cell: \&Shared/'
reject worker 's/fn worker(cell: Shared<Mutex<Board>>, t: Target)/fn worker(cell: Shared<Mutex<Board>>, t: \&Target)/'
reject worker 's/fn worker(/fn task_detach(x: u64) {} fn worker(/'
reject listener 's/uses net, thread, time, alloc, io/uses thread, time, alloc, io/'
reject listener 's/uses thread, net {/uses thread, net, io {/'
reject listener 's/uses thread, net {/uses thread, net, fs {/'
reject listener 's/uses thread, net {/uses thread, net, rand {/'
echo "Detached launches passed, including early completion, three allocation or launch failures, socket contention and $refused refusals."

