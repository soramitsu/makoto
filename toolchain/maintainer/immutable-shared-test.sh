#!/bin/sh
set -eu
regular=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-share.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Immutable shared records failed ($1)" >&2; exit 1; }
link() {
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" -std=c11 -Werror=return-type -pthread "$@" "$tmp/monitor.c" -o "$tmp/program"
}
# Observe storage transfers through the allocator boundary. Real heap
# calls still run in every case except the injected cell allocation failure.
cat > "$tmp/monitor.c" <<'C'
#define _DARWIN_C_SOURCE
#define _DEFAULT_SOURCE
#define _POSIX_C_SOURCE 200809L
#include <stdatomic.h>
#include <stdlib.h>
static _Atomic long owners;
static void *acquired(void *p) { if(p) ++owners; return p; }
static void *grow(void *p, size_t n) {
    if(!p) return acquired(realloc(NULL,n));
    if(!n) abort();
    return realloc(p,n);
}
static void release(void *p) { if(p) --owners; free(p); }
#ifdef FAIL_CELL
#define malloc(n) ((void *)0)
#else
#define malloc(n) acquired(malloc(n))
#endif
#define calloc(n,size) acquired(calloc(n,size))
#define realloc(p,n) grow(p,n)
#define free(p) release(p)
#define main client_main
#include "client.c"
#undef main
int main(int argc, char **argv) {
    int rc=client_main(argc,argv);
    zfinish();
    return owners ? 42 : rc;
}
C
cat > "$tmp/client" <<'MKT'
struct Config { bytes: Vec<u8>, limit: u64 }
struct Holder { config: Option<Shared<Config>> }
fn payload() -> Config uses alloc {
    let mut bytes: Vec<u8> = vec_new();
    let ready: bool = vec_try_reserve(&mut bytes, 1);
    assert ready;
    vec_push(&mut bytes, 17);
    Config { bytes: bytes, limit: 100 }
}
fn value(item: &Config) -> u64 {
    if item.bytes.len() == 0 { return 0; }
    item.limit + (item.bytes[0] as u64)
}
fn retain(source: &Shared<Config>) -> Holder {
    Holder { config: Some(shared_clone(&source)) }
}
fn see(holder: &Holder) -> u64 {
    match holder.config {
        Some(c) => { return value(&*c); }
        None => { return 0; }
    }
}
fn main() uses alloc, io {
    let data: Config = payload();
    let made: Option<Shared<Config>> = shared_try_new(data);
    match made {
        Some(first) => {
            let another: Shared<Config> = shared_clone(&first);
            let holder: Holder = retain(&another);
            let n: u64 = see(&holder);
            assert n == 117;
            print_uint(n);
        }
        None => { print_uint(0); }
    }
}
MKT
cat > "$tmp/mixed" <<'MKT'
#[derive(Copy)]
struct Count { n: u64 }
fn value(v: &Count) -> u64 { v.n }
fn locked(c: &Shared<Mutex<Count>>) -> u64 uses thread {
    let v: u64 = c.with_lock(|s: &mut Count| s.n);
    v
}
fn read(c: &Shared<Count>) -> u64 { value(&*c) }
fn run() -> u64 uses thread, alloc {
    let x: Count = Count { n: 19 };
    let slot: Option<Shared<Count>> = shared_try_new(x);
    let first: Shared<Count> = match slot {
        Some(v) => v,
        None => { return 0; }
    };
    let cell: Option<Shared<Mutex<Count>>> = shared_try_new(Mutex::new(Count { n: 12 }));
    let second: Shared<Mutex<Count>> = match cell {
        Some(v) => v,
        None => { return 0; }
    };
    let a: u64 = read(&first);
    let b: u64 = locked(&second);
    a + b
}
fn main() uses io, thread, alloc {
    let value: u64 = run();
    print_uint(value);
}
MKT

exercise() {
    "$tool" < "$tmp/$1" > "$tmp/client.c" || fail "compile $1"
    link
    out=$("$tmp/program") || fail "execution $1"
    [ "$out" = "$2" ] || fail "returned $out"
    link -DFAIL_CELL
    out=$("$tmp/program") || fail "allocation $1"
    [ "$out" = 0 ] || fail "allocation returned $out"
}
for tool in "$regular" "$checked"; do
    exercise client 117
    exercise mixed 31
done
refused=0
reject() {
    sed "$2" "$tmp/$1" > "$tmp/case"
    if cmp -s "$tmp/$1" "$tmp/case"; then fail "no match $2"; fi
    for tool in "$regular" "$checked"; do
        rc=0
        "$tool" < "$tmp/case" > "$tmp/client.c" 2> "$tmp/err" || rc=$?
        [ "$rc" = 1 ] || fail "accepted $2"
    done
    refused=$((refused+1))
}
reject client 's/uses alloc, io/uses io/'
reject client 's/let data:/let mut data:/;s/shared_try_new(data)/shared_try_new(\&mut data)/'
reject client 's/shared_try_new(data)/shared_try_new(\&data)/'
reject client 's/shared_try_new(data)/shared_try_new(data, data)/'
reject client 's/shared_try_new(data)/shared_try_new(Mutex::new(data))/'
reject client 's/shared_try_new(data);/shared_try_new(data); let bad: u64 = value(\&data);/'
reject client 's/shared_try_new(data);/shared_try_new(data); let again: Option<Shared<Config>> = shared_try_new(data);/'
reject client 's/let another:/let mut another:/'
reject client 's/shared_clone(\&first)/first/'
reject client 's/shared_clone(\&first)/shared_clone(first)/'
reject client 's/shared_clone(\&first)/shared_clone(\&mut first)/'
reject client 's/shared_clone(\&source)/shared_clone(\&source, \&source)/'
reject client 's/Some(shared_clone(\&source))/Some(source)/'
reject client 's/value(\&\*c)/value(\&c)/'
reject client 's/value(\&\*c)/value(\&mut *c)/'
reject client 's/value(\&\*c)/value(\&**c)/'
reject client 's/value(\&\*c)/value(\&*c.bytes)/'
reject client 's/value(\&\*c)/value(*c)/'
reject client 's/Option<Shared<Config>> }/Option<Shared<Mutex<Config>>> }/'
reject client 's/struct Holder/#[derive(Copy)] struct Holder/'
reject client 's/Shared<Config>/Shared<\&Config>/g'
reject client 's/Shared<Config>/Shared<Vec<u8>>/g'
reject client 's/Shared<Config>/Shared<Shared<Config>>/g'
reject client 's/struct Config/#[linear] struct Config/'
reject mixed 's/value(v: \&Count)/value(v: \&mut Count)/'
reject mixed 's/value(\&\*c)/value(\&mut *c)/;s/value(v: \&Count)/value(v: \&mut Count)/'
reject mixed 's/let a: u64 = read(\&first)/let a: u64 = locked(\&first)/'
reject mixed 's/let b: u64 = locked(\&second)/let b: u64 = read(\&second)/'
reject mixed 's/let b: u64 = locked(\&second)/let b: u64 = value(\&*second)/'
reject mixed 's/let a: u64 = read(\&first)/let a: u64 = first.with_lock(|c: \&mut Count| c.n)/'
reject mixed 's/let a: u64 = read(\&first);/let fake: Shared<Mutex<Count>> = shared_clone(\&first); let a: u64 = locked(\&fake);/'
reject mixed 's/let b: u64 = locked(\&second);/let fake: Shared<Count> = shared_clone(\&second); let b: u64 = read(\&fake);/'
reject mixed 's/shared_try_new(x)/shared_try_new(Mutex::new(x))/'
reject mixed 's/shared_try_new(Mutex::new(Count { n: 12 }))/shared_try_new(Count { n: 12 })/'
reject mixed 's/let second: Shared<Mutex<Count>>/let second: Shared<Count>/;s/locked(\&second)/read(\&second)/'
echo "Immutable shares passed both modes, allocation failures, heap accounting, mutex isolation and $refused refusals."

