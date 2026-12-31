#!/bin/sh
set -eu
regular=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-retain.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Retained records failed ($1)" >&2; exit 1; }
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
/* The checked wrapper keeps one-byte entry snapshots. The only
   larger malloc calls in this fixture allocate the shared records. */
static int attempt;
static void *allocate(size_t n) {
    if (n > 1 && ++attempt == FAIL_CELL) return NULL;
    return acquired(malloc(n));
}
#define malloc(n) allocate(n)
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
#[derive(Copy)]
struct Flags { enabled: bool, limit: u64 }
#[derive(Copy)]
struct Failure { code: i64 }
struct Payload { bytes: Vec<u8>, tag: u64 }
struct State { n: u64 }
struct Holder {
    flags: Flags,
    data: Option<Shared<Payload>>,
    cell: Option<Shared<Mutex<State>>>,
}
fn fresh() -> Payload uses alloc {
    let mut bytes: Vec<u8> = vec_new();
    let ready: bool = vec_try_reserve(&mut bytes, 1);
    assert ready;
    vec_push(&mut bytes, 17);
    Payload { bytes: bytes, tag: 19 }
}
fn make(cfg: Flags, data: Payload) -> Result<Holder,Failure>
    uses alloc
    requires data.bytes.len() == 1
    ensures data.bytes.len() == 1
{
    let slot: Option<Shared<Mutex<State>>> = shared_try_new(Mutex::new(State { n: 3 }));
    let handle: Shared<Mutex<State>> = match slot {
        Some(x) => x,
        None => { return Err(Failure { code: -1 }); }
    };
    let slot2: Option<Shared<Payload>> = shared_try_new(data);
    let read: Shared<Payload> = match slot2 {
        Some(x) => x,
        None => { return Err(Failure { code: -2 }); }
    };
    Ok(Holder { flags: cfg, data: Some(read), cell: Some(handle) })
}
fn client(cfg: Flags, data: Payload) -> Result<Holder,Failure>
    uses alloc
    requires data.bytes.len() == 1
    ensures data.bytes.len() == 1
{
    if !cfg.enabled { return Err(Failure { code: -3 }); }
    let r: Result<Holder,Failure> = make(cfg, data);
    match r {
        Ok(x) => { return Ok(x); }
        Err(e) => { return Err(e); }
    }
}
fn same(source: &Holder) -> Option<Holder> {
    match source.cell {
        None => {}
        Some(a) => {
            match source.data {
                None => {}
                Some(b) => {
                    return Some(Holder { flags: source.flags, data: Some(shared_clone(&b)), cell: Some(shared_clone(&a)) });
                }
            }
        }
    }
    None
}
fn total(config: &Payload) -> u64 {
    if config.bytes.len() == 0 { return 0; }
    config.tag + (config.bytes[0] as u64)
}
fn value(h: &Holder) -> u64 uses thread {
    match h.cell {
        None => {}
        Some(c) => {
            match h.data {
                None => {}
                Some(x) => {
                    let a: u64 = total(&*x);
                    let b: u64 = c.with_lock(|s: &mut State| s.n);
                    return a + b + h.flags.limit;
                }
            }
        }
    }
    0
}
fn run(ok: bool) -> u64 uses thread, alloc {
    let cfg: Flags = Flags { enabled: ok, limit: 5 };
    let payload: Payload = fresh();
    let got: Result<Holder,Failure> = client(cfg, payload);
    match got {
        Ok(item) => {
            let duplicate: Option<Holder> = same(&item);
            match duplicate {
                Some(f) => { return value(&f); }
                None => { return 2; }
            }
        }
        Err(e) => { return 0; }
    }
}
fn main() uses alloc, thread, io {
    let success: u64 = run(true);
    let refused: u64 = run(false);
    assert refused == 0;
    print_uint(success);
}
MKT
cat > "$tmp/error" <<'MKT'
struct RawError { id: u8, status: i64 }
#[derive(Copy)]
enum Reason { Invalid, Timeout }
#[derive(Copy)]
struct Error { why: Reason, value: i64 }
fn raw(v: i64) -> Result<i64,RawError> {
    if v < 0 { return Err(RawError { id: 2, status: v }); }
    Ok(v)
}
fn map_error(e: RawError) -> Error {
    if e.id == 2 { return Error { why: Reason::Timeout, value: e.status }; }
    Error { why: Reason::Invalid, value: 0 }
}
fn mapped(v: i64) -> Result<i64,Error> {
    let x: Result<i64,RawError> = raw(v);
    let new_value: i64 = match x {
        Ok(z) => z,
        Err(e) => { return Err(map_error(e)); }
    };
    Ok(new_value)
}
fn main() {
    let r = mapped(-1);
    match r {
        Ok(_) => { assert false; }
        Err(e) => { assert e.why == Reason::Timeout && e.value == -1; }
    }
}
MKT
cat > "$tmp/loop" <<'MKT'
#[derive(Copy)]
struct Flag { first: u64, second: u32 }
struct State { closed: bool }
#[derive(Copy)]
struct Summary { total: u64 }
fn transfer(state: &mut State, data: Vec<u8>, word: u64, count: u32) -> Summary uses alloc {
    if state.closed { return Summary { total: 0 }; }
    Summary { total: (data.len() as u64) + word + (count as u64) }
}
fn run(rounds: u64) -> u64 uses alloc {
    let mut state: State = State { closed: false };
    let cfg = Flag { first: 5, second: 6 };
    let mut remaining = rounds;
    let mut total: u64 = 0;
    while remaining > 0
        invariant remaining <= rounds
        decreases remaining
    {
        let mut data: Vec<u8> = vec_new();
        let ok = vec_try_reserve(&mut data, 1);
        assert ok;
        vec_push(&mut data, 9);
        let out: Summary = transfer(&mut state, data, cfg.first, cfg.second);
        total += out.total;
        remaining -= 1;
    }
    total
}
fn main() uses alloc, io {
    let answer: u64 = run(3);
    print_uint(answer);
}
MKT

exercise() {
    "$tool" < "$tmp/$1" > "$tmp/client.c" || fail "compile $1"
    link
    out=$("$tmp/program") || fail "execution $1"
    [ "$out" = "$2" ] || fail "returned $out"
}
for tool in "$regular" "$checked"; do
    exercise loop 36
    exercise error ''
    exercise client 44
    for order in 1 2; do
        link -DFAIL_CELL=$order
        out=$("$tmp/program") || fail "allocation $order"
        [ "$out" = 0 ] || fail "allocation $order returned $out"
    done
done
sed 's/ensures data.bytes.len() == 1/ensures data.bytes.len() == 9/' "$tmp/client" > "$tmp/trap"
"$checked" < "$tmp/trap" > "$tmp/client.c" || fail "compile false postcondition"
link
rc=0
"$tmp/program" > "$tmp/log" 2>&1 || rc=$?
[ "$rc" = 101 ] || fail "unchecked postcondition"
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
reject client 's/let slot2:/let bad = data; let slot2:/'
reject client 's/shared_try_new(data);/shared_try_new(data); let use_after: u64 = data.tag;/'
reject client 's/shared_try_new(data);/shared_try_new(data); let third: Option<Shared<Payload>> = shared_try_new(data);/'
reject client 's/ = make(cfg, data);/ = make(cfg, data); let bad: u64 = data.tag;/'
reject client 's/ = client(cfg, payload);/ = client(cfg, payload); let again: Result<Holder,Failure> = client(cfg,payload);/'
reject client 's/ = make(cfg, data);/ = make(cfg, \&data);/'
reject client 's/Some(read), cell: Some(handle)/Some(handle), cell: Some(read)/'
reject client 's/Some(read), cell: Some(handle)/Some(read), cell: Some(read)/'
reject client 's/Some(shared_clone(\&a))/Some(a)/'
reject client 's/Some(shared_clone(\&b))/Some(b)/'
reject client 's/Some(shared_clone(\&b))/Some(shared_clone(\&a))/'
reject client 's/Some(shared_clone(\&a))/Some(shared_clone(\&b))/'
reject client 's/source: \&Holder/source: \&mut Holder/;s/same(\&item)/same(\&mut item)/'
reject client 's/source.flags/source.bad/'
reject client 's/Some(a) => {/Some(a) => { let taken: Holder = source;/'
reject client 's/let duplicate: Option<Holder> = same(\&item)/let duplicate: Option<Holder> = same(item)/'
reject client 's/fn same(source: \&Holder)/fn same(source: Holder)/;s/same(\&item)/same(item)/'
reject client 's/uses alloc$/uses io/'
reject error 's/Err(e) => { return Err(map_error(e)); }/Err(e) => { let bad: Error = map_error(e); return Err(map_error(e)); }/'
reject error 's/return Err(map_error(e));/let mapped: Error = map_error(e); let id: u8 = e.id; return Err(mapped);/'
reject error 's/return Err(map_error(e));/let mapped: Error = map_error(e); let twice: RawError = e; return Err(mapped);/'
reject error 's/return Err(map_error(e));/let old_error: RawError = e; return Err(map_error(e));/'
reject error 's/map_error(e)/map_error(\&e)/'
reject error 's/map_error(e)/map_error(e, e.id)/'
reject loop 's/, cfg.first, cfg.second)/, data.len() as u64, cfg.second)/'
reject loop 's/, cfg.first, cfg.second)/, cfg.first, data.len() as u32)/'
reject loop 's/total += out.total;/let use_after = data.len(); total += out.total;/'
reject loop 's/total += out.total;/let bad: Summary = transfer(\&mut state, data, cfg.first, cfg.second); total += out.total;/'
reject loop 's/, cfg.first, cfg.second)/, cfg.second, cfg.first)/'
reject loop 's/, cfg.first, cfg.second)/, cfg.missing, cfg.second)/'
reject loop 's/, cfg.first, cfg.second)/, cfg.first, cfg.missing)/'
reject loop 's/, cfg.first, cfg.second)/, cfg.first, cfg.second())/'
reject loop 's/let mut remaining/let mut data: Vec<u8> = vec_new(); let mut remaining/; /        let mut data: Vec<u8> = vec_new();/d'
echo "Retained records passed both builds, heap accounting, two allocation paths, a snapshot trap and $refused refusals."

