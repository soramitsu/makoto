#!/bin/sh
# Local clients of the original mpsc and wait modules, including
# both test functions and all examples from their pinned spec files.
set -eu
regular=$1
checked=$2
catalog=$3
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-mpsc.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "MPSC failed ($1)" >&2; exit 1; }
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

cat > "$tmp/root" <<'MKT'
mod mpsc;
mod wait;
use mpsc::Receiver;
use mpsc::Sender;
use mpsc::SendError;
use wait::WaitError;
fn packet(data: &[u8]) -> Vec<u8> uses alloc {
    let mut v: Vec<u8> = vec_new();
    let room: bool = vec_try_reserve(&mut v, data.len());
    if room { vec_extend_from_slice(&mut v, &data); }
    v
}
fn main() uses io, alloc, thread, time {
    let made: Result<Receiver, WaitError> = mpsc::channel(2);
    match made {
        Ok(rx) => {
            let created: Result<Sender, WaitError> = rx.sender();
            match created {
                Ok(tx) => {
                    let none: Result<Vec<u8>, WaitError> = rx.try_recv();
                    match none {
                        Ok(items) => print_uint(99),
                        Err(e) => print_uint(e.kind as u64),
                    }
                    let first: Result<(), SendError> = tx.send(packet(b"A"), 1);
                    let second: Result<(), SendError> = tx.try_send(packet(b"BC"));
                    let full: Result<(), SendError> = tx.send(packet(b"D"), 1);
                    match full {
                        Ok(_) => print_uint(99),
                        Err(e) => { print_uint(e.kind as u64); print_uint(e.msg[0] as u64); }
                    }
                    let receive: Result<Vec<u8>, WaitError> = rx.try_recv();
                    match receive {
                        Ok(data) => print_uint(data[0] as u64),
                        Err(e) => print_uint(99),
                    }
                    let copied: Result<Sender, WaitError> = tx.clone();
                    match copied {
                        Ok(other) => {
                            let third: Result<(), SendError> = other.send(packet(b"E"), 1);
                            let initial: bool = other.close();
                            print_uint(if initial { 1 } else { 0 });
                        }
                        Err(e) => print_uint(99),
                    }
                    let closed: bool = tx.close();
                    print_uint(if closed { 1 } else { 0 });
                }
                Err(e) => print_uint(99),
            }
            let after: Result<Vec<u8>, WaitError> = rx.recv(1);
            match after {
                Ok(data) => { print_uint(data[0] as u64); print_uint(data[1] as u64); }
                Err(e) => print_uint(99),
            }
            let dropped: u64 = rx.close();
            print_uint(dropped);
        }
        Err(e) => print_uint(e.kind as u64),
    }
}
MKT
{
    for tag in file spec; do
        ext=.mkt
        if [ "$tag" = spec ]; then ext=.spec.mkt; fi
        for name in mpsc wait; do
            printf '\n#%s %s\n' "$tag" "$name"
            cat "$catalog/tokio/src/$name$ext"
        done
    done
} >> "$tmp/root"
[ "$(grep -c '^example ' "$tmp/root")" -eq 40 ] || fail examples
[ "$(grep -c '^#\[test\]' "$tmp/root")" -eq 2 ] || fail tests
for compiler in "$regular" "$checked"; do
    "$compiler" < "$tmp/root" > "$tmp/client.c" || fail compile
    link
    out=$("$tmp/program") || fail cleanup
    [ "$out" = 7268650166671 ] || fail "empty, timeout, recovered payload, FIFO, clone, close and drain ($out)"
    link -DFAIL_CELL
    out=$("$tmp/program") || fail "allocation cleanup"
    [ "$out" = 4 ] || fail "allocation failure"
    link -DMAKOTO_TEST
    out=$("$tmp/program") || fail "original checks"
    [ "$out" = '6 5
2
3
3
1
210020011220' ] || fail "original order"
    for item in messages_arrive_in_order_and_fill_up_to_the_capacity waiters_grant_in_arrival_order; do
        grep -Eq "^f_[0-9]+_$item\\(\\);" "$tmp/client.c" || fail "$item"
    done
done
[ "$(grep -c '^m_bool admitted=1;' "$tmp/client.c")" -eq 40 ] || fail coverage
cat > "$tmp/queue" <<'MKT'
struct Counts { cap: u64, used: u64, held: u64 } invariant |s| s.used + s.held <= s.cap
struct Holder { counts: Counts, entries: Vec<Vec<u8>> }
fn push(q: &mut Vec<Vec<u8>>, msg: Vec<u8>) -> Option<Vec<u8>> uses alloc {
    if q.len() >= vec_capacity(&q) {
        let room: bool = vec_try_reserve(&mut q, 1);
        if !room { return Some(msg); }
    }
    if q.len() < vec_capacity(&q) {
        vec_push(&mut q, msg);
        return None;
    }
    Some(msg)
}
fn pop(q: &mut Vec<Vec<u8>>) -> Option<Vec<u8>> {
    if q.len() == 0 { return None; }
    let v: Vec<u8> = vec_remove(&mut q, 0);
    Some(v)
}
fn drain(s: &mut Holder) -> u64 {
    let empty: Vec<Vec<u8>> = vec_new();
    let left: Vec<Vec<u8>> = mem_replace(&mut s.entries, empty);
    left.len() as u64
}
fn main() uses io, alloc {
    let mut data: Vec<Vec<u8>> = vec_new();
    let room: bool = vec_try_reserve(&mut data, 2);
    let mut a: Vec<u8> = vec_new();
    let reserved: bool = vec_try_reserve(&mut a, 1);
    vec_push(&mut a, 34);
    vec_push(&mut data, a);
    let mut b: Vec<u8> = vec_new();
    let allocated: bool = vec_try_reserve(&mut b, 1);
    vec_push(&mut b, 75);
    let pushed: Option<Vec<u8>> = push(&mut data, b);
    match pushed { Some(e) => print_uint(99), None => print_uint(1), }
    let mut holder: Holder = Holder { counts: Counts { cap: 3, used: 2, held: 1 }, entries: data };
    let popped: Option<Vec<u8>> = pop(&mut holder.entries);
    match popped { Some(v) => print_uint(v[0] as u64), None => print_uint(99), }
    print_uint(drain(&mut holder));
    print_uint(drain(&mut holder));
}
MKT
for compiler in "$regular" "$checked"; do
    "$compiler" < "$tmp/queue" > "$tmp/client.c" || fail transfers
    link
    out=$("$tmp/program") || fail "queue cleanup"
    [ "$out" = 13410 ] || fail "removal, transfer and drain"
done
fault() {
    sed "$1" "$tmp/queue" > "$tmp/invalid"
    if cmp -s "$tmp/invalid" "$tmp/queue"; then fail "no change $1"; fi
    for compiler in "$regular" "$checked"; do
        "$compiler" < "$tmp/invalid" > "$tmp/client.c" || fail "compile $1"
        link
        rc=0
        "$tmp/program" > "$tmp/out" 2> "$tmp/err" || rc=$?
        [ "$rc" -eq 101 ] || fail "runtime check $1"
    done
}
fault 's/used: 2/used: 3/'
fault 's/cap: 3, used: 2/cap: 18446744073709551615, used: 18446744073709551615/'
fault 's/vec_remove(\&mut q, 0)/vec_remove(\&mut q, 2)/'
fault 's/vec_try_reserve(\&mut data, 2)/vec_try_reserve(\&mut data, 0)/'
rejects=0
reject() {
    sed "$1" "$tmp/queue" > "$tmp/invalid"
    if cmp -s "$tmp/invalid" "$tmp/queue"; then fail "no change $1"; fi
    for compiler in "$regular" "$checked"; do
        rc=0
        "$compiler" < "$tmp/invalid" > "$tmp/bad.c" 2> "$tmp/err" || rc=$?
        [ "$rc" -eq 1 ] || fail "missed refusal $1"
    done
    rejects=$((rejects + 1))
}
reject 's/held: u64/held: u32/'
reject 's/held: u64/pub held: u64/'
reject 's/held: u64/held: u64, spare: u64/'
reject 's/s.used + s.held/s.used + s.used/'
reject 's/s.used + s.held/s.used - s.held/'
reject 's/s.used + s.held/s.used + 1/'
reject 's/s.used + s.held/s.used + s.missing/'
reject 's/s.used + s.held/s.used + other.held/'
reject 's/s.held <= s.cap/s.held <= s.used/'
reject 's/s.held <= s.cap/s.held <= s.invalid/'
reject 's/s.held <= s.cap/s.held < s.cap/'
reject 's/Vec<Vec<u8>>/Vec<Vec<u64>>/g'
reject 's/Vec<Vec<u8>>/Vec<Vec<Vec<u8>>>/g'
reject 's/Vec<Vec<u8>>/Vec<Vec<u8>/g'
reject 's/struct Holder/#[derive(Copy)] struct Holder/'
reject 's/fn pop(q: \&mut Vec/fn pop(q: \&Vec/'
reject 's/let mut data/let data/'
reject 's/let mut holder/let holder/'
reject 's/let mut holder/let alias: Vec<Vec<u8>> = data; let mut holder/'
reject 's/let popped:/let alias: Vec<Vec<u8>> = holder.entries; let popped:/'
reject 's/let popped:/let alias: \&mut Vec<Vec<u8>> = \&mut holder.entries; let popped:/'
reject 's/let popped:/let count = data.len(); let popped:/'
reject 's/pop(\&mut holder.entries)/pop(\&mut holder.counts)/'
reject 's/pop(\&mut holder.entries)/pop(\&mut holder.unknown)/'
reject 's/pop(\&mut holder.entries)/pop(\&holder.entries)/'
reject 's/vec_remove(\&mut q, 0)/vec_remove(\&q, 0)/'
reject 's/vec_remove(\&mut q, 0)/vec_remove(\&mut q, 0u8)/'
reject 's/let v: Vec<u8> = vec_remove/let v: u8 = vec_remove/'
reject 's/let v: Vec<u8> = vec_remove/vec_remove(\&mut q, 0); let v: Vec<u8> = vec_remove/'
reject 's/vec_push(\&mut data, a);/vec_push(\&mut data, a); vec_push(\&mut data, a);/'
reject 's/vec_push(\&mut data, a);/vec_push(\&mut data, a); print_uint(a.len() as u64);/'
reject 's/vec_push(\&mut data, a);/vec_push(\&mut data, \&a);/'
reject 's/vec_push(\&mut data, a);/vec_push(\&mut data, 1);/'
reject 's/vec_push(\&mut data, a);/vec_extend_from_slice(\&mut data, \&a);/'
reject 's/vec_push(\&mut q, msg);/vec_push(\&mut q, msg); let seen: usize = msg.len();/'
reject 's/vec_push(\&mut q, msg);/vec_push(\&mut q, msg); return Some(msg);/'
reject 's/let mut holder/let prior = b.len(); let mut holder/'
reject 's/fn push(q: \&mut/fn push(q: \&/'
reject 's/mem_replace(\&mut s.entries/mem_replace(\&s.entries/'
reject 's/mem_replace(\&mut s.entries/mem_replace(\&mut s.counts/'
reject 's/left.len() as u64/empty.len() as u64/'
reject 's/fn main() uses io, alloc/fn main() uses io/'
echo "MPSC and wait passed 2 original tests, 40 proposals, client operations, 4 runtime checks and $rejects refusals."
