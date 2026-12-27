#!/bin/sh
# Run the complete Tokio oneshot and wait modules, including both test
# functions and every example from the pinned spec files.
set -eu
regular=$1
checked=$2
catalog=$3
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-oneshot.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "One-shot channel failed ($1)" >&2; exit 1; }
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
mod oneshot;
mod wait;
use oneshot::OneReceiver;
use oneshot::OneSender;
use oneshot::OneError;
use wait::WaitError;
fn packet() -> Vec<u8> uses alloc {
    let mut data: Vec<u8> = vec_new();
    let space = vec_try_reserve(&mut data, 2);
    if space { vec_extend_from_slice(&mut data, b"ab"); }
    data
}
fn main() uses io, alloc, thread, time {
    let created: Result<OneReceiver, WaitError> = oneshot::oneshot(1);
    match created {
        Ok(receiver) => {
            let timed: Result<Vec<u8>, WaitError> = receiver.wait(1);
            match timed {
                Ok(_) => print_uint(99),
                Err(timeout) => print_uint(timeout.kind as u64),
            }
            let tx_result: Result<OneSender, WaitError> = receiver.sender();
            match tx_result {
                Ok(sender) => {
                    let sent: Result<(), OneError> = sender.send(packet());
                    match sent {
                        Ok(_) => print_uint(0),
                        Err(failed) => {
                            print_uint(failed.kind as u64);
                            print_uint(failed.value.len() as u64);
                            print_uint(failed.value[1] as u64);
                        }
                    }
                }
                Err(impossible) => print_uint(99),
            }
            let dropped: bool = receiver.close();
            if dropped { print_uint(1); } else { print_uint(0); }
        }
        Err(error) => print_uint(error.kind as u64),
    }
    println();
}
MKT
{
    for tag in file spec; do
        ext=.mkt
        if [ "$tag" = spec ]; then ext=.spec.mkt; fi
        for name in oneshot wait; do
            printf '\n#%s %s\n' "$tag" "$name"
            cat "$catalog/tokio/src/$name$ext"
        done
    done
} > "$tmp/modules"
[ "$(grep -c '^example ' "$tmp/modules")" -eq 34 ] || fail examples
[ "$(grep -c '^#\[test\]' "$tmp/modules")" -eq 2 ] || fail tests
cat "$tmp/root" "$tmp/modules" > "$tmp/large"
sed 's/oneshot::oneshot(1)/oneshot::oneshot(2)/' "$tmp/root" > "$tmp/pending"
sed '/let dropped: bool = receiver.close();/d; /match tx_result {/i\
            let dropped: bool = receiver.close();
' "$tmp/root" > "$tmp/closed"
for name in pending closed; do cat "$tmp/modules" >> "$tmp/$name"; done
run() {
    link
    out=$("$tmp/program") || fail "$1 cleanup"
    [ "$out" = "$2" ] || fail "$1 ($out)"
}
for compiler in "$regular" "$checked"; do
    "$compiler" < "$tmp/large" > "$tmp/client.c" || fail original
    run "timeout, oversized send and returned bytes" 252980
    link -DFAIL_CELL
    out=$("$tmp/program") || fail "allocation cleanup"
    [ "$out" = 4 ] || fail "allocation failure"
    link -DMAKOTO_TEST
    out=$("$tmp/program") || fail "original checks"
    [ "$out" = '5
7
0
4
1
210020011220' ] || fail "original order"
    for item in a_value_is_handed_over_once waiters_grant_in_arrival_order; do
        grep -Eq "^f_[0-9]+_$item\\(\\);" "$tmp/client.c" || fail "$item"
    done
    if [ "$compiler" = "$checked" ]; then
        [ "$(grep -c '^m_bool admitted=1;' "$tmp/client.c")" -eq 34 ] || fail coverage
    fi
    "$compiler" < "$tmp/pending" > "$tmp/client.c" || fail pending
    run "close with undelivered bytes" 201
    "$compiler" < "$tmp/closed" > "$tmp/client.c" || fail closed
    run "send after receiver close" 212980
done

