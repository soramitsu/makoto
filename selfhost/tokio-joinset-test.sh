#!/bin/sh
# Local clients of the original joinset and wait modules, including
# both test functions and all examples from their pinned spec files.
set -eu
regular=$1
checked=$2
catalog=$3
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-joinset.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "JoinSet failed ($1)" >&2; exit 1; }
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
mod joinset;
mod wait;
use joinset::JoinSet;
use joinset::Slot;
use wait::WaitError;
fn main() uses io, alloc, thread, time {
    let made: Result<JoinSet, WaitError> = joinset::join_set(1);
    match made {
        Ok(set) => {
            let first: Result<Slot, WaitError> = set.admit(1);
            match first {
                Ok(slot) => {
                    let id: u64 = slot.id();
                    print_uint(id);
                    let timeout: Result<Slot, WaitError> = set.admit(1);
                    match timeout {
                        Ok(extra) => {
                            let done: bool = extra.finish(1);
                            print_uint(99);
                        }
                        Err(e) => print_uint(e.kind as u64),
                    }
                    let early: Result<Vec<u64>, WaitError> = set.join_all(1);
                    match early {
                        Ok(r) => print_uint(99),
                        Err(e) => print_uint(e.kind as u64),
                    }
                    let accepted: bool = slot.finish(1048577);
                    print_uint(if accepted { 1 } else { 0 });
                }
                Err(e) => print_uint(99),
            }
            let copy: Option<JoinSet> = set.clone();
            match copy {
                Some(other) => {
                    let words: Result<Vec<u64>, WaitError> = other.join_all(1);
                    match words {
                        Ok(items) => {
                            print_uint(items.len() as u64);
                            print_uint(items[0]);
                            print_uint(items[1]);
                        }
                        Err(e) => print_uint(99),
                    }
                }
                None => print_uint(99),
            }
            let empty: Result<Vec<u64>, WaitError> = set.join_all(1);
            match empty {
                Ok(buffer) => print_uint(buffer.len() as u64),
                Err(e) => print_uint(99),
            }
            print_uint(set.running());
            print_uint(set.lost());
            let closed: bool = set.close();
            let after: Result<Slot, WaitError> = set.admit(1);
            match after {
                Ok(unexpected) => {
                    let finished: bool = unexpected.finish(12);
                    print_uint(99);
                }
                Err(e) => print_uint(e.kind as u64),
            }
        }
        Err(e) => print_uint(e.kind as u64),
    }
}
MKT
{
    for tag in file spec; do
        ext=.mkt
        if [ "$tag" = spec ]; then ext=.spec.mkt; fi
        for name in joinset wait; do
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
    [ "$out" = 02212010485770001 ] || fail "timeout, id, ordered words, drain, clone and close ($out)"
    link -DFAIL_CELL
    out=$("$tmp/program") || fail "allocation cleanup"
    [ "$out" = 4 ] || fail "allocation failure"
    link -DMAKOTO_TEST
    out=$("$tmp/program") || fail "original checks"
    [ "$out" = '2
10
2
210020011220' ] || fail "original order"
    for item in slots_are_counted_and_results_collected waiters_grant_in_arrival_order; do
        grep -Eq "^f_[0-9]+_$item\\(\\);" "$tmp/client.c" || fail "$item"
    done
done
[ "$(grep -c '^m_bool admitted=1;' "$tmp/client.c")" -eq 40 ] || fail coverage
cat > "$tmp/words" <<'MKT'
struct Words { code: u8, items: Vec<u64> }
struct Error { value: u8 }
fn pull(c: Words) -> Vec<u64>
    ensures result.len() == c.items.len()
{
    let mut v: Words = c;
    let empty: Vec<u64> = vec_new();
    let r: Vec<u64> = mem_replace(&mut v.items, empty);
    r
}
fn gather(n: u64) -> Result<Vec<u64>, Error> uses alloc
    ensures match result {
        Ok(data) => data.len() == 1 && data[0] == n,
        Err(e) => e.value == 3,
    }
{
    let mut list: Vec<u64> = vec_new();
    let room: bool = vec_try_reserve(&mut list, 1);
    if !room { return Err(Error { value: 3 }); }
    vec_push(&mut list, n);
    let packed: Words = Words { code: 1, items: list };
    if n == 0 { return Err(Error { value: 3 }); }
    Ok(pull(packed))
}
fn main() uses io, alloc {
    let out: Result<Vec<u64>, Error> = gather(257);
    match out {
        Ok(items) => print_uint(items[0]),
        Err(e) => print_uint(99),
    }
    let empty: Result<Vec<u64>, Error> = gather(0);
    match empty {
        Ok(other) => print_uint(99),
        Err(err) => print_uint(err.value as u64),
    }
}
MKT
cat > "$tmp/proposals" <<'MKT'
mod gather;
fn main() {}
#file gather
struct Words { code: u8, items: Vec<u64> }
fn pull(c: Words) -> Vec<u64>
    ensures result.len() == c.items.len()
{
    let mut v: Words = c;
    let empty: Vec<u64> = vec_new();
    let r: Vec<u64> = mem_replace(&mut v.items, empty);
    r
}
pub fn gather(n: u64) -> Result<Vec<u64>, Error>
{
    let mut list: Vec<u64> = vec_new();
    let room: bool = vec_try_reserve(&mut list, 1);
    if !room { return Err(Error { value: 3 }); }
    vec_push(&mut list, n);
    let packed: Words = Words { code: 1, items: list };
    Ok(pull(packed))
}
#spec gather
pub struct Error { pub value: u8 }
pub fn gather(n: u64) -> Result<Vec<u64>, Error> uses alloc
    ensures match result {
        Ok(data) => data.len() == 1 && data[0] == n,
        Err(e) => e.value == 3,
    };
example gather(777) admits Ok([777]);
example gather(777) forbids Ok([776]);
example gather(777) forbids Ok([]);
example gather(0) admits Err(Error { value: 3 });
MKT
for compiler in "$regular" "$checked"; do
    "$compiler" < "$tmp/words" > "$tmp/client.c" || fail transfers
    link
    out=$("$tmp/program") || fail "success and early error cleanup"
    [ "$out" = 2573 ] || fail "word width or failure payload"
    "$compiler" < "$tmp/proposals" > "$tmp/client.c" || fail proposals
    link -DMAKOTO_TEST
    "$tmp/program" || fail "proposed word payloads"
done
[ "$(grep -c '^m_bool admitted=1;' "$tmp/client.c")" -eq 4 ] || fail "proposal count"
trap_checked() {
    sed "$1" "$tmp/words" > "$tmp/invalid"
    "$checked" < "$tmp/invalid" > "$tmp/client.c" || fail "compile $1"
    link
    rc=0
    "$tmp/program" > "$tmp/out" 2> "$tmp/err" || rc=$?
    [ "$rc" -eq 101 ] || fail "runtime check $1"
}
trap_checked 's/data\[0\] == n/data[0] != n/'
trap_checked 's/result.len() == c/result.len() != c/'
trap_checked 's/e.value == 3/e.value == 2/'
trap_checked 's/print_uint(items\[0\])/print_uint(items[1])/'
rejects=0
reject() {
    sed "$1" "$tmp/words" > "$tmp/invalid"
    if cmp -s "$tmp/invalid" "$tmp/words"; then fail "no change $1"; fi
    for compiler in "$regular" "$checked"; do
        rc=0
        "$compiler" < "$tmp/invalid" > "$tmp/bad.c" 2> "$tmp/err" || rc=$?
        [ "$rc" -eq 1 ] || fail "missed refusal $1"
    done
    rejects=$((rejects + 1))
}
reject 's/struct Words { code: u8/struct Words { spare: Vec<u64>, code: u8/;s/Words { code: 1/Words { spare: vec_new(), code: 1/'
reject 's/struct Words { code: u8, items: Vec<u64>/struct Words { code: u8, items: Vec<u8>/'
reject 's/struct Error { value: u8/struct Error { value: Vec<u64>/'
reject 's/Result<Vec<u64>, Error>/Result<Vec<usize>, Error>/g'
reject 's/Result<Vec<u64>, Error>/Result<Vec<u8>, Error>/g'
reject 's/Result<Vec<u64>, Error>/Result<Vec<u64>, i64>/g'
reject 's/fn pull(c: Words)/fn pull(c: \&Words)/'
reject 's/fn pull(c: Words)/fn pull(c: Words, extra: u8)/;s/pull(packed)/pull(packed, 1)/'
reject 's/let mut v: Words/let v: Words/'
reject 's/let empty: Vec<u64>/let saved = c.code; let empty: Vec<u64>/'
reject 's/mem_replace(\&mut v.items/mem_replace(\&mut v.code/'
reject 's/mem_replace(\&mut v.items/mem_replace(\&mut v.unknown/'
reject 's/mem_replace(\&mut v.items/mem_replace(\&v.items/'
reject 's/    r$/    let used = empty.len(); r/'
reject 's/    r$/    let copied: Vec<u64> = r; r/'
reject 's/let empty: Vec<u64>/let empty: Vec<usize>/'
reject 's/let packed: Words/let other: Words = Words { code: 0, items: list }; let packed: Words/'
reject 's/if n == 0/let seen = list.len(); if n == 0/'
reject 's/Ok(pull(packed))/let moved = pull(packed); Ok(pull(packed))/'
reject 's/Ok(pull(packed))/Ok(packed.items)/'
reject 's/Ok(pull(packed))/Ok(list)/'
reject 's/Ok(pull(packed))/Ok(packed)/'
reject 's/let out: Result/let mut out: Result/'
reject 's/match out {/let copy: Result<Vec<u64>, Error> = out; match out {/'
reject 's/Ok(items) => print_uint(items\[0\]),/Ok(items) => { let moved: Vec<u64> = items; }/'
reject 's/Ok(items) => print_uint(items\[0\]),/Ok(items) => { items[0] = 4; }/'
reject 's/Ok(items) => print_uint(items\[0\]),/Ok(items) => { vec_push(\&mut items, 42); }/'
reject 's/let out: Result<Vec<u64>, Error> = gather(257);/gather(257); let out: Result<Vec<u64>, Error> = gather(257);/'
reject 's/let out: Result<Vec<u64>, Error> = gather(257);//;s/match out {/match gather(257) {/'
reject 's/fn main() uses io, alloc/fn main() uses io/'
echo "JoinSet and wait passed 2 original tests, 40 original and 4 targeted proposals, public clients, 4 runtime checks and $rejects refusal cases."
